{-# OPTIONS --safe --without-K #-}

-- What survives of "facts fit into one history" near a black hole that
-- evaporates.
--
--   1. The gluing theorem with errors. Suppose a copy agrees with its
--      fact only up to s, and lets later observables pass only up to d.
--      Then there is still one history, up to an error that is written
--      out (`cost`). It is made of s once per fact and d twice per pair.
--   2. Whoever undoes a fact has touched every copy of it. So a record
--      kept inside a hole and an undoing done outside exclude each
--      other, unless inside and outside are not independent.
--   3. From Law 0's settled clause alone, with no quantum theory: when
--      nothing is left inside, every settled choice shows outside.
--
-- Parts 1 and 2 use no Hilbert space. Distances are counted in units of
-- some small number, and only the triangle rule is needed.
module Opus.Evaporation where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using (⊥; ¬_; _×_; _,_; _<_; cong; sym; trans)
open import Opus.OpenEnded using (Choices)
open import Opus.SealedBox using (module Box)

module Rough
  (V : Set) (Ω : V)                          -- vectors of length at most one, and the actual state
  (Near : Nat → V → V → Set)                 -- at most this many units apart
  (still : ∀ v → Near 0 v v)
  (via : ∀ {k l u v w} → Near k u v → Near l v w → Near (k + l) u w)
  (back : ∀ {k u v} → Near k u v → Near k v u)
  (s d : Nat)                                -- error of a copy, error of passing a copy
  where

  infixr 5 _then_
  _then_ : ∀ {k l u v w} → Near k u v → Near l v w → Near (k + l) u w
  _then_ = via

  -- Applying the map does not increase distances.
  Tame : (V → V) → Set
  Tame g = ∀ {k u v} → Near k u v → Near k (g u) (g v)

  Passes : Nat → (V → V) → (V → V) → Set
  Passes x g c = ∀ v → Near x (g (c v)) (c (g v))

  record Fact : Set₁ where
    field
      Out    : Set
      F C    : Out → V → V
      F-tame : ∀ j → Tame (F j)
      C-tame : ∀ j → Tame (C j)
      seal   : ∀ j → Near s (F j Ω) (C j Ω)
  open Fact

  -- What is done at e' passes the copies of e. This covers a copy that
  -- got away at once and one that got away later, before e' took place.
  record _◁_ (e e' : Fact) : Set where
    field
      test-passes : ∀ j k → Passes d (F e' k) (C e j)
      copy-passes : ∀ j k → Passes d (C e' k) (C e j)
  open _◁_

  History : Set₁
  History = List (Σ Fact Out)                -- latest first

  data Last (e : Fact) : History → Set₁ where
    []  : Last e []
    _∷_ : ∀ {x h} → fst x ◁ e → Last e h → Last e (x ∷ h)

  data Ordered : History → Set₁ where
    []  : Ordered []
    _∷_ : ∀ {x h} → Last (fst x) h → Ordered h → Ordered (x ∷ h)

  test copy : History → V → V
  test [] v = v
  test ((e , j) ∷ h) v = F e j (test h v)
  copy [] v = v
  copy ((e , j) ∷ h) v = C e j (copy h v)

  -- d once for every fact in the list, and the error of the whole history.
  slip cost : History → Nat
  slip [] = 0
  slip (_ ∷ h) = d + slip h
  cost [] = 0
  cost (_ ∷ h) = cost h + (slip h + (s + slip h))

  test-through : ∀ {e h} → Last e h → ∀ k → Passes (slip h) (F e k) (copy h)
  test-through [] k v = still _
  test-through {h = (e' , j) ∷ h} (c ∷ cs) k v =
    test-passes c j k (copy h v) then C-tame e' j (test-through cs k v)

  copy-through : ∀ {e h} → Last e h → ∀ k → Passes (slip h) (C e k) (copy h)
  copy-through [] k v = still _
  copy-through {h = (e' , j) ∷ h} (c ∷ cs) k v =
    copy-passes c j k (copy h v) then C-tame e' j (copy-through cs k v)

  copy-tame : ∀ h → Tame (copy h)
  copy-tame [] p = p
  copy-tame ((e , j) ∷ h) p = C-tame e j (copy-tame h p)

  -- Testing the facts one after another is nearly reading the copies.
  glue : ∀ {h} → Ordered h → Near (cost h) (test h Ω) (copy h Ω)
  glue [] = still _
  glue {(e , j) ∷ h} (l ∷ o) =
    F-tame e j (glue o)
    then test-through l j Ω
    then copy-tame h (seal e j)
    then back (copy-through l j Ω)

  ----------------------------------------------------------------------
  -- Two histories hardly interfere

  module Interference
    (Small : Nat → V → V → Set)              -- overlap at most this many units
    (left  : ∀ {k l u u' v} → Near k u u' → Small l u' v → Small (k + l) u v)
    (right : ∀ {k l u v v'} → Near k v v' → Small l u v' → Small (k + l) u v)
    where

    Exclusive : Fact → Set
    Exclusive e = ∀ {j k} → ¬ (j ≡ k) → ∀ u v → Small 0 (C e j u) (C e k v)

    data Differ : History → History → Set₁ where
      here  : ∀ {e j k h h'} → Exclusive e → ¬ (j ≡ k) → Differ ((e , j) ∷ h) ((e , k) ∷ h')
      there : ∀ {e j k h h'} → Differ h h' → Differ ((e , j) ∷ h) ((e , k) ∷ h')

    -- d once for every fact that came after the one they differ in.
    deep : ∀ {h h'} → Differ h h' → Nat
    deep (here _ _) = 0
    deep (there p) = deep p + d

    record Split (n : Nat) (h h' : History) : Set₁ where
      field
        e      : Fact
        excl   : Exclusive e
        j k    : Out e
        differ : ¬ (j ≡ k)
        u u'   : V
        first  : Near n (copy h Ω) (C e j u)
        second : Near n (copy h' Ω) (C e k u')
        front  : ∀ {m} → Last m h → e ◁ m

    find : ∀ {h h'} → Ordered h → (p : Differ h h') → Split (deep p) h h'
    find {(e , j) ∷ h} {(e , k) ∷ h'} _ (here x ne) = record
      { e = e ; excl = x ; j = j ; k = k ; differ = ne ; u = copy h Ω ; u' = copy h' Ω
      ; first = still _ ; second = still _ ; front = λ { (c ∷ _) → c } }
    find {(m , j) ∷ h} {(m , k) ∷ h'} (l ∷ o) (there p) = record
      { e = S.e ; excl = S.excl ; j = S.j ; k = S.k ; differ = S.differ
      ; u = C m j S.u ; u' = C m k S.u'
      ; first = C-tame m j S.first then copy-passes (S.front l) S.j j S.u
      ; second = C-tame m k S.second then copy-passes (S.front l) S.k k S.u'
      ; front = λ { (_ ∷ cs) → S.front cs } }
      where module S = Split (find o p)

    -- X is anything done later. It passes the copy of the fact in which
    -- the histories differ, up to x.
    one-history : ∀ {h h' X x} (o : Ordered h) → Ordered h' → (p : Differ h h') → Tame X →
      Passes x X (C (Split.e (find o p)) (Split.k (find o p))) →
      Small ((cost h + deep p) + (((cost h' + deep p) + x) + 0)) (test h Ω) (X (test h' Ω))
    one-history {X = X} o o' p tame passes =
      left (glue o then S.first)
        (right (tame (glue o' then S.second) then passes S.u')
          (S.excl S.differ S.u (X S.u')))
      where module S = Split (find o p)

    -- Interference beyond the errors proves that the copy was touched.
    undoing-touches-the-copy : ∀ e {X x j k} → Exclusive e → ¬ (j ≡ k) → Tame X →
      ¬ Small (s + ((s + x) + 0)) (F e j Ω) (X (F e k Ω)) → ¬ Passes x X (C e k)
    undoing-touches-the-copy e {j = j} {k} excl ne tame seen passes =
      seen (left (seal e j) (right (tame (seal e k) then passes Ω) (excl ne Ω _)))

-- With no errors at all, near means equal, and the old theorem is back.
module Exact (V : Set) (Ω : V) =
  Rough V Ω (λ _ u v → u ≡ v) (λ _ → refl) trans sym 0 0

------------------------------------------------------------------------
-- A hole that has gone

module Hole {Out In : Set} (start : Out × In) (step : Nat → Bool → Out × In → Out × In)
            (Open : Nat → Bool) where
  open Box start step Open

  outside : Out × In → Out
  outside (o , _) = o
  inside : Out × In → In
  inside (_ , i) = i

  -- If the inside no longer tells two histories apart, the outside does.
  shows-outside : Settled → ∀ f g n → Open n ≡ true → ¬ (f n ≡ g n) → ∀ m → n < m →
    inside (run f m) ≡ inside (run g m) → ¬ (outside (run f m) ≡ outside (run g m))
  shows-outside settled f g n open-now differ m later same-in same-out =
    settled f g n open-now differ m later (both same-out same-in)
    where
    both : ∀ {x y : Out × In} → outside x ≡ outside y → inside x ≡ inside y → x ≡ y
    both {_ , _} {_ , _} refl refl = refl
