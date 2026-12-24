{-# OPTIONS --safe --without-K #-}

-- Sprint 5, turn 1. What "nothing is lost" says about a beginning.
-- A room has finitely many ways to be (row 1). A step is lossless if it never makes two ways into one.
--
--   collide        more things than places: two things share a place
--   never-smaller  a lossless step never leads to a room with fewer ways
--   throat         ... so if nothing is lost on the way through a throat, the throat has at least as many ways as what came before
--   returns        in a room of fixed size, every state comes back
--   always-before  ... and every state had one before it: such a room has no first moment
--   grows          a lossless step into a larger room exists
--   something-new  ... and then some state has none before it
--   two-pasts      going back, what had reached a viewpoint cannot get smaller at every step
--   moments        a clock with n ways can tell at most n moments apart
module Opus.S5_Beginning where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Opus.S2_AreaLaw using (sym; trans; cong)
open import Opus.S2_MustAnswer using (⊥; pred; _≤_; +assoc; +comm)
open import Opus.S2_FewerSentences using (Fin; first; next)

private
  absurd : {A : Set} → ⊥ → A
  absurd ()

  data _⊎_ (A B : Set) : Set where
    inl : A → A ⊎ B
    inr : B → A ⊎ B

  next-eq : ∀ {n} {i j : Fin n} → next i ≡ next j → i ≡ j
  next-eq refl = refl

  not-next : ∀ {n} {i : Fin n} → first ≡ next i → ⊥
  not-next ()

  same? : ∀ {n} (i j : Fin n) → (i ≡ j) ⊎ (i ≡ j → ⊥)
  same? first first = inl refl
  same? first (next j) = inr not-next
  same? (next i) first = inr λ p → not-next (sym p)
  same? (next i) (next j) with same? i j
  ... | inl p = inl (cong next p)
  ... | inr n = inr λ p → n (next-eq p)

  -- take one place away
  without : ∀ {n} (gone i : Fin (suc n)) → (gone ≡ i → ⊥) → Fin n
  without first first ne = absurd (ne refl)
  without first (next i) ne = i
  without {suc n} (next g) first ne = first
  without {suc n} (next g) (next i) ne = next (without g i λ p → ne (cong next p))

  without-same : ∀ {n} (gone i j : Fin (suc n)) (a : gone ≡ i → ⊥) (b : gone ≡ j → ⊥) →
                 without gone i a ≡ without gone j b → i ≡ j
  without-same first first j a b e = absurd (a refl)
  without-same first (next i) first a b e = absurd (b refl)
  without-same first (next i) (next j) a b e = cong next e
  without-same {suc n} (next g) first first a b e = refl
  without-same {suc n} (next g) first (next j) a b ()
  without-same {suc n} (next g) (next i) first a b ()
  without-same {suc n} (next g) (next i) (next j) a b e =
    cong next (without-same g i j _ _ (next-eq e))

  -- is x among the places that the things go to?
  among? : ∀ n {m} (f : Fin n → Fin m) (x : Fin m) → (Σ (Fin n) λ i → x ≡ f i) ⊎ (∀ i → x ≡ f i → ⊥)
  among? zero f x = inr λ ()
  among? (suc n) f x with same? x (f first)
  ... | inl p = inl (first , p)
  ... | inr no with among? n (λ i → f (next i)) x
  ...   | inl (i , p) = inl (next i , p)
  ...   | inr none = inr λ { first → no ; (next i) → none i }

Lossless : ∀ {n m} → (Fin n → Fin m) → Set
Lossless {n} f = ∀ i j → f i ≡ f j → i ≡ j

data _<_ : ∀ {n} → Fin n → Fin n → Set where
  low  : ∀ {n} {j : Fin n} → first < next j
  high : ∀ {n} {i j : Fin n} → i < j → next i < next j

-- ---------------------------------------------------------- 1. more things than places

collide : ∀ n (f : Fin (suc n) → Fin n) → Σ (Fin (suc n)) λ i → Σ (Fin (suc n)) λ j → Σ (i < j) λ _ → f i ≡ f j
collide zero f with f first
... | ()
collide (suc n) f with among? (suc n) (λ i → f (next i)) (f first)
... | inl (j , p) = first , next j , low , p
... | inr none with collide n (λ i → without (f first) (f (next i)) (none i))
...   | i , j , l , e = next i , next j , high l , without-same (f first) (f (next i)) (f (next j)) (none i) (none j) e

private
  apart : ∀ {n} {i j : Fin n} → i < j → i ≡ j → ⊥
  apart low ()
  apart (high l) e = apart l (next-eq e)

-- ---------------------------------------------------------- 2. a throat

-- n + k + 1 ways never go into n without loss.
into : ∀ k {n} → Fin n → Fin (k + n)
into zero i = i
into (suc k) i = next (into k i)

private
  into-same : ∀ k {n} (i j : Fin n) → into k i ≡ into k j → i ≡ j
  into-same zero i j e = e
  into-same (suc k) i j e = into-same k i j (next-eq e)

never-smaller : ∀ k n (step : Fin (k + suc n) → Fin n) → Lossless step → ⊥
never-smaller k n step ok with collide n (λ i → step (into k i))
... | i , j , l , e = apart l (into-same k i j (ok _ _ e))

-- before → throat → after. If the way from before to after loses nothing, the throat is wide enough.
throat : ∀ k d {m} (enter : Fin (k + suc d) → Fin d) (leave : Fin d → Fin m) → Lossless (λ i → leave (enter i)) → ⊥
throat k d enter leave ok = never-smaller k d enter λ i j e → ok i j (cong leave e)

-- ---------------------------------------------------------- 3. a room of fixed size

module Fixed {n : Nat} (step : Fin n → Fin n) (ok : Lossless step) where

  after : Nat → Fin n → Fin n
  after zero x = x
  after (suc t) x = step (after t x)

  private
    count : ∀ {k} → Fin k → Nat
    count first = 0
    count (next i) = suc (count i)

    gap : ∀ {k} {i j : Fin k} → i < j → Σ Nat λ d → count j ≡ count i + suc d
    gap (low {j = j}) = count j , refl
    gap (high l) with gap l
    ... | d , p = d , cong suc p

    back : ∀ t s x → after t x ≡ after (t + s) x → x ≡ after s x
    back zero s x e = e
    back (suc t) s x e = back t s x (ok _ _ e)

  returns : ∀ x → Σ Nat λ d → x ≡ after (suc d) x
  returns x with collide n (λ i → after (count i) x)
  ... | i , j , l , e with gap l
  ...   | d , p = d , back (count i) (suc d) x (trans e (cong (λ t → after t x) p))

  always-before : ∀ x → Σ (Fin n) λ y → step y ≡ x
  always-before x with returns x
  ... | d , p = after d x , sym p

-- ---------------------------------------------------------- 4. a room that grows

grows : ∀ n → Σ (Fin n → Fin (suc n)) Lossless
grows n = next , λ i j → next-eq

private
  new-or-old : ∀ {n m} (step : Fin n → Fin m) k (at : Fin k → Fin m) →
               (Σ (Fin k) λ i → ∀ y → at i ≡ step y → ⊥) ⊎ (∀ i → Σ (Fin n) λ y → at i ≡ step y)
  new-or-old step zero at = inr λ ()
  new-or-old {n} step (suc k) at with among? n step (at first)
  ... | inr none = inl (first , none)
  ... | inl hit with new-or-old step k (λ i → at (next i))
  ...   | inl (i , none) = inl (next i , none)
  ...   | inr all = inr λ { first → hit ; (next i) → all i }

something-new : ∀ n (step : Fin n → Fin (suc n)) → Σ (Fin (suc n)) λ x → ∀ i → step i ≡ x → ⊥
something-new n step with new-or-old step (suc n) (λ x → x)
... | inl (x , none) = x , λ i p → none i (sym p)
-- if every state had one before it, going back would be a lossless step into the smaller room
... | inr all = absurd (never-smaller 0 n (λ i → fst (all i)) λ i j e →
      trans (snd (all i)) (trans (cong step e) (sym (snd (all j)))))

-- ---------------------------------------------------------- 5. how many moments a clock can tell apart

moments : ∀ k n (shows : Fin (k + suc n) → Fin n) → (∀ s t → shows s ≡ shows t → s ≡ t) → ⊥
moments = never-smaller

-- ---------------------------------------------------------- 6. two kinds of past

-- so-far t: how many ways there are to be for all that had reached a viewpoint t moments ago.
-- Going back it can only get smaller, and it cannot get smaller at every step.
two-pasts : ∀ most (so-far : Nat → Nat) → so-far 0 ≤ most → (∀ t → so-far (suc t) ≤ so-far t) →
            Σ Nat λ t → so-far (suc t) ≡ so-far t
two-pasts most so-far small back = look most 0 small
  where
  zero-sum : ∀ a b → a + b ≡ 0 → a ≡ 0
  zero-sum zero b e = refl
  look : ∀ m t → so-far t ≤ m → Σ Nat λ t → so-far (suc t) ≡ so-far t
  look m t l with back t
  look m t l | zero , p = t , trans (sym (+comm (so-far (suc t)) 0)) p
  look zero t (e , q) | suc d , p = absurd (no (so-far (suc t)) d (trans p (zero-sum (so-far t) e q)))
    where
    no : ∀ a d → a + suc d ≡ 0 → ⊥
    no zero d ()
    no (suc a) d ()
  look (suc m) t (e , q) | suc d , p = look m (suc t) (d + e , cong pred
    (trans (sym (+suc (so-far (suc t)) (d + e))) (trans (sym (+assoc (so-far (suc t)) (suc d) e)) (trans (cong (_+ e) p) q))))
    where
    +suc : ∀ a b → a + suc b ≡ suc (a + b)
    +suc zero b = refl
    +suc (suc a) b = cong suc (+suc a b)
