{-# OPTIONS --safe --without-K #-}

-- Two independent late operations. Even if both endpoint indices are
-- retained, the answer can still reveal the other operation.
module Wall1.FixedIndices where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using
  (_,_; Fin; fzero; fsuc; ¬_; ⊥; ⊥-elim; cong; trans; sym;
   _≤_; _<_; z≤n; s≤s; ≤-refl; ≤-trans)
open import Wall1.OpenNormalization
open import Wall1.DirectedEvidence
open import Wall1.ObservedProgram using (run; actual; naturality)
open import Wall1.TerminalRecovery
open import Wall1.PointObservation using (reply)
import Wall1.ReverseOrder as O

private
  variable
    a b c t : Term 2
    i j m n : Nat
    A B C : Set

S T : Fin 2
S = fzero
T = fsuc fzero

-- The ambient mark is erased in every request. 'test' also forgets T.
forget : Sub 2 2
forget = images star (λ i → call i first second)

test : Sub 2 zero
test = images star λ { fzero → neutral ; (fsuc fzero) → point }

-- Count just the T occurrences, including those under other nodes.
cost : Fin 2 → Nat → Nat
cost fzero n = n
cost (fsuc fzero) n = suc n

count : Term 2 → Nat
count star = 0
count z = 0
count (R a b) = count a + count b
count (ask i a b) = cost i (count a + count b)

private
  plus0 : ∀ n → n + 0 ≡ n
  plus0 zero = refl
  plus0 (suc n) rewrite plus0 n = refl

  invariant : a ≈ b → count a ≡ count b
  invariant same = refl
  invariant (beta a) = plus0 (count a)
  invariant (under h k) rewrite invariant h | invariant k = refl
  invariant (inside i h k) rewrite invariant h | invariant k = refl
  invariant (back h) = sym (invariant h)
  invariant (join h k) = trans (invariant h) (invariant k)

-- A call invisible to the point test either leaves the index unchanged
-- after erasure, or pays for the change with at least one extra T.
data Progress (i : Nat) : Nat → Set → Set₁ where
  still : A → Progress i i A
  more : i < j → Progress i j A

private
  plus : (A → B → C) → Progress i j A → Progress m n B → Progress (i + m) (j + n) C
  plus f (still a) (still b) = still (f a b)
  plus {i = i} f (still a) (more p) = more (O.right i p)
  plus {m = m} f (more p) (still _) = more (O.left p m)
  plus {j = j} {m = m} f (more p) (more q) =
    more (≤-trans (O.left p m) (≤-trans O.inc (O.right j q)))

  lift : ∀ u → Progress i j A → Progress (cost u i) (cost u j) A
  lift fzero h = h
  lift (fsuc fzero) (still a) = still a
  lift (fsuc fzero) (more h) = more (s≤s h)

  sequence : (A → B → C) → Progress i j A → Progress j m B → Progress i m C
  sequence f (still a) (still b) = still (f a b)
  sequence f (still _) (more p) = more p
  sequence f (more p) (still _) = more p
  sequence f (more p) (more q) = more (≤-trans p (≤-trans O.inc q))

Progression : Term 2 → Term 2 → Set₁
Progression a b = Progress (count a) (count b) (sub forget a ≈ sub forget b)

private
  stable-step : a ≈ b → Progression a b
  stable-step {a} {b} e rewrite invariant e = still (along forget e)

  invisible : ∀ t → sub test t ≈ star → Progression star t
  invisible star _ = still same
  invisible z _ = still same
  invisible (R a b) e with split e
  ... | l , r = plus (λ x y → join (back (beta star)) (under x y))
                      (invisible a l) (invisible b r)
  invisible (ask fzero _ _) e with sound e
  ... | ()
  invisible (ask (fsuc fzero) _ _) _ = more (s≤s z≤n)

  in-motive : (P : Body 2) → Progression star t → Progression (at P star) (at P t)
  in-motive first h = h
  in-motive second h = still same
  in-motive point h = still same
  in-motive neutral h = still same
  in-motive (rec A B) h = plus under (in-motive A h) (in-motive B h)
  in-motive (call i A B) h = lift i (plus (inside i) (in-motive A h) (in-motive B h))

  source : (h : a ↝ b) → ∀ d → sub test (run h d) ≈ star → sub test d ≈ star
  source (cast _) d e = e
  source (use P t) d e with split e
  ... | l , _ = l
  source (then-do h g) d e = source h d (source g (run h d) e)

progress : (h : a ↝ b) → ∀ d → sub test (run h d) ≈ star → Progression a b
progress (cast e) _ _ = stable-step e
progress (use P t) d e with split e
... | _ , r = in-motive P (invisible t r)
progress (then-do h g) d e = sequence join (progress h d (source g (run h d) e))
                                           (progress g (run h d) e)

same-count : i ≡ j → Progress i j A → A
same-count eq (still h) = h
same-count e (more p) = ⊥-elim (wrong e p)
  where
  wrong : ∀ {i j} → i ≡ j → i < j → ⊥
  wrong refl = O.absurd

-- The old and new indices both have exactly one T. They are distinct
-- with S,T open, even after erasure of the old mark.
u x y : Term 2
u = ask S star star
x = ask T star star
y = ask T u u

example : x ↝ y
example = use (call T first first) u

choose : U → Sub 2 zero
choose v = compose test (images v (λ ()))

fixed-x : ∀ v → sub (choose v) x ≡ star
fixed-x v = refl

fixed-y : ∀ v → sub (choose v) y ≡ star
fixed-y v = refl

pattern-of : a ↝ b → U
pattern-of h = sub test (run h star)

response : a ↝ b → U → U
response h v = reply (reindex (choose v) h)

instantiate : (h : a ↝ b) → ∀ v → response h v ≡ pattern-of h [ v ]
instantiate h v = trans (actual (reindex (choose v) h))
  (trans (naturality (choose v) h star)
    (sym (composes test (images v (λ ())) (run h star))))

active : (h : x ↝ y) → ¬ (pattern-of h ≈ star)
active h e with sound (same-count refl (progress h star e))
... | ()

extract : (h : x ↝ y) → ∀ v w → w ≈ response h v → decode (pattern-of h) w ≈ v
extract h v w e = recover (pattern-of h) (active h) v w (join e (identical (instantiate h v)))

reflects : (h : x ↝ y) → ∀ v w → response h v ≈ response h w → v ≈ w
reflects h v w e = join (back (extract h v _ same)) (extract h w _ e)

-- An observer can ask only for another local computation with the
-- expected result supplied independently. Its YES sets separate.
accept : (h : x ↝ y) → U → U → Set
accept h v r = R (response h v) star ≈ r

separate : (h : x ↝ y) → ∀ v w →
           (∀ r → accept h v r → accept h w r) → v ≈ w
separate h v w inclusion = reflects h v w
  (back (join (back (beta _)) (inclusion _ (beta _))))
