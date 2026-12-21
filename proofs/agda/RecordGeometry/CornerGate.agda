{-# OPTIONS --safe --without-K #-}

-- The local exchange used by the signed empirical test in corner_floor.md.
-- For each first-site threshold, all three second-site moves have disjoint
-- supports. Compiling the finite truth tables by reduction checks all 48.
module RecordGeometry.CornerGate where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; _+_)

data Level : Set where
  a b c d : Level

data Cut : Set where
  ab bc cd : Cut

data Sign : Set where
  up down stay : Sign

value : Level → Nat
value a = 0
value b = 1
value c = 2
value d = 3

flip : Sign → Sign
flip up = down
flip down = up
flip stay = stay

record Pair : Set where
  constructor cell
  field left right : Level

energy : Pair → Nat
energy (cell x y) = value x + value y

-- Read the two disjoint sides of the test directly.
sign : Cut → Pair → Sign
sign ab (cell a a) = stay
sign ab (cell a _) = up
sign ab (cell b d) = stay
sign ab (cell b _) = down
sign bc (cell b a) = stay
sign bc (cell b _) = up
sign bc (cell c d) = stay
sign bc (cell c _) = down
sign cd (cell c a) = stay
sign cd (cell c _) = up
sign cd (cell d d) = stay
sign cd (cell d _) = down
sign _ _ = stay

plus : Level → Level
plus a = b
plus b = c
plus c = d
plus d = d

minus : Level → Level
minus a = a
minus b = a
minus c = b
minus d = c

gate : Cut → Pair → Pair
gate k (cell x y) with sign k (cell x y)
... | up = cell (plus x) (minus y)
... | down = cell (minus x) (plus y)
... | stay = cell x y

record Check (k : Cut) (p : Pair) : Set where
  constructor ok
  field
    reverses : gate k (gate k p) ≡ p
    conserves : energy (gate k p) ≡ energy p
    odd : sign k (gate k p) ≡ flip (sign k p)

cases : ∀ (P : Level → Set) → P a → P b → P c → P d → ∀ x → P x
cases _ w _ _ _ a = w
cases _ _ w _ _ b = w
cases _ _ _ w _ c = w
cases _ _ _ _ w d = w

table : ∀ k x y → Check k (cell x y)
table ab = cases (λ x → ∀ y → Check ab (cell x y))
  (cases (λ y → Check ab (cell a y)) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl))
  (cases (λ y → Check ab (cell b y)) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl))
  (cases (λ y → Check ab (cell c y)) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl))
  (cases (λ y → Check ab (cell d y)) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl))
table bc = cases (λ x → ∀ y → Check bc (cell x y))
  (cases (λ y → Check bc (cell a y)) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl))
  (cases (λ y → Check bc (cell b y)) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl))
  (cases (λ y → Check bc (cell c y)) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl))
  (cases (λ y → Check bc (cell d y)) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl))
table cd = cases (λ x → ∀ y → Check cd (cell x y))
  (cases (λ y → Check cd (cell a y)) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl))
  (cases (λ y → Check cd (cell b y)) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl))
  (cases (λ y → Check cd (cell c y)) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl))
  (cases (λ y → Check cd (cell d y)) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl) (ok refl refl refl))

-- The same operation transported to distant endpoints by a permutation
-- of sites. Supports need not be equally weighted under a physical law.
module Route {X : Set} (carry back swap : X → X)
             (unwind : ∀ s → back (carry s) ≡ s)
             (rewind : ∀ s → carry (back s) ≡ s)
             (twice : ∀ s → swap (swap s) ≡ s) where
  remote : X → X
  remote s = back (swap (carry s))

  involution : ∀ s → remote (remote s) ≡ s
  involution s rewrite rewind (swap (carry s)) | twice (carry s) = unwind s
