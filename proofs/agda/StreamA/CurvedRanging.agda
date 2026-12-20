{-# OPTIONS --safe --without-K #-}

module StreamA.CurvedRanging where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import LawV2.SelfContainmentGenerativity using (⊥; _≤_; _<_; z≤n; s≤s; ≤-refl; ≤-trans)

pad : ∀ a {b c} → b ≤ c → a + b ≤ a + c
pad zero p = p
pad (suc a) p = s≤s (pad a p)

weaken : ∀ {a b} → a ≤ b → a ≤ suc b
weaken z≤n = z≤n
weaken (s≤s p) = s≤s (weaken p)

both : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
both {b = zero} z≤n q = q
both {b = suc b} z≤n q = weaken (both {b = b} z≤n q)
both (s≤s p) q = s≤s (both p q)

-- Mean monomials with a common denominator. X,Y,Z,D correspond to
-- exponents 31, 22, 211, 1111. The real averaging argument is in a59.md.
scale : ∀ k {x y} → x ≤ y → k * x ≤ k * y
scale zero p = z≤n
scale (suc k) p = both p (scale k p)

assoc : ∀ x y z → (x + y) + z ≡ x + (y + z)
assoc zero y z = refl
assoc (suc x) y z rewrite assoc x y z = refl

collect : ∀ k l x → (k * x) + (l * x) ≡ (k + l) * x
collect zero l x = refl
collect (suc k) l x rewrite assoc x (k * x) (l * x) | collect k l x = refl

four-axis-margin : ∀ X Y Z D → D ≤ Z → Z ≤ Y → Y ≤ X →
  (37 * Z) + (25 * D) ≤ (31 * X) + (31 * Y)
four-axis-margin X Y Z D p q r = ≤-trans (both {a = 37 * Z} ≤-refl (scale 25 p)) middle
  where
    bridge : (37 * Z) + (25 * Z) ≡ (31 * Z) + (31 * Z)
    bridge rewrite collect 37 25 Z | collect 31 31 Z = refl

    middle : (37 * Z) + (25 * Z) ≤ (31 * X) + (31 * Y)
    middle rewrite bridge = both (scale 31 (≤-trans q r)) (scale 31 q)

absurd : ∀ {n} → n < n → ⊥
absurd {suc n} (s≤s p) = absurd p

-- Squared range data, common integer units. A PSD fit must repair at
-- least the deficit on the indicated vector. The six data bound the repair.
exclude-psd : ∀ deficit budget repair →
  deficit ≤ repair → repair ≤ budget → budget < deficit → ⊥
exclude-psd d b r p q gap = absurd (≤-trans gap (≤-trans p q))

star-weights : 3 + 3 + 3 + 1 + 1 + 1 ≡ 12
star-weights = refl

cube-weights : 1 + 1 + 1 + 1 + 1 + 1 ≡ 6
cube-weights = refl

-- Given nonnegative integer-scaled bounds for the products at the six
-- possible splits, monotonicity along each side reduces to 1+4 vs 2+3.
data Split : Set where
  oneOne oneTwo oneThree oneFour twoTwo twoThree : Split

record Dominance (R : Split → Nat) : Set where
  field
    a : R oneOne ≤ R oneTwo
    b : R oneTwo ≤ R oneThree
    c : R oneThree ≤ R oneFour
    d : R oneFour ≤ R twoThree
    e : R twoTwo ≤ R twoThree

  extremal : ∀ s → R s ≤ R twoThree
  extremal oneOne = ≤-trans a (≤-trans b (≤-trans c d))
  extremal oneTwo = ≤-trans b (≤-trans c d)
  extremal oneThree = ≤-trans c d
  extremal oneFour = d
  extremal twoTwo = e
  extremal twoThree = ≤-refl

-- Hyperbolic case uses the products. Spherical case uses their
-- complements from a common upper bound, so order is reversed.
