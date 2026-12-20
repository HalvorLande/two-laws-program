{-# OPTIONS --safe --without-K #-}

module StreamA.PhysicalModeBridge where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Nat using (Nat; suc; zero; _+_; _*_)
open import LawV2.SelfContainmentGenerativity using (⊥; _≤_; _<_; z≤n; s≤s; ≤-refl; ≤-trans)

-- On a normalized bad ray, the reduced physical symbol squares to -I.
-- S is the real scalar sort.  The only sign law needed is recorded explicitly.
record BadRay (V S : Set) : Set₁ where
  field
    A neg : V → V
    scale : S → V → V
    live : V → Set
    square : ∀ x → A (A x) ≡ neg x
    linear : ∀ t x → A (scale t x) ≡ scale t (A x)
    real-sign : ∀ t x → live x → scale t (scale t x) ≡ neg x → ⊥

  no-real-mode : ∀ t x → live x → A x ≡ scale t x → ⊥
  no-real-mode t x nz eq = real-sign t x nz witness
    where
      symEq : ∀ {a b : V} → a ≡ b → b ≡ a
      symEq refl = refl
      witness : scale t (scale t x) ≡ neg x
      witness rewrite symEq eq | symEq (linear t x) | symEq eq = square x


  -- A real diagonalization on a nontrivial quotient supplies such a mode.
  RealMode : Set
  RealMode = Σ S (λ t → Σ V (λ x → Σ (live x) (λ _ → A x ≡ scale t x)))

  empty-if-real-basis : (∀ y → live y → RealMode) → ∀ y → live y → ⊥
  empty-if-real-basis basis y nz with basis y nz
  ... | t , x , nonzero , eq = no-real-mode t x nonzero eq

-- For two equal barycentres of disjoint station groups, 24 times
-- within-group variance is bounded by H times the coefficient below.
-- The smaller group is listed first. H is maximum squared delay.
data Split : Set where
  oneOne oneTwo oneThree oneFour twoTwo twoThree : Split

coefficient : Split → Nat
coefficient oneOne = 0
coefficient oneTwo = 6
coefficient oneThree = 8
coefficient oneFour = 9
coefficient twoTwo = 6 + 6
coefficient twoThree = 6 + 8

bounded : ∀ s → coefficient s ≤ 14
bounded oneOne = z≤n
bounded oneTwo = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
bounded oneThree = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
bounded oneFour = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
bounded twoTwo = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
bounded twoThree = ≤-refl

pad : ∀ h {i j} → i ≤ j → h + i ≤ h + j
pad zero p = p
pad (suc h) p = s≤s (pad h p)

times : ∀ {a b} → a ≤ b → ∀ h → a * h ≤ b * h
times z≤n h = z≤n
times (s≤s p) h = pad h (times p h)

impossible : ∀ {n} → n < n → ⊥
impossible {suc n} (s≤s p) = impossible p

-- Clear denominators in the two geometric premises for rational data.
reject-three : ∀ s L H C →
  24 * L ≤ C → C ≤ coefficient s * H → (14 * H) < (24 * L) → ⊥
reject-three s L H C low high gap =
  impossible (≤-trans gap (≤-trans low (≤-trans high (times (bounded s) H))))

-- Sharp equality at the triangular bipyramid with squared delays 7 and 12.
boundary : 24 * 7 ≡ coefficient twoThree * 12
boundary = refl
