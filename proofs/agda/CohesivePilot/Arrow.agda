{-# OPTIONS --safe --cubical --guardedness #-}

module CohesivePilot.Arrow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv)
open import Cubical.Foundations.Univalence using (ua; uaβ; ua→; ua→⁻)
open import Cubical.Data.Empty.Base using (⊥)
open import CohesivePilot.Guard using (Probes)
open import CohesivePilot.Separation using (module Pilot)

-- Apply to a pair of negative axes when the allowed rotations include
-- their plane half-turn. The geometric membership is a separate premise.
module Plane (δ : Probes) (R : Type₀) (neg : R → R) (z u : R)
             (twice : (x : R) → neg (neg x) ≡ x)
             (at-zero : neg z ≡ z) where
  open Pilot.QuarterTurn δ R neg z u twice at-zero

  half : V ≃ V
  half = compEquiv rotation rotation

  backward : V
  backward = neg u , z , z , z

  reverses : fst half t ≡ backward
  reverses i = neg u , at-zero i , z , z

  transported : transport (ua half) t ≡ backward
  transported = uaβ half t ∙ reverses

  -- Even preservation at this single vector is too strong. Future may
  -- be empty on spacelike, null and zero vectors.
  no-future : (Future : V → Type₀) → Future t → (Future backward → ⊥) →
    (Future t → Future (fst half t)) → ⊥
  no-future Future yes no keep = no (subst Future reverses (keep yes))

  -- The same obstruction for labels preserved by a univalent frame loop.
  no-arrow : ∀ {ℓ} {L : Type ℓ} (tag : V → L) →
    (tag t ≡ tag backward → ⊥) →
    PathP (λ i → ua half i → L) tag tag → ⊥
  no-arrow {L = L} tag opposite liftTag = opposite
    (ua→⁻ {e = half} {B = λ _ → L} {f₀ = tag} {f₁ = tag} liftTag t
      ∙ cong tag reverses)

  -- Control: when the first two axes are spatial and the clock is on
  -- the fourth, this same rotation preserves the fourth coordinate.
  fourth : V → R
  fourth (_ , _ , _ , x) = x

  preserved : PathP (λ i → ua half i → R) fourth fourth
  preserved = ua→ {e = half} {B = λ _ → R} {f₀ = fourth} {f₁ = fourth}
    (λ _ → refl)

  distinguishes : (u ≡ neg u → ⊥) →
    fourth (z , z , z , u) ≡ fourth (z , z , z , neg u) → ⊥
  distinguishes h = h
