{-# OPTIONS --safe --without-K #-}
module StreamA.CutResolution where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import LawV2.SelfContainmentGenerativity using (cong; sym; trans; ¬_)
open import StreamA.ShellBalance using (right; empty)

-- A multiset of samples includes rational nonnegative weights after clearing
-- one denominator. The samples already include the radial bin selection.
module Averaging {Sample : Set} where
  total : (Sample → Nat) → List Sample → Nat
  total f [] = 0
  total f (t ∷ ts) = f t + total f ts

  proportional : ∀ k (area contact : Sample → Nat) →
    (∀ t → contact t ≡ k * area t) → ∀ ts →
    total contact ts ≡ k * total area ts
  proportional k a c eq [] = sym (empty k)
  proportional k a c eq (t ∷ ts)
    rewrite eq t | proportional k a c eq ts = sym (right k (a t) (total a ts))

  -- Cross-window cancellation, even when the windows use different weights.
  -- The two responses C and W must be read through the SAME window per probe.
  preserve : ∀ k (a c : Sample → Nat) → (∀ t → c t ≡ k * a t) →
             ∀ xs ys → total a xs ≡ total a ys → total c xs ≡ total c ys
  preserve k a c eq xs ys p =
    trans (proportional k a c eq xs)
          (trans (cong (λ v → k * v) p) (sym (proportional k a c eq ys)))

-- Clearing common denominators, a monomial of degree n has
-- contact/area-kernel ratio (n+3)(n+5).
ratio : Nat → Nat
ratio n = (n + 3) * (n + 5)

first-gap : ratio 0 + 20 ≡ ratio 2
first-gap = refl
held-out : ratio 4 ≡ 63
held-out = refl

-- A change in the measured signed contrast under order reversal cannot
-- come from commuting transformations of a direction-only preparation.
module Order {Dir Result : Set} (K : Dir → Dir → Result)
             (R S : Dir → Dir) (x y : Dir) where
  obstruct : ¬ (K (R (S x)) y ≡ K (S (R x)) y) →
             ¬ ((u : Dir) → R (S u) ≡ S (R u))
  obstruct witness commute = witness (cong (λ v → K v y) (commute x))

  nonzero : ∀ z → ¬ (K (R (S x)) y ≡ K (S (R x)) y) →
            ¬ ((u v : Dir) → K u v ≡ z)
  nonzero z witness constant =
    witness (trans (constant (R (S x)) y) (sym (constant (S (R x)) y)))
