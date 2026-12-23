{-# OPTIONS --safe --without-K #-}

-- Sprint 3, turn 9. What weighs is energy, also where nothing flies apart in pieces.
--
--   fair-light      a flash of weight w and energy e passes matter with weight W and energy E
--                   (both along the ray of the flash). Kick and counter-kick agree: w * E = e * W.
--                   If this holds for light as matter too, all light has the same weight for
--                   its energy
--   energy-weighs   then W = κ * E for all matter, with the κ of light
--   never-below     if W is never negative, then energy is at least momentum along the ray
module Opus.S3_NoPieces where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Opus.S2_AreaLaw using (sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (⊥; pred; _≤_; +assoc; +comm)
open import Opus.S2_SamePrice using (cancel)

private
  absurd : {A : Set} → ⊥ → A
  absurd ()

module _ {Light Matter : Set} (as-matter : Light → Matter)
  (w e : Light → Nat) (W E : Matter → Nat)
  (kick : ∀ l m → w l * E m ≡ e l * W m)               -- what the flash gives is what it gets
  (sameW : ∀ l → W (as-matter l) ≡ w l) (sameE : ∀ l → E (as-matter l) ≡ e l) where

  fair-light : ∀ l k → w l * e k ≡ e l * w k
  fair-light l k = trans (cong (w l *_) (sym (sameE k))) (trans (kick l (as-matter k)) (cong (e l *_) (sameW k)))

  -- measured with a flash of energy 1, whose weight is then κ
  energy-weighs : ∀ l → e l ≡ 1 → ∀ m → W m ≡ w l * E m
  energy-weighs l unit m = sym (trans (kick l m) (trans (cong (_* W m) unit) (one (W m))))
    where
    one : ∀ n → 1 * n ≡ n
    one zero = refl
    one (suc n) = cong suc (one n)

-- κ * energy = κ * momentum + W, with W a natural number, so not negative
never-below : ∀ κ energy momentum W → suc κ * energy ≡ suc κ * momentum + W → momentum ≤ energy
never-below κ energy zero W eq = energy , refl
never-below κ zero (suc p) W eq = absurd (no (trans (sym (nil κ)) eq))
  where
  nil : ∀ k → k * 0 ≡ 0
  nil zero = refl
  nil (suc k) = nil k
  no : ∀ {n} → 0 ≡ suc n → ⊥
  no ()
never-below κ (suc a) (suc p) W eq with never-below κ a p W (cancel (suc κ) (trans (sym (more (suc κ) a)) (trans eq (trans (cong (_+ W) (more (suc κ) p)) (+assoc (suc κ) (suc κ * p) W)))))
  where
  swap : ∀ x y z → x + (y + z) ≡ y + (x + z)
  swap x y z = trans (sym (+assoc x y z)) (trans (cong (_+ z) (+comm x y)) (+assoc y x z))
  more : ∀ k n → k * suc n ≡ k + k * n
  more zero n = refl
  more (suc k) n = cong suc (trans (cong (n +_) (more k n)) (swap n k (k * n)))
... | d , q = d , cong suc q
