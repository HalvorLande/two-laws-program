{-# OPTIONS --safe --without-K #-}

-- Sprint 4, turn 3. One strength for all, without collisions and without pieces.
--
--   keeps-relative   a change shifts one thing by f and another by g. If how they lie to each other
--                    stays the same, then f = g
--   adds-up          what is read far away adds up over bodies and depends on the total only.
--                    Then every body counts with the same strength
--   nothing-to-ask   if a change that nobody can see takes every case to every other case, then every
--                    question that nobody outside may notice has one and the same answer
--   left-alone       what is left alone by every question about a pair that keeps the total alone,
--                    is the same for all cases with the same total
module Opus.S4_NoCollisions where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Opus.S2_AreaLaw using (sym; trans; cong)
open import Opus.S2_MustAnswer using (+0; +assoc; +comm; cancelˡ)

private
  one : ∀ a → a * 1 ≡ a
  one zero = refl
  one (suc a) = cong suc (one a)

  none : ∀ a → a * 0 ≡ 0
  none zero = refl
  none (suc a) = none a

-- Places x and y. "How they lie to each other" is the same before and after: x + (y after) = (x after) + y.
keeps-relative : ∀ f g x y → x + (y + g) ≡ (x + f) + y → f ≡ g
keeps-relative f g x y same = sym (cancelˡ (x + y) g f
  (trans (+assoc x y g) (trans same (trans (+assoc x f y) (trans (cong (x +_) (+comm f y)) (sym (+assoc x y f)))))))

adds-up : ∀ f g h → (∀ p q → f * p + g * q ≡ h * (p + q)) → f ≡ g
adds-up f g h total = trans first (sym second)
  where
  first : f ≡ h
  first = trans (sym (one f)) (trans (sym (+0 (f * 1))) (trans (cong (f * 1 +_) (sym (none g))) (trans (total 1 0) (one h))))
  second : g ≡ h
  second = trans (sym (one g)) (trans (cong (_+ g * 1) (sym (none f))) (trans (total 0 1) (one h)))

nothing-to-ask : {Case Answer Change : Set} (change : Change → Case → Case) (question : Case → Answer) →
  (∀ c x → question (change c x) ≡ question x) →
  (∀ x y → Σ Change λ c → change c x ≡ y) →
  ∀ x y → question x ≡ question y
nothing-to-ask change question unseen reach x y with reach x y
... | c , refl = sym (unseen c x)

-- An operation inside takes cases to cases and keeps the total. What is read outside is not changed by any of them.
left-alone : {Case Total Reading : Set} (total : Case → Total) (reading : Case → Reading) →
  ((act : Case → Case) → (∀ x → total (act x) ≡ total x) → ∀ x → reading (act x) ≡ reading x) →
  (swap : ∀ x y → total x ≡ total y → Σ (Case → Case) λ act → Σ (∀ z → total (act z) ≡ total z) λ _ → act x ≡ y) →
  ∀ x y → total x ≡ total y → reading x ≡ reading y
left-alone total reading quiet swap x y same with swap x y same
... | act , keeps , refl = sym (quiet act keeps x)
