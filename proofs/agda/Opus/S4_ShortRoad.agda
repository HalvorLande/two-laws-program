{-# OPTIONS --safe --without-K #-}

-- Sprint 4, turn 5. The short road to relativity.
--
--   like-the-field     at second order the source of the ripples is kept at a place where a thing feels a
--                      pull. Then the thing has the strength of the field itself, or none at all
--   flow-follows       the flow of a side is fixed by the side and the empty state. A move that leaves the
--                      empty state alone then takes the flow of a side to the flow of the moved side
--   same-flow          two flows with the same change under every shift differ by something no shift changes.
--                      If nothing of that kind exists but zero, they are the same
module Opus.S4_ShortRoad where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Opus.S2_AreaLaw using (sym; trans; cong)
open import Opus.S2_MustAnswer using (⊥; +comm; cancelˡ)

data Either (A B : Set) : Set where
  left  : A → Either A B
  right : B → Either A B

private
  absurd : {A : Set} → ⊥ → A
  absurd ()

  no : ∀ {n} → 0 ≡ suc n → ⊥
  no ()

  pred-eq : ∀ {a b} → suc a ≡ suc b → a ≡ b
  pred-eq refl = refl

  divide : ∀ d a b → a * suc d ≡ b * suc d → a ≡ b
  divide d zero zero eq = refl
  divide d zero (suc b) eq = absurd (no eq)
  divide d (suc a) zero eq = absurd (no (sym eq))
  divide d (suc a) (suc b) eq = cong suc (divide d a b (cancelˡ d (a * suc d) (b * suc d) (pred-eq eq)))

-- The pull on a thing of strength f is f * push. What the thing hands on counts f times, what the field
-- takes up counts g times.
like-the-field : ∀ f g push → f * (suc push * f) ≡ g * (suc push * f) → Either (f ≡ 0) (f ≡ g)
like-the-field zero g push kept = left refl
like-the-field (suc f) g push kept = right (divide (f + push * suc f) (suc f) g kept)

module _ {Side State Flow Move : Set}
  (side : Move → Side → Side) (state : Move → State → State) (carry : Move → Flow → Flow)
  (flow : Side → State → Flow)
  (fixed-by : ∀ m s e → flow (side m s) (state m e) ≡ carry m (flow s e)) where

  flow-follows : (empty : State) → (∀ m → state m empty ≡ empty) →
    ∀ m s → flow (side m s) empty ≡ carry m (flow s empty)
  flow-follows empty alike m s = trans (cong (flow (side m s)) (sym (alike m))) (fixed-by m s empty)

same-flow : (flow boost rest : Nat → Nat) →
  (∀ s → flow s ≡ boost s + rest s) →
  (∀ s → rest s ≡ rest 0) → (rest 0 ≡ 0) → ∀ s → flow s ≡ boost s
same-flow flow boost rest split unmoved none s =
  trans (split s) (trans (cong (boost s +_) (trans (unmoved s) none)) (+comm (boost s) 0))
