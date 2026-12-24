{-# OPTIONS --safe --without-K #-}

-- Sprint 6, turn 1. What stands between two things.
-- An open thing is written as the list of its alternatives. A step that loses nothing takes each alternative along by itself.
-- This is the skeleton only. That a step does so is row C with row 1, and it is not proved here.
--
--   no-answer       a go-between that is settled after every step lands in the same place whatever the other thing was
--   answer-opens    ... so if it answers to the other thing at all, there is a case where it is open
--   can-steer       it can still steer the other thing
--   each-by-itself  two questions with the same mean wherever things are clear have the same answer in every alternative
--   falls-apart     if B ends differently for two places of A, no single state of B fits both
module Opus.S6_GoBetween where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Opus.S2_AreaLaw using (sym; trans)
open import Opus.S2_MustAnswer using (⊥)

private
  map : {A B : Set} → (A → B) → List A → List B
  map f [] = []
  map f (x ∷ xs) = f x ∷ map f xs

-- every alternative in the list has the go-between at the same place
data AllAt {M Q : Set} (m : M) : List (Σ M λ _ → Q) → Set where
  none : AllAt m []
  more : ∀ {x xs} → fst x ≡ m → AllAt m xs → AllAt m (x ∷ xs)

Settled : {M Q : Set} → List (Σ M λ _ → Q) → Set
Settled {M} xs = Σ M λ m → AllAt m xs

module Step {M Q : Set} (step : (Σ M λ _ → Q) → Σ M λ _ → Q) where

  -- the go-between is settled at m, the other thing is open between the alternatives in qs
  after : M → List Q → List (Σ M λ _ → Q)
  after m qs = map (λ q → step (m , q)) qs

  AlwaysSettled : Set
  AlwaysSettled = ∀ m qs → Settled (after m qs)

  no-answer : AlwaysSettled → ∀ m q q' → fst (step (m , q)) ≡ fst (step (m , q'))
  no-answer always m q q' with always m (q ∷ q' ∷ [])
  ... | _ , more a (more b none) = trans a (sym b)

  answer-opens : ∀ m q q' → (fst (step (m , q)) ≡ fst (step (m , q')) → ⊥) → Settled (after m (q ∷ q' ∷ [])) → ⊥
  answer-opens m q q' differ (_ , more a (more b none)) = differ (trans a (sym b))

-- a settled thing that steers: the other thing is turned over or left alone
module Example where
  flip : Bool → Bool
  flip true = false
  flip false = true

  steer : (Σ Bool λ _ → Bool) → Σ Bool λ _ → Bool
  steer (true , q) = true , flip q
  steer (false , q) = false , q

  can-steer : Step.AlwaysSettled steer
  can-steer true qs = true , go qs
    where
    go : ∀ qs → AllAt true (Step.after steer true qs)
    go [] = none
    go (_ ∷ qs) = more refl (go qs)
  can-steer false qs = false , go qs
    where
    go : ∀ qs → AllAt false (Step.after steer false qs)
    go [] = none
    go (_ ∷ qs) = more refl (go qs)

-- a mean is a way to give every question a number in every state. In a clear state it is the answer itself
module Means {Alternative State Number : Set}
             (clear : Alternative → State)
             (mean : (Alternative → Number) → State → Number)
             (mean-of-clear : ∀ X a → mean X (clear a) ≡ X a) where

  each-by-itself : ∀ X Y → (∀ s → mean X s ≡ mean Y s) → ∀ a → X a ≡ Y a
  each-by-itself X Y same a = trans (sym (mean-of-clear X a)) (trans (same (clear a)) (mean-of-clear Y a))

-- A is open between two places. If one state of B fitted both, B would end the same way for both
falls-apart : {Place B : Set} (ends : Place → B → B) (here there : Place) (b : B) →
              (ends here b ≡ ends there b → ⊥) →
              (Σ B λ one → Σ (ends here b ≡ one) λ _ → ends there b ≡ one) → ⊥
falls-apart ends here there b differ (one , p , q) = differ (trans p (sym q))
