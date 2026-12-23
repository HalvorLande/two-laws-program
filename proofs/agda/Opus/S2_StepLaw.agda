{-# OPTIONS --safe --without-K #-}

-- Sprint 2, turn 5. Can a law that judges one step at a time make sure that
-- no method of betting ever keeps winning?
--
-- Not if the law can always name a lawful next answer: then there is a
-- lawful history and a method that is right every single time. The proof
-- needs no assumption about which steps are open or forced.
--
-- The converse is not claimed. A step law for which NO rule names a lawful
-- next answer can do it (closed sets of unbeatable sequences exist).
module Opus.S2_StepLaw where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

-- What has happened, newest answer first.
Past : Set
Past = List Bool

record StepLaw : Set₁ where
  field
    Legal : Past → Bool → Set
    next : ∀ p → Σ Bool (Legal p)

-- A method sees the past and names the next answer.
Method : Set
Method = Past → Bool

past : (Nat → Bool) → Nat → Past
past s zero = []
past s (suc n) = s n ∷ past s n

same : Bool → Bool → Nat
same false false = 1
same true true = 1
same false true = 0
same true false = 0

same-refl : ∀ b → same b b ≡ 1
same-refl false = refl
same-refl true = refl

-- How often the method was right in the first n steps.
right : Method → (Nat → Bool) → Nat → Nat
right m s zero = 0
right m s (suc n) = same (m (past s n)) (s n) + right m s n

module _ (L : StepLaw) where
  open StepLaw L

  Lawful : (Nat → Bool) → Set
  Lawful s = ∀ n → Legal (past s n) (s n)

  follow : Method
  follow p = fst (next p)

  line : Nat → Past
  line zero = []
  line (suc n) = follow (line n) ∷ line n

  run : Nat → Bool
  run n = follow (line n)

  past-is-line : ∀ n → past run n ≡ line n
  past-is-line zero = refl
  past-is-line (suc n) = cong (run n ∷_) (past-is-line n)

  run-lawful : Lawful run
  run-lawful n rewrite past-is-line n = snd (next (line n))

  always-right : ∀ n → right follow run n ≡ n
  always-right zero = refl
  always-right (suc n)
    rewrite past-is-line n | same-refl (run n) = cong suc (always-right n)

  -- So such a law cannot promise that every method is wrong now and then.
  no-promise : ¬ (∀ s → Lawful s → ∀ m → Σ Nat λ n → ¬ (right m s n ≡ n))
  no-promise promise with promise run run-lawful follow
  ... | n , wrong = wrong (always-right n)
