{-# OPTIONS --safe --without-K #-}

-- Where everything is settled, no change is little (Sprint 6, turn 19).
--
--   1. A flip of one yes or no has no half: there is no rule that, done
--      twice, turns yes into no and no into yes.
--   2. Two different lists of settled answers differ for sure: there is a
--      question to which one says yes and the other no.
--
-- So a world in which two alike things change each other little by little
-- cannot have all its answers settled.
module Opus.S6_HalfAFlip where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; inl; inr; cong; sym; trans)
open import Opus.S6_FewerClauses using (not; Fin; search)

no-half-flip : (g : Bool → Bool) → ¬ (∀ b → g (g b) ≡ not b)
no-half-flip g half with g true in t | g false in f
... | true  | _     = clash (trans (sym t) (trans (cong g (sym t)) (half true)))
  where clash : ¬ (true ≡ false)
        clash ()
... | false | false = clash (trans (sym f) (trans (cong g (sym f)) (half false)))
  where clash : ¬ (false ≡ true)
        clash ()
... | false | true  = clash (trans (sym (trans (cong g (sym t)) (half true))) f)
  where clash : ¬ (false ≡ true)
        clash ()

settled-differ-for-sure : ∀ n (s t : Fin n → Bool) → ¬ (∀ q → s q ≡ t q) →
                          Σ (Fin n) (λ q → ¬ (s q ≡ t q))
settled-differ-for-sure n s t different with search n s t
... | inl same = ⊥-elim (different same)
... | inr some = some
