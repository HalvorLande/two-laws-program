{-# OPTIONS --safe --without-K #-}

-- Can the premises be true together? (collab message 091)
--
-- In our candidate world, free matter with weak gravity, the premises hold
-- only up to a small error. The error can be made as small as we like by
-- choosing another world of the same kind. What does that buy?
--
--   1. No contradiction can be derived from the premises up to any error.
--   2. Whatever follows from the premises up to some error is true in some
--      world. So such a derivation is not empty.
--   3. The limit of this: it does not show that the premises hold exactly
--      in any world. There is a simple counterexample.
--
-- Assumed as input: that such worlds exist. That is physics and argued in
-- the message. It is not proved here that our 20 steps tolerate an error.
module Opus.Together where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using (⊥; ¬_; _≤_; z≤n; s≤s; ≤-refl)

-- Holds n w: in world w the premises hold up to error 1/n.
module _ {World : Set} (Holds : Nat → World → Set) where

  AsCloseAsWeLike : Set
  AsCloseAsWeLike = ∀ n → Σ World λ w → Holds n w

  Exactly : Set
  Exactly = Σ World λ w → ∀ n → Holds n w

  no-contradiction : AsCloseAsWeLike → ∀ n → ¬ (∀ w → Holds n w → ⊥)
  no-contradiction close n clash with close n
  ... | w , holds = clash w holds

  not-empty : AsCloseAsWeLike → (Result : World → Set) → ∀ n
    → (∀ w → Holds n w → Result w) → Σ World Result
  not-empty close Result n derive with close n
  ... | w , holds = w , derive w holds

-- The counterexample: every single error can be reached, error zero cannot.
private
  too-far : ∀ n → ¬ (suc n ≤ n)
  too-far (suc n) (s≤s p) = too-far n p

close-but-not-exact : AsCloseAsWeLike _≤_
close-but-not-exact n = n , ≤-refl

never-exact : ¬ (Exactly _≤_)
never-exact (w , all) = too-far w (all (suc w))
