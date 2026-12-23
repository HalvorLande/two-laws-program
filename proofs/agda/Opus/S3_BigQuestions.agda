{-# OPTIONS --safe --without-K #-}

-- Sprint 3, turn 7. No small parts are needed.
--
--   reaches-all   if every question can be moved into a region S, and what cannot be reached
--                 by asking in S cannot be reached by moved questions either, then nothing
--                 at all is out of reach from S. S need not contain any small question
--   moved-too     what can be asked in a region is what disturbs nobody outside it. If the
--                 regions outside move as they should, then so does the region, also a ring
module Opus.S3_BigQuestions where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

module _ {Question Shift : Set}
  (move : Shift → Question → Question)
  (InS : Question → Set)                                -- can be asked in S
  (Missed : Question → Set)                             -- gives nothing towards the state in doubt
  (fits : ∀ q → Σ Shift λ g → Σ Question λ b → Σ (InS b) λ _ → move g b ≡ q)
  (spreads : (∀ b → InS b → Missed b) → ∀ g b → InS b → Missed (move g b)) where
  -- `fits` is finite reach: every question is asked within some distance, and S holds balls of any size.
  -- `spreads` is positive energy: what vanishes for small shifts vanishes for all shifts

  reaches-all : (∀ b → InS b → Missed b) → ∀ q → Missed q
  reaches-all none q with fits q
  ... | g , b , inside , refl = spreads none g b inside

module _ {Question Region : Set}
  (_⊥_ : Question → Question → Set)                     -- do not disturb each other
  (Asked : Region → Question → Set)                     -- for convex regions
  (Outside : Region → Region → Set)                     -- a convex region lies outside a region of any shape
  (move back : Question → Question) (moveᴿ backᴿ : Region → Region)
  (fair : ∀ {a b} → a ⊥ back b → move a ⊥ b)
  (convex : ∀ C q → Asked C q → Asked (backᴿ C) (back q))
  (stays-out : ∀ R C → Outside (moveᴿ R) C → Outside R (backᴿ C)) where

  AskedIn : Region → Question → Set
  AskedIn R q = ∀ C → Outside R C → ∀ c → Asked C c → q ⊥ c

  moved-too : ∀ R q → AskedIn R q → AskedIn (moveᴿ R) (move q)
  moved-too R q quiet C out c asked = fair (quiet (backᴿ C) (stays-out R C out) (back c) (convex C c asked))
