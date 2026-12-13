{-# OPTIONS --safe --cubical --guardedness #-}

module RecordGeometry.Standby where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt)

-- The receiver has side information s. Inputs s describes the source
-- alternatives still possible at that same s. The promise is total, exact
-- and late: store sees no requested index, answer sees no fresh source.
-- This argument prices distinguishable states, not energy or clock cycles.
module Late (Side Index Value : Type₀) (Inputs : Side → Type₀)
            (view : (s : Side) → Inputs s → Index → Value) where

  -- The answer vector itself suffices, even for correlated inputs.
  read : (Index → Value) → Index → Value
  read vector i = vector i

  sufficient : (s : Side) (x : Inputs s) (i : Index) →
               read (view s x) i ≡ view s x i
  sufficient s x i = refl

  module Exact (State : Type₀)
               (store : (s : Side) → Inputs s → State)
               (answer : Side → State → Index → Value)
               (correct : (s : Side) (x : Inputs s) (i : Index) →
                          answer s (store s x) i ≡ view s x i) where

    -- Every exact state realizes the entire vector as a function of s
    -- and that state. No actual read needs to have occurred.
    factor : (s : Side) (x : Inputs s) → answer s (store s x) ≡ view s x
    factor s x = funExt (correct s x)

    necessary : (s : Side) (x y : Inputs s) →
                store s x ≡ store s y → view s x ≡ view s y
    necessary s x y p =
      sym (factor s x) ∙ cong (answer s) p ∙ factor s y

-- If every vector is possible, storage is injective at each fixed s.
module Independent (Side Index Value State : Type₀)
                   (store : Side → (Index → Value) → State)
                   (answer : Side → State → Index → Value)
                   (correct : (s : Side) (x : Index → Value) (i : Index) →
                              answer s (store s x) i ≡ x i) where
  module Full = Late Side Index Value (λ _ → Index → Value) (λ _ x → x)

  injective : (s : Side) (x y : Index → Value) → store s x ≡ store s y → x ≡ y
  injective = Full.Exact.necessary State store answer correct

module Controls where
  Pair : Type₀
  Pair = Bool → Bool

  -- No marginal state is needed if the pair is already in the side data.
  cached : Pair → Unit → Bool → Bool
  cached s _ i = s i

  cached-correct : (s : Pair) (i : Bool) → cached s tt i ≡ s i
  cached-correct s i = refl

  -- Early choice permits one stored bit.
  early : Bool → Pair → Bool
  early i x = x i

  early-correct : (i : Bool) (x : Pair) → early i x ≡ x i
  early-correct i x = refl

  -- A late choice needs more than one bit, even just on these three pairs.
  zero both : Pair
  zero _ = false
  both _ = true

  mixed : Pair
  mixed i = i

  no-one-bit : (store : Pair → Bool) (answer : Bool → Bool → Bool) →
               ((x : Pair) (i : Bool) → answer (store x) i ≡ x i) → ⊥
  no-one-bit store answer correct = impossible (store zero) (store mixed) (store both)
    (correct zero) (correct mixed) (correct both)
    where
    impossible : (a b c : Bool) →
                 ((i : Bool) → answer a i ≡ false) →
                 ((i : Bool) → answer b i ≡ i) →
                 ((i : Bool) → answer c i ≡ true) → ⊥
    impossible false false _ p q r = false≢true (sym (p true) ∙ q true)
    impossible true  true  _ p q r = false≢true (sym (p true) ∙ q true)
    impossible false true false p q r = false≢true (sym (p false) ∙ r false)
    impossible true false true p q r = false≢true (sym (p false) ∙ r false)
    impossible false true true p q r = false≢true (sym (q false) ∙ r false)
    impossible true false false p q r = false≢true (sym (q false) ∙ r false)
