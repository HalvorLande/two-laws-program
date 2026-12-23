{-# OPTIONS --safe --without-K #-}

-- One time and open choices (message 049).
--
--   1. If signals can go from a choice back to that same choice, its
--      result can be seen there before it is made. So the choice is not
--      open.
--   2. With two times such a round trip exists: four steps, each of them
--      a pure step in time. With one time, steps forward never close.
--
-- "Open" is the strong reading of Law 0: a choice is open at a place if
-- no viewpoint there can already see its result.
--
-- What this does not say: that signals can in fact take the round trip.
-- That is the premise that signals may follow any time-like path.
module Opus.OneTime where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity
  using (¬_; _≤_; z≤n; s≤s)

------------------------------------------------------------------------
-- 1. Signals, sight and open choices

data Trip {Place : Set} (Step : Place → Place → Set) : Place → Place → Set where
  one  : ∀ {a b} → Step a b → Trip Step a b
  then : ∀ {a b c} → Step a b → Trip Step b c → Trip Step a c

-- The result of a choice made at c can be seen wherever signals from c arrive.
CanSee : {Place : Set} (Step : Place → Place → Set) → Place → Place → Set
CanSee Step at choice = Trip Step choice at

Open : {Place : Set} (Step : Place → Place → Set) → Place → Set
Open Step choice = ¬ CanSee Step choice choice

round-trip-closes-choice : ∀ {Place : Set} {Step : Place → Place → Set} {c : Place} →
  Trip Step c c → ¬ Open Step c
round-trip-closes-choice trip open′ = open′ trip

------------------------------------------------------------------------
-- 2. Two times

record Times₂ : Set where
  constructor _,_
  field first second : Nat

-- A step in one of the two times, in either direction. All are time-like,
-- and with two times each can be turned into every other.
data Step₂ : Times₂ → Times₂ → Set where
  up     : ∀ {a b} → Step₂ (a , b) (suc a , b)
  across : ∀ {a b} → Step₂ (a , b) (a , suc b)
  down   : ∀ {a b} → Step₂ (suc a , b) (a , b)
  back   : ∀ {a b} → Step₂ (a , suc b) (a , b)

round-trip : ∀ p → Trip Step₂ p p
round-trip (a , b) = then up (then across (then down (one back)))

nothing-open₂ : ∀ p → ¬ Open Step₂ p
nothing-open₂ p = round-trip-closes-choice (round-trip p)

------------------------------------------------------------------------
-- 3. One time

-- Forward by at least one unit. With one time, no path that stays
-- time-like can turn from forward to backward.
Step₁ : Nat → Nat → Set
Step₁ a b = suc a ≤ b

private
  ≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
  ≤-trans z≤n       _         = z≤n
  ≤-trans (s≤s a≤b) (s≤s b≤c) = s≤s (≤-trans a≤b b≤c)

  weaker : ∀ {a b} → suc a ≤ b → a ≤ b
  weaker {zero}  _        = z≤n
  weaker {suc a} (s≤s le) = s≤s (weaker le)

  too-big : ∀ n → ¬ (suc n ≤ n)
  too-big (suc n) (s≤s le) = too-big n le

forward : ∀ {a b} → Trip Step₁ a b → suc a ≤ b
forward (one s)    = s
forward (then s t) = ≤-trans s (weaker (forward t))

all-open₁ : ∀ t → Open Step₁ t
all-open₁ t trip = too-big t (forward trip)
