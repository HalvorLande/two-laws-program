{-# OPTIONS --safe --without-K #-}

-- Sprint 6, turn 3. Two people each do one thing, with a setting of their own.
-- Whoever acts first can only use the own setting. The skeleton of "no game needs more than a coin toss about who was first".
--
--   first-is-blind     whoever acts first cannot always name the other's setting
--   one-in-each-row    ... for each own setting there is at most one setting of the other that is named rightly
--   not-both           so if each case has someone who was first, the two cannot name each other's setting in every case
module Opus.S6_WhoWasFirst where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Opus.S2_AreaLaw using (sym; trans)
open import Opus.S2_MustAnswer using (⊥)

private
  apart : true ≡ false → ⊥
  apart ()

one-in-each-row : (says : Bool → Bool) → ∀ own other other' → says own ≡ other → says own ≡ other' → other ≡ other'
one-in-each-row says own other other' p q = trans (sym p) q

first-is-blind : (says : Bool → Bool) → (∀ own other → says own ≡ other) → ⊥
first-is-blind says always = apart (one-in-each-row says true true false (always true true) (always true false))

-- one way to play: either A is first and B may use both settings, or the other way round
data Play : Set where
  A-first : (a : Bool → Bool) (b : Bool → Bool → Bool) → Play
  B-first : (b : Bool → Bool) (a : Bool → Bool → Bool) → Play

says-A says-B : Play → Bool → Bool → Bool
says-A (A-first a b) x y = a x
says-A (B-first b a) x y = a x y
says-B (A-first a b) x y = b x y
says-B (B-first b a) x y = b y

not-both : (p : Play) → (∀ x y → Σ (says-A p x y ≡ y) λ _ → says-B p x y ≡ x) → ⊥
not-both (A-first a b) wins = first-is-blind a λ x y → fst (wins x y)
not-both (B-first b a) wins = first-is-blind b λ y x → snd (wins x y)
