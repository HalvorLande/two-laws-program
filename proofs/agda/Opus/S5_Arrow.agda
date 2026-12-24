{-# OPTIONS --safe --without-K #-}

-- Sprint 5, turn 17. Light and memory are one arrow, and a floor for heat.
--
--   nested       if one moment can have reached another, its room so far lies inside the other's
--   no-return    where the room has really grown, there is no way back. The direction is in the words "so far"
--   common-past  what shares has a past in common, when what has none shares nothing (2c)
--   both-from    ... and then there is a moment that both have in their rooms so far
--   never-below  what is open place by place is never less than it was when nothing was shared
module Opus.S5_Arrow where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Opus.S2_AreaLaw using (sym; trans; cong)
open import Opus.S2_MustAnswer using (⊥)

-- ---------------------------------------------------------- 1. light

module Light {M : Set} (_⟶_ : M → M → Set) (join : ∀ {a b c} → a ⟶ b → b ⟶ c → a ⟶ c) where

  -- What is in the room so far of the moment m: all that can have reached m.
  Room : M → M → Set
  Room m x = x ⟶ m

  nested : ∀ {m n} → m ⟶ n → ∀ x → Room m x → Room n x
  nested go x here = join here go

  Grown : M → M → Set
  Grown m n = Σ M λ x → Σ (Room n x) λ _ → Room m x → ⊥

  no-return : ∀ {m n} → Grown m n → n ⟶ m → ⊥
  no-return (x , in-n , not-in-m) back = not-in-m (join in-n back)

  -- -------------------------------------------------------- 2. memory

  module Memory (Shares : M → M → Set)
                (apart : ∀ a b → (∀ x → Room a x → Room b x → ⊥) → Shares a b → ⊥) where

    common-past : ∀ a b → Shares a b → ((Σ M λ x → Σ (Room a x) λ _ → Room b x) → ⊥) → ⊥
    common-past a b s none = apart a b (λ x p q → none (x , p , q)) s

    -- The moments later than both also have it. So a common future follows from meeting, but shows nothing by itself.
    both-from : ∀ {a b n} → a ⟶ n → b ⟶ n → ∀ x → Room a x → Room b x → Room n x
    both-from to _ x p _ = join p to

-- ---------------------------------------------------------- 3. heat, in bits

data _≤_ : Nat → Nat → Set where
  more : ∀ {a} k → a ≤ (a + k)

record State : Set where
  field
    place-by-place : Nat            -- openness of each place, added up
    whole          : Nat            -- openness of all of them together
    shared         : Nat
    balance        : place-by-place ≡ whole + shared

open State

never-below : (start now : State) → shared start ≡ 0 → whole now ≡ whole start → place-by-place start ≤ place-by-place now
never-below s n none kept = carry (more (shared n)) (sym from) to
  where
  plus-zero : ∀ a → a + 0 ≡ a
  plus-zero zero = refl
  plus-zero (suc a) = cong suc (plus-zero a)
  from : place-by-place s ≡ whole s
  from = trans (balance s) (trans (cong (whole s +_) none) (plus-zero (whole s)))
  to : whole s + shared n ≡ place-by-place n
  to = sym (trans (balance n) (cong (_+ shared n) kept))
  carry : ∀ {a a' b b'} → a ≤ b → a ≡ a' → b ≡ b' → a' ≤ b'
  carry p refl refl = p
