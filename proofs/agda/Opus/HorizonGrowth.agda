{-# OPTIONS --safe --without-K #-}

-- Does the strengthened Law 0 fix a finite entropy price for area?
--
--   1. No. One and the same world meets Law0⁺ with a boundary of fixed
--      area that seals ever more records (no finite price), and with an
--      area that pays one unit per record.
--   2. But if a finite price holds, and whatever is held must fit into
--      the states its boundary allows, then the area outgrows every
--      bound, on every lawful history. A horizon whose area is bounded
--      for ever is excluded.
--
-- "Must fit" is the premise `Embodied` below. LawZeroStrong.md reads
-- "held" as available, not as stored, so this premise is an addition.
module Opus.HorizonGrowth where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Bool using (false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥-elim; ¬_; _×_; _,_; _⊎_; inl; inr; _≤_; z≤n; s≤s; ≤-trans; _<_; subst)
open import Wall1.LawZero
open import Wall1.LawZeroStrong
open import Wall1.FlatHistory using (height)

private
  irreflexive : ∀ {n} → ¬ (suc n ≤ n)
  irreflexive (s≤s p) = irreflexive p

  compare : ∀ a b → (a ≤ b) ⊎ (suc b ≤ a)
  compare zero b = inl z≤n
  compare (suc a) zero = inr (s≤s z≤n)
  compare (suc a) (suc b) with compare a b
  ... | inl p = inl (s≤s p)
  ... | inr p = inr (s≤s p)

------------------------------------------------------------------------
-- 1. A finite price is not implied

-- Every record sealed so far costs at most `price` units per unit area.
Priced : (W : World) → (World.State W → Nat) → (World.State W → Nat) → Nat → Set
Priced W sealed area price = ∀ r → World.Lawful W r → ∀ n →
  sealed (World.at W r n) ≤ price * area (World.at W r n)

private
  one-unit : ∀ p → p * 1 ≡ p
  one-unit zero = refl
  one-unit (suc p) rewrite one-unit p = refl

  no-more : ∀ n → n ≤ 1 * n
  no-more zero = z≤n
  no-more (suc n) = s≤s (no-more n)

  later : ∀ r n → height (World.at Growing r n) ≡ n
  later = Grown.clock

  some : Σ (World.Run Growing) (World.Lawful Growing)
  some = Grown.seals (λ _ → false) , Grown.lawful (λ _ → false)

-- The world is the same, and so is its proof of Law0⁺.
free : Σ (Law0⁺ Growing) λ _ → ∀ price → ¬ Priced Growing height (λ _ → 1) price
free = consistent , λ price paid → irreflexive
  (subst (λ k → suc price ≤ k) (one-unit price)
    (subst (λ k → k ≤ price * 1) (later (fst some) (suc price))
      (paid (fst some) (snd some) (suc price))))

paid-for : Σ (Law0⁺ Growing) λ _ → Priced Growing height height 1
paid-for = consistent , λ r _ n → no-more (height (World.at Growing r n))

------------------------------------------------------------------------
-- 2. With a finite price, a bounded horizon is excluded

module _ {W : World} {S : Setting W} (H : Holdings S) where
  open World W
  open Setting S
  open Holdings H

  -- `states a` is the number of states a boundary of area a allows.
  -- That it is a number at all is the finite price.
  record Embodied (area : State → Nat) (states : Nat → Nat) : Set where
    field
      more : ∀ {a b} → a ≤ b → states a ≤ states b
      fits : ∀ {s v} (A : Held s v) → size A ≤ states (area s)

  -- On every lawful history, after every moment, the area is larger
  -- than any number named in advance.
  outgrows : ∀ {area states} → Embodied area states → Living S H →
    ∀ r → Lawful r → ∀ limit N → Σ Nat λ m → (N ≤ m) × (limit < area (at r m))
  outgrows {area} {states} E L r ok limit N
    with Consequences.grows H L r ok (suc (states limit)) one other plural N
  ... | m , le , A , big with compare (area (at r m)) limit
  ...   | inr beyond = m , le , beyond
  ...   | inl within = ⊥-elim (irreflexive
    (≤-trans big (≤-trans (Embodied.fits E A) (Embodied.more E within))))

  -- One lawful history whose horizon has a final size, as with a positive
  -- cosmological constant, is enough to break the law.
  final-size-excluded : ∀ {area states} → Embodied area states →
    ∀ r → Lawful r → ∀ limit → (∀ n → area (at r n) ≤ limit) → ¬ Living S H
  final-size-excluded E r ok limit small L with outgrows E L r ok limit 0
  ... | m , _ , beyond = irreflexive (≤-trans beyond (small m))

  -- The premise is not empty: every system of holdings fits some area.
  embodiable : Embodied (λ s → fst (room s)) (λ a → a)
  embodiable = record { more = λ p → p ; fits = λ {s} {v} A → snd (room s) v A }

-- All demands together have a model: Law0⁺, finite price, growing area.
together : Σ (Law0⁺ Growing) λ L →
  Σ (World.State Growing → Nat) λ area → Embodied (Law0⁺.holdings L) area (λ a → a)
together = consistent , _ , embodiable (Law0⁺.holdings consistent)
