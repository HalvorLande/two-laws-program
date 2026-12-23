{-# OPTIONS --safe --without-K #-}

-- Sprint 3, turn 17. A world that has come loose, and light with a finite range.
--
--   one-state    contact, a settled whole and (E) leave a loose world no openness at all
--   nearly       with errors: its openness is at most what (E) lacks plus half of what it shares
--   whole-number a number of alternatives that is at least one and less than two is one
--   takes-none   a fact that can be asked again sits in the room or in a loose world.
--                With one alternative it cannot sit in a loose world
--   endless-only a charge can be packed for every finite range, but the cost has no common limit
module Opus.S3_LooseWorlds where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Opus.S2_AreaLaw using (sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (⊥; _≤_; +assoc; +comm)

private
  left-zero : ∀ {a b} → a + b ≡ 0 → a ≡ 0
  left-zero {zero} _ = refl
  left-zero {suc a} ()

-- s: openness of the loose world, r: of all the rest, w: of both together, n: log of its number of alternatives
one-state : ∀ s r w n → w ≡ 0 → s + r ≡ w → s ≡ n → n ≡ 0
one-state s r w n settled contact even = trans (sym even) (left-zero (trans contact settled))

-- shares: what it shares with the rest although it touches nothing. lacks: how far it is from being open
nearly : ∀ s r w n shares lacks → w ≡ 0 → r ≡ s → s + r ≡ w + shares → n ≡ s + lacks → n + n ≡ shares + (lacks + lacks)
nearly s r .0 n shares lacks refl refl contact refl =
  trans (+assoc s lacks (s + lacks)) (trans (cong (s +_) (trans (sym (+assoc lacks s lacks))
    (trans (cong (_+ lacks) (+comm lacks s)) (+assoc s lacks lacks))))
    (trans (sym (+assoc s s (lacks + lacks))) (cong (_+ (lacks + lacks)) contact)))

whole-number : ∀ n → 1 ≤ n → suc n ≤ 2 → n ≡ 1
whole-number zero (d , ()) _
whole-number (suc zero) _ _ = refl
whole-number (suc (suc n)) _ (d , ())

data Or (A B : Set) : Set where
  inl : A → Or A B
  inr : B → Or A B

-- Two different answers would be two different states of whatever holds the fact.
takes-none : ∀ {Answer Room Loose : Set} (room : Answer → Room) (loose : Answer → Loose)
  → (∀ x y → Or (room x ≡ room y → x ≡ y) (loose x ≡ loose y → x ≡ y))
  → (∀ (a b : Loose) → a ≡ b)
  → ∀ x y → room x ≡ room y → x ≡ y
takes-none room loose sits one x y same with sits x y
... | inl told = told same
... | inr told = told (one (loose x) (loose y))

-- cost r: what packing a charge costs when the range is r. Every range has its cost, and no cost serves them all.
endless-only : (cost : Nat → Nat) → (∀ r → r ≤ cost r) → ∀ limit → (∀ r → cost r ≤ limit) → ⊥
endless-only cost grows limit enough with grows (suc limit) | enough (suc limit)
... | d , p | c , q = too-much limit (d + c) (trans (sym (+assoc (suc limit) d c)) (trans (cong (_+ c) p) q))
  where
  too-much : ∀ l k → suc l + k ≡ l → ⊥
  too-much zero k ()
  too-much (suc l) k eq = too-much l k (down eq)
    where
    down : ∀ {a b} → suc a ≡ suc b → a ≡ b
    down refl = refl
