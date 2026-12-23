{-# OPTIONS --safe --without-K #-}

-- Facts and spacetime do not imply each other (collab message 077).
--
--   1. A premise about laws speaks about what is possible. It does not say
--      which course of events is the actual one. Law 0 speaks about the
--      actual course: something is not visible yet, and later it is.
--   2. If the laws allow a state of rest, then every premise about laws that
--      holds at all also holds in a world at rest. Nothing is ever settled
--      there. So no premise about laws implies Law 0.
--   3. There is a world with facts in which no finite price of the edge covers
--      what a region can share with its surroundings.
--
-- What this does not say: that the premises about spacetime hold in some
-- world. Nobody has proved that. If they hold in one, they hold in one
-- without facts.
module Opus.TwoStrands where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; _×_; _,_; cong; sym; trans; _≤_; z≤n; s≤s; _<_)

data Record : Set where
  none : Record
  saw : Bool → Record

record Laws : Set₁ where
  field
    State : Set
    next : State → State
    sees : State → Record

module _ (L : Laws) where
  open Laws L

  course : State → Nat → State
  course start zero = start
  course start (suc n) = next (course start n)

  -- Law 0, the least it can mean: some result is not visible yet, and later it is.
  Facts : State → Set
  Facts start = Σ Nat λ n → Σ Nat λ k → Σ Bool λ b →
    (sees (course start n) ≡ none) × (sees (course start (k + n)) ≡ saw b)

  Rest : State → Set
  Rest s = next s ≡ s

  stays : ∀ {s} → Rest s → ∀ n → course s n ≡ s
  stays rest zero = refl
  stays rest (suc n) = trans (cong next (stays rest n)) rest

  no-facts-at-rest : ∀ {s} → Rest s → ¬ Facts s
  no-facts-at-rest {s} rest (n , k , b , before , after) = clash (trans (sym before) (trans same after))
    where
      same : sees (course s n) ≡ sees (course s (k + n))
      same = cong sees (trans (stays rest n) (sym (stays rest (k + n))))
      clash : ¬ (none ≡ saw b)
      clash ()

------------------------------------------------------------------------
-- 2. No premise about laws implies facts

laws-do-not-give-facts : (Spacetime : Laws → Set) (L : Laws) → Spacetime L →
  Σ (Laws.State L) (Rest L) → (∀ L′ → Spacetime L′ → ∀ s → Facts L′ s) → ⊥
laws-do-not-give-facts Spacetime L holds (s , rest) implies = no-facts-at-rest L rest (implies L holds s)

------------------------------------------------------------------------
-- 3. Facts without a price

-- A choice has been made. The next step carries its result to a reader.
data Stage : Set where
  made read : Bool → Stage

carrying : Laws
carrying = record { State = Stage ; next = carry ; sees = look }
  where
    carry : Stage → Stage
    carry (made b) = read b
    carry (read b) = read b
    look : Stage → Record
    look (made _) = none
    look (read b) = saw b

facts : ∀ b → Facts carrying (made b)
facts b = 0 , 1 , b , refl , refl

-- A square of side r has an edge of 4 r and can share r x r pairs.
Covers : Nat → Set
Covers price = ∀ r → r * r ≤ (price * 4) * r

private
  grows : ∀ m n → n < (suc m + n)
  grows zero n = s≤s (same n)
    where
      same : ∀ n → n ≤ n
      same zero = z≤n
      same (suc n) = s≤s (same n)
  grows (suc m) n = up (grows m n)
    where
      up : ∀ {a b} → a ≤ b → a ≤ suc b
      up z≤n = z≤n
      up (s≤s p) = s≤s (up p)

  never : ∀ {a b} → a < b → ¬ (b ≤ a)
  never (s≤s p) (s≤s q) = never p q

no-price : ∀ price → ¬ Covers price
no-price price covers = never (grows (price * 4) _) (covers (suc (price * 4)))
