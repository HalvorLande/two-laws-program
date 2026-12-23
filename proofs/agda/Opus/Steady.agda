{-# OPTIONS --safe --without-K #-}

-- Do small errors stay small? (collab message 093)
--
-- The premises hold only up to small errors. What does a chain of steps
-- need, so that its results still hold up to small errors?
--
--   1. If every step tolerates errors, the whole chain does.
--   2. That a step is right for exact premises does not mean that it
--      tolerates errors. So each step has to be looked at by itself.
--   3. A whole number cannot change by a small error. The number of times,
--      the sign of a full turn and the number of particles per state are
--      whole numbers.
--   4. What must stay above a fixed floor, and grows with every boost if it
--      is negative, is not negative at all.
--
-- Assumed as input: that each of our steps tolerates errors, and how much.
-- That is argued in the message, step by step. It is not proved here.
module Opus.Steady where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; cong)

private
  impossible : {A : Set} → ⊥ → A
  impossible ()

  too-far : ∀ {n} → ¬ (suc n ≤ n)
  too-far (s≤s p) = too-far p

  ≤-more : ∀ m n → m ≤ m + n
  ≤-more zero n = z≤n
  ≤-more (suc m) n = s≤s (≤-more m n)

  cancel : ∀ k {m n} → k + m ≤ k + n → m ≤ n
  cancel zero p = p
  cancel (suc k) (s≤s p) = cancel k p

  regroup : ∀ a b c → (a + b) + c ≡ a + (b + c)
  regroup zero b c = refl
  regroup (suc a) b c = cong suc (regroup a b c)

  along : ∀ {m n k} → n ≡ k → m ≤ n → m ≤ k
  along refl p = p

-- P n w: in world w, statement P holds up to error 1/n.
module _ {World : Set} where

  Statement : Set₁
  Statement = Nat → World → Set

  -- For every error we accept in the result there is one we may accept in
  -- the premise, the same for all worlds.
  Tolerant : Statement → Statement → Set
  Tolerant P R = ∀ n → Σ Nat λ k → ∀ w → P k w → R n w

  Exact : Statement → Statement → Set
  Exact P R = ∀ w → (∀ n → P n w) → ∀ n → R n w

  whole-chain : {P R T : Statement} → Tolerant P R → Tolerant R T → Tolerant P T
  whole-chain first second n with second n
  ... | k , use with first k
  ... | j , start = j , λ w p → use w (start w p)

  tolerant-is-exact : {P R : Statement} → Tolerant P R → Exact P R
  tolerant-is-exact step w all n with step n
  ... | k , use = use w (all k)

-- The converse is wrong. One perfect world, and others as close as we like.
data World : Set where
  perfect : World
  near    : Nat → World

Premise Result : Nat → World → Set
Premise n perfect = ⊤
Premise n (near m) = n ≤ m
Result n perfect = ⊤
Result n (near m) = ⊥

right-when-exact : Exact Premise Result
right-when-exact perfect all n = tt
right-when-exact (near m) all n = too-far (all (suc m))

but-not-tolerant : ¬ (Tolerant Premise Result)
but-not-tolerant step with step zero
... | k , use = use (near k) ≤-refl

-- a and b are whole numbers, and one step is worth 'unit'. If they
-- agree up to less than one unit, they are equal.
module _ (unit error : Nat) (small : suc error ≤ unit) where

  whole-numbers-stay : ∀ a b
    → a * unit ≤ b * unit + error → b * unit ≤ a * unit + error → a ≡ b
  whole-numbers-stay zero zero p q = refl
  whole-numbers-stay zero (suc b) p q =
    impossible (too-far (≤-trans small (≤-trans (≤-more unit (b * unit)) q)))
  whole-numbers-stay (suc a) zero p q =
    impossible (too-far (≤-trans small (≤-trans (≤-more unit (a * unit)) p)))
  whole-numbers-stay (suc a) (suc b) p q =
    cong suc (whole-numbers-stay a b
      (cancel unit (along (regroup unit (b * unit) error) p))
      (cancel unit (along (regroup unit (a * unit) error) q)))

-- 'debt' is how far a quantity lies below zero. A boost makes the debt
-- 'factor' times as large, and no boost may push it below the floor.
no-debt : ∀ floor factor debt
  → suc floor ≤ factor → factor * debt ≤ floor → debt ≡ zero
no-debt floor factor zero big p = refl
no-debt floor factor (suc debt) big p =
  impossible (too-far (≤-trans big (≤-trans (grows factor) p)))
  where
    grows : ∀ m → m ≤ m * suc debt
    grows zero = z≤n
    grows (suc m) = s≤s (≤-trans (grows m) (raise debt (m * suc debt)))
      where
        raise : ∀ d n → n ≤ d + n
        raise zero n = ≤-refl
        raise (suc d) n = ≤-trans (raise d n) (up (d + n))
          where
            up : ∀ n → n ≤ suc n
            up zero = z≤n
            up (suc n) = s≤s (up n)
