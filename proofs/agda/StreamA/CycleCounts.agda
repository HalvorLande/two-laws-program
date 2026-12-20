{-# OPTIONS --safe --without-K #-}
module StreamA.CycleCounts where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import StreamA.ThreePorts using (sym; trans; cong; module Grid)

data _≤_ : Nat → Nat → Set where
  base : ∀ {n} → zero ≤ n
  lift : ∀ {a b} → a ≤ b → suc a ≤ suc b

chain : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
chain base _ = base
chain (lift p) (lift q) = lift (chain p q)

-- Every transition here leaves the SAME comparison unresolved.
-- A rank is an extra certificate on enabled transitions.
module Pending {S : Set} (step : S → S → Set)
               (rank : S → Nat) (drops : ∀ x y → step x y → suc (rank y) ≤ rank x) where
  data Wait (x : S) : Nat → Set where
    stop : Wait x zero
    more : ∀ {n y} → step x y → Wait y n → Wait x (suc n)

  deadline : ∀ {n x} → Wait x n → n ≤ rank x
  deadline stop = base
  deadline {x = x} (more {y = y} e w) = chain (lift (deadline w)) (drops x y e)

cancel : ∀ a b c → a + b ≡ a + c → b ≡ c
cancel zero b c p = p
cancel (suc a) b c p = cancel a b c (inject _ _ p)
  where
  inject : ∀ i j → suc i ≡ suc j → i ≡ j
  inject i .i refl = refl

-- A closed run of length L. Counts for the same port level agree
-- across the calibration panel. One click per triple and a dark
-- empty port. No probability distribution or limit in this lemma.
module Cycle (N L : Nat) (w : Nat → Nat) (dark : w 0 ≡ 0)
             (one : ∀ k i j → k + (i + j) ≡ N →
                    w k + (w i + w j) ≡ L) where
  module G = Grid Nat zero L _+_ (λ _ → refl) cancel N w dark one

  products : ∀ i → G.copies i ≡ i * w 1
  products zero = refl
  products (suc i) = cong (λ a → w 1 + a) (products i)

  divides : Σ Nat (λ m → N * m ≡ L)
  divides = w 1 , trans (sym (products N)) G.calibrated

  -- The integer count on every level of the grid.
  counts : ∀ i k → k + i ≡ N → w i ≡ i * w 1
  counts i k h = trans (G.linear i k h) (products i)

-- Stronger sufficient physical condition. Restrict the transition
-- and click to the local register. Remote commands may vary at every
-- time. The starting registers must match, including local memory.
module Local {World Register Command Output : Set}
             (read : World → Register)
             (step : World → Command → World)
             (tick : Register → Register)
             (click : World → Command → Output)
             (sense : Register → Output)
             (closed : ∀ x a → read (step x a) ≡ tick (read x))
             (wired : ∀ x a → click x a ≡ sense (read x)) where
  run : World → (Nat → Command) → Nat → World
  run x a zero = x
  run x a (suc n) = step (run x a n) (a n)

  same : ∀ x y a b → read x ≡ read y → ∀ n → read (run x a n) ≡ read (run y b n)
  same x y a b e zero = e
  same x y a b e (suc n) = trans (closed (run x a n) (a n))
    (trans (cong tick (same x y a b e n)) (sym (closed (run y b n) (b n))))

  isolated : ∀ x y a b → read x ≡ read y → ∀ n →
    click (run x a n) (a n) ≡ click (run y b n) (b n)
  isolated x y a b e n = trans (wired (run x a n) (a n))
    (trans (cong sense (same x y a b e n)) (sym (wired (run y b n) (b n))))
