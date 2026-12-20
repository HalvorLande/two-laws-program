{-# OPTIONS --safe --without-K #-}

module StreamA.SignatureReplay where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using (_≤_; z≤n; s≤s; ≤-refl)

-- The growing mode stores a_j and d_j = a_j - a_(j-1).
-- d_(j+1) = a_j + d_j and a_(j+1) = a_j + d_(j+1).
Pair : Set
Pair = Σ Nat (λ _ → Nat)

advance : Pair → Pair
advance (a , d) = (a + (a + d)) , (a + d)

run : Nat → Pair
run zero = 1 , 0
run (suc j) = advance (run j)

power : Nat → Nat
power zero = 1
power (suc j) = power j + power j

leftBound : ∀ {x y} → x ≤ y → (d : Nat) → x ≤ y + d
leftBound z≤n d = z≤n
leftBound (s≤s p) d = s≤s (leftBound p d)

addBoth : ∀ {x y u v} → x ≤ y → u ≤ v → x + u ≤ y + v
addBoth {y = y} z≤n q = leftPlus y q
  where
    weaken : ∀ {a b} → a ≤ b → a ≤ suc b
    weaken z≤n = z≤n
    weaken (s≤s p) = s≤s (weaken p)
    leftPlus : ∀ k {a b} → a ≤ b → a ≤ k + b
    leftPlus zero p = p
    leftPlus (suc k) p = weaken (leftPlus k p)
addBoth (s≤s p) q = s≤s (addBoth p q)

growth : ∀ j → power j ≤ fst (run j)
growth zero = ≤-refl
growth (suc j) = addBoth (growth j) (leftBound (growth j) (snd (run j)))

-- Stable pair recurrence (x,y) ↦ (y,y−x), from (1,1).
data Value : Set where
  plus nil minus : Value

data Wave : Value → Value → Value → Set where
  w0 : Wave plus plus nil
  w1 : Wave plus nil minus
  w2 : Wave nil minus minus
  w3 : Wave minus minus nil
  w4 : Wave minus nil plus
  w5 : Wave nil plus plus

data Phase : Set where
  p0 p1 p2 p3 p4 p5 : Phase

step : Phase → Phase
step p0 = p1
step p1 = p2
step p2 = p3
step p3 = p4
step p4 = p5
step p5 = p0

value : Phase → Value
value p0 = plus
value p1 = plus
value p2 = nil
value p3 = minus
value p4 = minus
value p5 = nil

stable : ∀ p → Wave (value p) (value (step p)) (value (step (step p)))
stable p0 = w0
stable p1 = w1
stable p2 = w2
stable p3 = w3
stable p4 = w4
stable p5 = w5

period : ∀ p → step (step (step (step (step (step p))))) ≡ p
period p0 = refl
period p1 = refl
period p2 = refl
period p3 = refl
period p4 = refl
period p5 = refl
