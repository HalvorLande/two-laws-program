{-# OPTIONS --safe --without-K #-}
module StreamA.RefinementBridge where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl e = e

-- Any fixed ancillary cell with unequal joint weights already obstructs
-- a transitive price-preserving action after an arbitrary encoding.
module Ancilla {A X G W : Set} (encode : Bool → A → X)
               (joint : Bool → A → W) (price : X → W)
               (transport : ∀ b a → price (encode b a) ≡ joint b a)
               (act : G → X → X)
               (invar : ∀ g x → price (act g x) ≡ price x)
               (bridge : ∀ x y → Σ G (λ g → act g x ≡ y)) where
  same : ∀ x y → price x ≡ price y
  same x y with bridge x y
  ... | g , refl = sym (invar g x)

  cell-lock : ∀ a → joint false a ≡ joint true a
  cell-lock a = trans (sym (transport false a))
                 (trans (same (encode false a) (encode true a)) (transport true a))

-- Integer-scaled certificate for the bounded doubling argument.
infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  ss : ∀ {m n} → m ≤ n → suc m ≤ suc n

refl≤ : ∀ n → n ≤ n
refl≤ zero = z≤n
refl≤ (suc n) = ss (refl≤ n)

chain : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
chain z≤n q = z≤n
chain (ss p) (ss q) = ss (chain p q)

pad : ∀ k {m n} → m ≤ n → k + m ≤ k + n
pad zero p = p
pad (suc k) p = ss (pad k p)

unpad : ∀ k {m n} → k + m ≤ k + n → m ≤ n
unpad zero p = p
unpad (suc k) (ss p) = unpad k p

carry : ∀ a b → a + suc b ≡ suc (a + b)
carry zero b = refl
carry (suc a) b rewrite carry a b = refl

drop : ∀ n → n + 0 ≡ n
drop zero = refl
drop (suc n) rewrite drop n = refl

swap : ∀ a b → a + b ≡ b + a
swap zero b = sym (drop b)
swap (suc a) b rewrite carry b a | swap a b = refl

grow : ∀ d a b → suc d ≤ a → a + a ≤ d + b → suc a ≤ b
grow d a b high step = unpad d move
  where
  move : d + suc a ≤ d + b
  move rewrite carry d a | swap d a | sym (carry a d) = chain (pad a high) step

data Empty : Set where

absurd : ∀ n → suc n ≤ n → Empty
absurd zero ()
absurd (suc n) (ss h) = absurd n h

-- If r(n) is a bounded scaled absolute price discrepancy along an orbit
-- and 2 r(n) ≤ d + r(n+1), even r(0) cannot exceed d.
module Stability (r : Nat → Nat) (d cap : Nat)
                 (bound : ∀ n → r n ≤ cap)
                 (step : ∀ n → r n + r n ≤ d + r (suc n)) where
  impossible : suc d ≤ r 0 → Empty
  impossible high = absurd cap (chain (rise cap) (bound cap))
    where
    above : ∀ n → suc d ≤ r n
    above zero = high
    above (suc n) = chain (ss (chain (weaken d) (above n)))
                          (grow d (r n) (r (suc n)) (above n) (step n))
      where
      weaken : ∀ k → k ≤ suc k
      weaken zero = z≤n
      weaken (suc k) = ss (weaken k)

    rise : ∀ n → suc n ≤ r n
    rise zero = chain (ss z≤n) high
    rise (suc n) = chain (ss (rise n)) (grow d (r n) (r (suc n)) (above n) (step n))
