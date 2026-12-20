{-# OPTIONS --safe --without-K #-}
module StreamA.DelayBudget where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import LawV2.SelfContainmentGenerativity
  using (Fin; fin-inj-le; _≤_; _<_; ≤-trans; sym; z≤n; s≤s; ¬_)

-- Distances in common integer units. The observation includes the current
-- metric data. Noise may make multiple observations possible at one state.
mono : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
mono {b = zero} z≤n q = q
mono {b = suc b} z≤n q = lift (mono {b = b} z≤n q)
  where
  lift : ∀ {m n} → m ≤ n → m ≤ suc n
  lift z≤n = z≤n
  lift (s≤s p) = s≤s (lift p)
mono (s≤s p) q = s≤s (mono p q)

absurd : ∀ {n} → ¬ (suc n ≤ n)
absurd {zero} ()
absurd {suc n} (s≤s p) = absurd p

module Noisy {State Obs : Set} (possible : State → Obs → Set)
  (dist : State → State → Nat)
  (via : ∀ x y z → dist x y ≤ dist x z + dist y z)
  (eps : Nat) (decode : Obs → State)
  (accurate : ∀ x o → possible x o → dist x (decode o) ≤ eps) where

  diameter : ∀ x y o → possible x o → possible y o → dist x y ≤ eps + eps
  diameter x y o p q =
    ≤-trans (via x y (decode o)) (mono (accurate x o p) (accurate y o q))

  obstruction : ∀ x y o → possible x o → possible y o →
                ¬ ((eps + eps) < dist x y)
  obstruction x y o p q bad = absurd (≤-trans bad (diameter x y o p q))

  -- Any selected readings of a separated packing must be different.
  capacity : ∀ {m n} (states : Fin m → State) (read : Fin m → Fin n)
    (value : Fin n → Obs)
    (realized : ∀ i → possible (states i) (value (read i)))
    (separate : ∀ i j → dist (states i) (states j) ≤ eps + eps → i ≡ j)
    → m ≤ n
  capacity {m} states read value realized separate = fin-inj-le read inj
    where
    inj : ∀ {i j : Fin m} → read i ≡ read j → i ≡ j
    inj {i} {j} eq = separate i j
      (diameter (states i) (states j) (value (read j)) first (realized j))
      where
      first : possible (states i) (value (read j))
      first rewrite sym eq = realized i

-- Fixed-point format of A50, with eps=2^-p, tau=2^-k.
aBits hBits residualBits : Nat → Nat → Nat
aBits p k = 8 + p + k + k + k
hBits p k = 8 + p + k + k
residualBits p k = 6 + p + k

separate-fields : aBits 16 10 + hBits 16 10 ≡ 98
separate-fields = refl

common-step : aBits 16 10 + suc (aBits 16 10) ≡ 109
common-step = refl

residual-fields : residualBits 16 10 + residualBits 16 10 ≡ 64
residual-fields = refl
