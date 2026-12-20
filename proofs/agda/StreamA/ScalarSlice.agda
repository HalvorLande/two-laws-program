{-# OPTIONS --safe --without-K #-}
module StreamA.ScalarSlice where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import LawV2.SelfContainmentGenerativity
  using (Fin; fin-inj-le; _≤_; sym; trans; cong; ¬_)

-- Nonnegative samples, alpha = 1/6, a = 1, vacuum, spatially flat.
-- 12 E00 = 36 H^2 + 12 R H^2 + 12 H V - R^2 ; V = normal derivative of R.
constraint : Nat → Nat → Nat → Set
constraint h r v = (36 + 12 * r) * (h * h) + (12 * h) * v ≡ r * r

right-zero : ∀ n → n * 0 ≡ 0
right-zero zero = refl
right-zero (suc n) = right-zero n

flat-forces-zero : ∀ r v → constraint 0 r v → r ≡ 0
flat-forces-zero zero v _ = refl
flat-forces-zero (suc r) v p rewrite right-zero (36 + 12 * suc r) = clash p
  where
  clash : ∀ {k} → 0 ≡ suc k → suc r ≡ 0
  clash ()

free-velocity : ∀ v → constraint 0 0 v
free-velocity v = refl

-- Equal H=1, distinct R and V, satisfying the same nonlinear constraint.
expanding-one : constraint 1 24 21
expanding-one = refl

expanding-two : constraint 1 36 69
expanding-two = refl

-- The analytic FLRW reduction gives R = 6 (a''/a + H^2).
-- At a=1,H=0 its normal derivative is V = 6 a'''.
-- Encode these equations rather than a forward difference recurrence.
record Jet : Set where
  constructor jet
  field
    a h r v acceleration jerk : Nat
    valid : constraint h r v
    unit : a ≡ 1
    rest : h ≡ 0
    second : 6 * acceleration ≡ r
    third : 6 * jerk ≡ v

rest-jet : Nat → Jet
rest-jet i = jet 1 0 0 (6 * i) 0 i (free-velocity (6 * i)) refl refl refl refl

-- This interface even includes the second derivative.
data Slice : Set where
  slice : Nat → Nat → Nat → Slice

forget : Jet → Slice
forget (jet a h r v b j _ _ _ _ _) = slice a h b

common : ∀ i → forget (rest-jet i) ≡ slice 1 0 0
common i = refl

-- For every candidate predictor, the two equal inputs already conflict.
failure : (p : Slice → Nat) → ¬ (∀ i → p (forget (rest-jet i)) ≡ Jet.jerk (rest-jet i))
failure p exact = clash (trans (sym (exact 0)) (exact 1))
  where
  clash : ¬ (0 ≡ 1)
  clash ()

-- Any N distinguishable continuation labels at the same slice require
-- at least N side states. No assumption about an explicit scalar register.
side-bound : ∀ {n m} (code : Fin n → Fin m) (read : Slice → Fin m → Fin n) →
             (∀ i → read (slice 1 0 0) (code i) ≡ i) → n ≤ m
side-bound code read correct = fin-inj-le code λ {i} {j} eq →
  trans (sym (correct i)) (trans (cong (read (slice 1 0 0)) eq) (correct j))

tight : ∀ {n} (i : Fin n) → (λ (_ : Slice) (x : Fin n) → x) (slice 1 0 0) i ≡ i
tight i = refl
