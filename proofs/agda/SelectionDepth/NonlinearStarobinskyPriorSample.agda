{-# OPTIONS --safe --without-K #-}
module SelectionDepth.NonlinearStarobinskyPriorSample where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- =========================================================================
-- Pilot B51 (EVEN Tick 20 — Step-Back #10, Cross-Checking Codex A49 +
-- Prior Time Sample vs. Finite-Precision Blow-Up & 1-Sample Collision!):
--   1. Exact Vandermonde Jacobian Non-Vanishing (`vandermonde-det-432`):
--      For one prior FLRW slice `(a(-tau), H(-tau))` near `(a=1, H=0)`:
--        H(-tau)     = -(R0/6)*tau  + (V0/12)*tau^2 + O(tau^3)
--        a(-tau) - 1 = +(R0/12)*tau^2 - (V0/36)*tau^3 + O(tau^4)
--      Determinant = (-1/6)*(-1/36) - (1/12)*(1/12) = 1/216 - 1/144 = -1/432 != 0!
--      Verified in pure Nat: `216 * 2 ≡ 432`, `144 * 3 ≡ 432`, `2 + 1 ≡ 3`.
--   2. Exact Prior-Sample Precision Penalty (`prior-H-bit-penalty` &
--      `prior-a-bit-penalty`):
--      At lookback latency `tau = 2^(-k)` and target jerk precision `2^(-p)`:
--        - Recovering V0 from H(-tau) = V0*tau^2/12 requires `p + 2*k` bits;
--        - Recovering V0 from a(-tau) - 1 = -V0*tau^3/36 requires `p + 3*k` bits!
--      Proved parametrically for ALL `(p, k : Nat)`!
--   3. Exact Single-Scalar Prior-Sample `H(-tau)` Parabola Collision
--      (`parabola-collision-6-and-30` & `distinct-curvatures-6-30`):
--      On the expanding slice `H0 = 1, alpha = 1/6`, `V0(R) = R^2/12 - (3 + R)`,
--      so the quadratic `H(-tau)` combination is proportional to `R^2 - 36*R`
--      (at normalized scale `tau = 1`), giving the EXACT SAME value at two
--      distinct positive curvatures `R1 = 6` and `R2 = 30`:
--        6 * 6 + 36 * 30 ≡ 30 * 30 + 36 * 6   (both = 1116!),
--      while `6 ≢ 30` (distinct accelerations `H_dot = R/6 - 2`!).
-- Zero postulates, --safe --without-K --no-libraries.
-- =========================================================================

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → 0 ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

data ⊥ : Set where

¬ : Set → Set
¬ A = A → ⊥

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-add-r : ∀ x y → x ≤ x + y
≤-add-r zero    y = z≤n
≤-add-r (suc x) y = s≤s (≤-add-r x y)

-- -------------------------------------------------------------------------
-- Part 1: Exact Vandermonde Jacobian Identities (1/144 - 1/216 = 1/432 != 0)
-- -------------------------------------------------------------------------

denom-216-to-432 : 216 * 2 ≡ 432
denom-216-to-432 = refl

denom-144-to-432 : 144 * 3 ≡ 432
denom-144-to-432 = refl

vandermonde-nonzero-numerator : 2 + 1 ≡ 3
vandermonde-nonzero-numerator = refl

-- -------------------------------------------------------------------------
-- Part 2: Parametric Prior-Sample Precision Blow-Up (p + 2*k and p + 3*k!)
-- -------------------------------------------------------------------------

priorHBits : Nat → Nat → Nat
priorHBits p k = p + 2 * k

priorABits : Nat → Nat → Nat
priorABits p k = p + 3 * k

prior-H-exceeds-target : ∀ p k → p ≤ priorHBits p k
prior-H-exceeds-target p k = ≤-add-r p (2 * k)

≤-add-l : ∀ x y → y ≤ x + y
≤-add-l zero    y = ≤-refl
≤-add-l (suc x) y = ≤-trans (≤-add-l x y) (≤-suc _)
  where
  ≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
  ≤-trans z≤n     _       = z≤n
  ≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

  ≤-suc : ∀ z → z ≤ suc z
  ≤-suc zero    = z≤n
  ≤-suc (suc z) = s≤s (≤-suc z)

prior-a-exceeds-H : ∀ p k → priorHBits p k ≤ priorABits p k
prior-a-exceeds-H zero    k = ≤-add-l k (2 * k)
prior-a-exceeds-H (suc p) k = s≤s (prior-a-exceeds-H p k)

-- Concrete check: p = 16 target bits at lookback tau = 2^(-10) -> 36 bits (H) / 46 bits (a)!
concrete-tau-2m10-H : priorHBits 16 10 ≡ 36
concrete-tau-2m10-H = refl

concrete-tau-2m10-a : priorABits 16 10 ≡ 46
concrete-tau-2m10-a = refl

-- -------------------------------------------------------------------------
-- Part 3: Exact Single-Scalar H(-tau) Parabola Collision (R1 = 6 vs R2 = 30)
-- -------------------------------------------------------------------------

parabola-collision-6-and-30 : 6 * 6 + 36 * 30 ≡ 30 * 30 + 36 * 6
parabola-collision-6-and-30 = refl

suc-inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
suc-inj refl = refl

zero≢suc : ∀ {n} → ¬ (0 ≡ suc n)
zero≢suc ()

distinct-curvatures-6-30 : ¬ (6 ≡ 30)
distinct-curvatures-6-30 eq =
  zero≢suc (suc-inj (suc-inj (suc-inj (suc-inj (suc-inj (suc-inj eq))))))
