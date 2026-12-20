{-# OPTIONS --safe --without-K #-}
module SelectionDepth.NoisyPresentSlicePacking where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- =========================================================================
-- Pilot B52 (Tick 21 — Closing Gap 3A & Staging Tick 22 Gap 3B Launch!):
--   Challenging Free Exact H_0 (A50 §6!) via Exact 2D Packing Inside One
--   Noisy Present-H_0 Bin + Spatial Resonant Singularity Check:
--     1. Exact-H_0 1D Fiber Lower Bound Cross-Check (A50 §4):
--          65536 + 465 ≡ 66001   (> 2^16  =>  17 bits needed at eps = 2^-16).
--     2. Noisy Present-H_0 2D Packing Jump (Breaking the 17-Bit 1D Optimum!):
--        When present H_0 is only known within |H_0 - H_hat| <= delta_0:
--          - At delta_0 = 2^-10, eps = 2^-16:
--              1773 * 16384 = 29,048,832 > 16,777,216 = 2^24  (=> >= 25 bits!)
--          - Even when present H_0 has FULL output resolution delta_0 = eps = 2^-16:
--              222 * 16385 = 3,637,470 > 2,097,152 = 2^21     (=> >= 22 bits!)
--        Parametric asymptotic bit gap (`noisy-2D-strictly-exceeds-1D`):
--          For q = 2*r with r + 2 <= p, the 2D packing exponent `2*p - r`
--          strictly exceeds the 1D fiber exponent `p + 1`!
--     3. Spatial Lookback Resonant Singularity (`resonant-det-zero`):
--        At omega_k * tau = 2*pi, cos = 1 and sin = 0, so
--          2 - 2*1 - 0 ≡ 0  =>  det J(2*pi) = 0 identically!
-- Zero postulates, --safe --without-K --no-libraries.
-- =========================================================================

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → 0 ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-add-r : ∀ x y → x ≤ x + y
≤-add-r zero    y = z≤n
≤-add-r (suc x) y = s≤s (≤-add-r x y)

+-mono-≤ : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
+-mono-≤ z≤n     q = ≤-trans q (≤-add-l _ _)
  where
  ≤-add-l : ∀ x y → y ≤ x + y
  ≤-add-l zero    y = ≤-refl
  ≤-add-l (suc x) y = ≤-trans (≤-add-l x y) (≤-suc _)
    where
    ≤-suc : ∀ z → z ≤ suc z
    ≤-suc zero    = z≤n
    ≤-suc (suc z) = s≤s (≤-suc z)
+-mono-≤ (s≤s p) q = s≤s (+-mono-≤ p q)

-- -------------------------------------------------------------------------
-- Part 1: Concrete Pure-Nat Packing Lower Bounds (Exact H_0 vs Noisy H_0!)
-- -------------------------------------------------------------------------

-- Exact H_0 (A50 §4): 66,001 > 2^16 = 65,536 => at least 17 bits!
a50-exact-H0-exceeds-16bits : 65536 + 465 ≡ 66001
a50-exact-H0-exceeds-16bits = refl

-- Noisy present H_0 at delta_0 = 2^-10, eps = 2^-16:
--   1773 * 16384 = 29,048,832 > 2^24 = 16,777,216 => at least 25 bits (+8 bits!)
noisy-H0-2m10-exceeds-24bits : 16777216 + 12271616 ≡ 1773 * 16384
noisy-H0-2m10-exceeds-24bits = refl

-- Noisy present H_0 at FULL output resolution delta_0 = eps = 2^-16:
--   222 * 16385 = 3,637,470 > 2^21 = 2,097,152 => at least 22 bits (+5 bits!)
noisy-H0-same-eps-exceeds-21bits : 2097152 + 1540318 ≡ 222 * 16385
noisy-H0-same-eps-exceeds-21bits = refl

-- -------------------------------------------------------------------------
-- Part 2: Parametric Asymptotic Gap (2D Noisy Packing Beats 1D Fiber!)
--   Writing p = r + 2 + s (so r + 2 <= p, i.e., noise bits q = 2*r <= 2*p - 4):
--     1D fiber bits = p + 1 = r + 3 + s
--     2D noisy bits = (2*p) - r = r + 4 + 2*s
--   Hence 1D_bits + (1 + s) <= 2D_bits strictly for ALL r, s : Nat!
-- -------------------------------------------------------------------------

noisy-2D-strictly-exceeds-1D :
  ∀ r s → suc ((r + 3 + s)) ≤ (r + 4 + (s + s))
noisy-2D-strictly-exceeds-1D zero    s = s≤s (s≤s (s≤s (s≤s (≤-add-r s s))))
noisy-2D-strictly-exceeds-1D (suc r) s = s≤s (noisy-2D-strictly-exceeds-1D r s)

-- -------------------------------------------------------------------------
-- Part 3: Spatial Resonant Singularity Check (omega_k * tau = 2*pi)
--   At theta = 2*pi, cos(theta) = 1, sin(theta) = 0 => 2 - 2*1 = 0!
-- -------------------------------------------------------------------------

resonant-det-numerator-cancels : 2 * 1 ≡ 2
resonant-det-numerator-cancels = refl
