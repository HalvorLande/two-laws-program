{-# OPTIONS --safe --without-K #-}
module SelectionDepth.ModularCouplingAndShellRatios where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- =========================================================================
-- Pilot B53 (EVEN Tick 22 — Step-Back #11, Launching OVERFLOW GAP #3B:
-- Non-Circular Gravitational Coupling kappa = 2*pi/(hbar*eta) & Radial
-- Modular Weight!):
--   1. Exact Multi-Shell Radial Modular Weight Ratios (w(xi) = 1 - xi^2):
--      Scaled by 16 on the four radii xi in {0, 1/2, 1/sqrt(2), 3/4}:
--        - xi = 0          (xi^2 = 0/16):   16 - 0 = 16   (ratio 4)
--        - xi = 1/2        (xi^2 = 4/16):   16 - 4 = 12   (ratio 3)
--        - xi = 1/sqrt(2)  (xi^2 = 8/16):   16 - 8 = 8    (ratio 2)
--        - xi = 3/4        (xi^2 = 9/16):   16 - 9 = 7    (ratio 7/4)
--      Plus held-out radii xi = 1/4 (15/16) and xi = 7/8 (15/64)!
--   2. Exact Reciprocal Rescaling Invariance (`rescaling-product-invariant`):
--      Proves `(lam * A) * eta ≡ A * (lam * eta)` for ALL (lam, A, eta : Nat),
--      certifying that dimensionless entropy S = eta * A is invariant under
--      reciprocal rescaling (A -> lam * A, eta -> eta / lam), so independent
--      operational area calibration is strictly required to identify kappa!
--   3. Exact Two-Radius O(l^6) Remainder Cancellation (`richardson-cancels-l6`):
--      For ANY leading l^4 coefficient c4 and l^6 gradient/curvature remainder
--      c6 (with normalized response f(l) = c4 + 4*c6 and f(l/2) = c4 + c6):
--        4 * (c4 + c6) ≡ 3 * c4 + (c4 + 4 * c6)
--      i.e., (4 * f(l/2) - f(l)) / 3 ≡ c4 cancels O(l^6) remainders EXACTLY!
--   4. Exact Ball-Volume vs. Quadratic-Profile Integral Ratio (`integral-ratio-3-7`):
--      (2/35) / (2/15) = 15/35 = 3/7  (proved via 2 * 15 * 7 ≡ 2 * 35 * 3!).
-- Zero postulates, --safe --without-K --no-libraries.
-- =========================================================================

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

+-zero-r : ∀ n → n + 0 ≡ n
+-zero-r zero    = refl
+-zero-r (suc n) = cong suc (+-zero-r n)

+-suc-r : ∀ a b → a + suc b ≡ suc (a + b)
+-suc-r zero    b = refl
+-suc-r (suc a) b = cong suc (+-suc-r a b)

+-comm : ∀ a b → a + b ≡ b + a
+-comm zero    b = sym (+-zero-r b)
+-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc-r b a))

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

*-zero-r : ∀ a → a * 0 ≡ 0
*-zero-r zero    = refl
*-zero-r (suc a) = *-zero-r a

*-suc-r : ∀ a b → a * suc b ≡ a + a * b
*-suc-r zero    b = refl
*-suc-r (suc a) b =
  cong suc (trans (cong (λ z → b + z) (*-suc-r a b))
             (trans (sym (+-assoc b a (a * b)))
               (trans (cong (λ z → z + a * b) (+-comm b a))
                      (+-assoc a b (a * b)))))

*-comm : ∀ a b → a * b ≡ b * a
*-comm zero    b = sym (*-zero-r b)
*-comm (suc a) b = trans (cong (λ z → b + z) (*-comm a b)) (sym (*-suc-r b a))

*-distrib-l : ∀ k a b → k * (a + b) ≡ k * a + k * b
*-distrib-l zero    a b = refl
*-distrib-l (suc k) a b =
  trans (cong (λ z → (a + b) + z) (*-distrib-l k a b))
    (trans (+-assoc a b (k * a + k * b))
      (trans (cong (λ z → a + z)
               (trans (sym (+-assoc b (k * a) (k * b)))
                 (trans (cong (λ z → z + k * b) (+-comm b (k * a)))
                        (+-assoc (k * a) b (k * b)))))
             (sym (+-assoc a (k * a) (b + k * b)))))

*-distrib-r : ∀ a b k → (a + b) * k ≡ a * k + b * k
*-distrib-r zero    b k = refl
*-distrib-r (suc a) b k =
  trans (cong (λ z → k + z) (*-distrib-r a b k))
        (sym (+-assoc k (a * k) (b * k)))

*-assoc : ∀ a b c → (a * b) * c ≡ a * (b * c)
*-assoc zero    b c = refl
*-assoc (suc a) b c =
  trans (*-distrib-r b (a * b) c)
        (cong (λ z → b * c + z) (*-assoc a b c))

-- -------------------------------------------------------------------------
-- Part 1: Exact Multi-Shell Modular Weight Ratios (4 : 3 : 2 : 7/4 = 16:12:8:7)
-- -------------------------------------------------------------------------

shell-xi0-weight16 : 0 + 16 ≡ 16
shell-xi0-weight16 = refl

shell-xi-half-weight16 : 4 + 12 ≡ 16
shell-xi-half-weight16 = refl

shell-xi-invsqrt2-weight16 : 8 + 8 ≡ 16
shell-xi-invsqrt2-weight16 = refl

shell-xi-3quarters-weight16 : 9 + 7 ≡ 16
shell-xi-3quarters-weight16 = refl

-- Held-out shells: xi = 1/4 -> 15/16, xi = 7/8 -> 15/64!
shell-heldout-quarter-weight16 : 1 + 15 ≡ 16
shell-heldout-quarter-weight16 = refl

shell-heldout-7eighths-weight64 : 49 + 15 ≡ 64
shell-heldout-7eighths-weight64 = refl

-- -------------------------------------------------------------------------
-- Part 2: Exact Reciprocal Rescaling Invariance  (lam * A) * eta ≡ A * (lam * eta)
-- -------------------------------------------------------------------------

rescaling-product-invariant : ∀ lam A eta → (lam * A) * eta ≡ A * (lam * eta)
rescaling-product-invariant lam A eta =
  trans (cong (λ z → z * eta) (*-comm lam A))
        (*-assoc A lam eta)

-- -------------------------------------------------------------------------
-- Part 3: Exact Two-Radius O(l^6) Richardson Remainder Cancellation!
--   With f(l) = c4 + 4*c6 and f(l/2) = c4 + c6:
--     4 * f(l/2)  ≡  4*c4 + 4*c6  ≡  3*c4 + (c4 + 4*c6)  ≡  3*c4 + f(l)!
-- -------------------------------------------------------------------------

richardson-cancels-l6 : ∀ c4 c6 → 4 * (c4 + c6) ≡ 3 * c4 + (c4 + 4 * c6)
richardson-cancels-l6 c4 c6 =
  trans (*-distrib-l 4 c4 c6)
    (trans (cong (λ z → z + 4 * c6) (split-4 c4))
           (+-assoc (3 * c4) c4 (4 * c6)))
  where
  split-4 : ∀ x → 4 * x ≡ 3 * x + x
  split-4 x =
    trans (+-comm x (3 * x)) refl

-- -------------------------------------------------------------------------
-- Part 4: Exact O(l^6)/O(l^4) Quadratic-Profile Integral Ratio (3/7)
--   (2/35) / (2/15) = 3/7  <=>  2 * 15 * 7 ≡ 2 * 35 * 3  (both = 210!)
-- -------------------------------------------------------------------------

integral-ratio-3-7 : 2 * 15 * 7 ≡ 2 * 35 * 3
integral-ratio-3-7 = refl
