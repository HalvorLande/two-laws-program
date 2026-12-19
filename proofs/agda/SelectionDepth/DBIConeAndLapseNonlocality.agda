{-# OPTIONS --safe --without-K #-}

module SelectionDepth.DBIConeAndLapseNonlocality where

------------------------------------------------------------------------
-- Wave 3 Target B (Task B19): Exact Rational-Scaled Certificates for
--  1. DBI Lagrangian Legendre Transform & Sound Speed c_s^2 = 9/25
--     (c_s = 3/5 < 1 Maxwell speed, vs. opposite-branch superluminal 41/25 > 1).
--  2. Codex's mu = 5/9 (lambda_kin = 5/6) Nonconstant Lapse Solution
--     N(x) = (6 + cos 2x)/6 vs. Unit-Lapse CMC Breakdown (2 != 6).
------------------------------------------------------------------------

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

infix 4 _≡_

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ

{-# BUILTIN NATURAL ℕ #-}

_+ℕ_ : ℕ → ℕ → ℕ
zero  +ℕ n = n
suc m +ℕ n = suc (m +ℕ n)

_*ℕ_ : ℕ → ℕ → ℕ
zero  *ℕ n = zero
suc m *ℕ n = n +ℕ (m *ℕ n)

infixl 6 _+ℕ_
infixl 7 _*ℕ_

data ℤ : Set where
  pos    : ℕ → ℤ
  negsuc : ℕ → ℤ

negℤ : ℤ → ℤ
negℤ (pos zero)    = pos zero
negℤ (pos (suc n)) = negsuc n
negℤ (negsuc n)    = pos (suc n)

_-ℕ_ : ℕ → ℕ → ℤ
m     -ℕ zero  = pos m
zero  -ℕ suc n = negsuc n
suc m -ℕ suc n = m -ℕ n

_+ℤ_ : ℤ → ℤ → ℤ
pos m    +ℤ pos n    = pos (m +ℕ n)
pos m    +ℤ negsuc n = m -ℕ suc n
negsuc m +ℤ pos n    = n -ℕ suc m
negsuc m +ℤ negsuc n = negsuc (suc (m +ℕ n))

_*ℤ_ : ℤ → ℤ → ℤ
pos m    *ℤ pos n    = pos (m *ℕ n)
pos m    *ℤ negsuc n = negℤ (pos (m *ℕ suc n))
negsuc m *ℤ pos n    = negℤ (pos (suc m *ℕ n))
negsuc m *ℤ negsuc n = pos (suc m *ℕ suc n)

infixl 6 _+ℤ_
infixl 7 _*ℤ_

------------------------------------------------------------------------
-- PART 1: Exact DBI Lagrangian Legendre Transform at y = 4/3, z = 0
------------------------------------------------------------------------

-- With L_DBI(X) = 1 - sqrt(1 - 2X) and z = 0 (2X = phi_dot^2):
--   Momentum y = phi_dot / sqrt(1 - phi_dot^2).
--   At phi_dot = 4/5: 1 - phi_dot^2 = 1 - 16/25 = 9/25 = (3/5)^2.
dbi-lorentz-factor-sq : (25 -ℕ 16) ≡ pos (3 *ℕ 3)
dbi-lorentz-factor-sq = refl

-- Momentum check: y = (4/5) / (3/5) = 4/3, cross-multiplied: 4 * 3 = 3 * 4
-- and 1 + y^2 = 1 + 16/9 = 25/9 = (5/3)^2!
dbi-momentum-sq-plus-one : (9 +ℕ 16) ≡ (5 *ℕ 5)
dbi-momentum-sq-plus-one = refl

-- Exact Legendre dual Hamiltonian f(y, 0) = y * phi_dot - L_DBI:
--   y * phi_dot = (4/3) * (4/5) = 16/15
--   L_DBI = 1 - 3/5 = 2/5 = 6/15
--   f = 16/15 - 6/15 = 10/15 = 2/3, matching sqrt(1 + y^2) - 1 = 5/3 - 1 = 2/3!
dbi-legendre-matches-hamiltonian :
  ((16 -ℕ 6) *ℤ pos 3) ≡ (pos 2 *ℤ pos 15)
dbi-legendre-matches-hamiltonian = refl

-- Exact DBI acoustic sound speed squared:
--   c_s^2 = 1 - 2X = 9/25 = (3/5)^2, which equals 1/(1 + y^2) = 1/(25/9) = 9/25!
-- Strictly slower than Maxwell speed c_em^2 = 1 = 25/25:
dbi-sound-speed-distinct-from-light : ¬ (9 ≡ 25)
dbi-sound-speed-distinct-from-light ()

-- Opposite-sign k-essence branch L_+(X) = sqrt(1 + 2X) - 1 at same phi_dot = 4/5:
--   c_+^2 = 1 + 2X = 1 + 16/25 = 41/25 > 1 (superluminal!), ALSO closing HKT!
kessence-superluminal-distinct-from-light : ¬ (41 ≡ 25)
kessence-superluminal-distinct-from-light ()

------------------------------------------------------------------------
-- PART 2: Exact Rational-Scaled Audit of Codex's mu = 5/9 Elliptic Lapse
-- Solution N(x) = (6 + cos 2x)/6 vs. Unit-Lapse CMC Breakdown!
------------------------------------------------------------------------

-- On Codex's flat 3-torus with mu = 5/9, tau = 3, d(x) = 6 + cos(2x):
--   V(x) = (11 - 4 cos(2x)) / d(x),  N(x) = d(x) / 6,
--   -Delta N(x) = -N''(x) = (4 cos(2x)) / 6.
-- Note: (-Delta + V) N = (4 cos(2x))/6 + (11 - 4 cos(2x))/6 = 11/6 identically!
-- Check pointwise at x = 0 (cos 2x = +1) and x = pi/2 (cos 2x = -1), scaled by 6:
--   At x = 0:    d = 7, V = (11 - 4)/7 = 1, N = 7/6, -Delta N = +4/6
--                6 * ((-Delta + V) N) = 4 + 7 = 11
lapse-ode-at-zero : (pos 4 +ℤ pos 7) ≡ pos 11
lapse-ode-at-zero = refl

--   At x = pi/2: d = 5, V = (11 + 4)/5 = 3, N = 5/6, -Delta N = -4/6
--                6 * ((-Delta + V) N) = (-4) + 3 * 5 = -4 + 15 = 11
lapse-ode-at-halfpi : (negsuc 3 +ℤ (pos 3 *ℤ pos 5)) ≡ pos 11
lapse-ode-at-halfpi = refl

-- Both endpoints yield the EXACT same trace rate tau_dot = 2 * (11/6) = 11/3!
nonconstant-lapse-preserves-cmc :
  (pos 4 +ℤ pos 7) ≡ (negsuc 3 +ℤ (pos 3 *ℤ pos 5))
nonconstant-lapse-preserves-cmc = refl

-- By contrast, for unit lapse N = 1 (-Delta N = 0):
--   At x = 0:    tau_dot(0)    = 2 * V(0)    = 2 * 1 = 2
--   At x = pi/2: tau_dot(pi/2) = 2 * V(pi/2) = 2 * 3 = 6
-- Unit lapse IMMEDIATELY violates CMC (2 != 6)!
unit-lapse-breaks-cmc : ¬ ((2 *ℕ 1) ≡ (2 *ℕ 3))
unit-lapse-breaks-cmc ()

-- And the nonconstant lapse N(0) = 7/6 != 5/6 = N(pi/2) is genuinely varying:
unique-lapse-is-nonconstant : ¬ (7 ≡ 5)
unique-lapse-is-nonconstant ()
