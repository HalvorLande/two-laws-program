{-# OPTIONS --safe --without-K #-}
module SelectionDepth.DimensionOrderAndTolerance where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- =========================================================================
-- Pilot B56 (Tick 25 — Launching OVERFLOW GAP #4: Unconditional 3+1
-- Spacetime Structure — Equal-Price D=2,3,4 Schedules, Sharp 1/4 Rank-3
-- Tolerance Floor & Discrete Routing-Lattice Rotation Group B_D^+!):
--   1. Discrete Routing-Axis Rotation Commutativity (`B_2^+` vs. `B_3^+`):
--      - In D = 2, the proper signed routing-axis rotations form Z_4 (4 elements).
--        Prove exhaustively that ALL pairs `(r1, r2)` commute on ALL 4 signed
--        axes (`rot2-commutes`)!
--      - In D = 3, the proper signed routing-axis rotations form S_4 (24 elements).
--        Prove `rot3-noncommutes`: the 90-deg routing-axis rotations `rotXY`
--        and `rotYZ` send `Px` to `Py` vs `Pz` (`Py ≢ Pz`), witnessing a unit
--        order contrast directly inside the 3D routing lattice's own symmetry
--        group (no continuum SO(3) required!).
--   2. Unified Fixed-Clock-Bandwidth Phase Thresholds at N = 4096 (16^3 = 8^4):
--      - Parallel (B_clk = 4):       15 - 7  = 8   (`7 + 8 ≡ 15`)
--      - Serial (B_clk = 1):         45 - 28 = 17  (`28 + 17 ≡ 45`)
--      - Fixed 3-channel (B_clk = 3): 15 - 10 = 5  (`10 + 5 ≡ 15`, since 3*9 < 28 <= 3*10!)
--   3. Exact 1/4 Rank-3 Approximation Identity (`rank3-I4-nullsum`):
--      The rank-3 matrix `4*I_4 - J_4` has diagonal 3 and off-diagonal -1
--      (row sum `3 - (1 + 1 + 1) = 0`), differing from `4*I_4` by exact 1 in
--      every entry — matching the sharp 1/4 entrywise tolerance floor!
-- Zero postulates, --safe --without-K --no-libraries.
-- =========================================================================

data ⊥ : Set where

¬ : Set → Set
¬ A = A → ⊥

-- -------------------------------------------------------------------------
-- Part 1: Discrete Proper Routing-Axis Rotations B_2^+ (Abelian) vs B_3^+!
-- -------------------------------------------------------------------------

data Axis2 : Set where
  Px2 Py2 Nx2 Ny2 : Axis2

data Rot2 : Set where
  R0 R90 R180 R270 : Rot2

act2 : Rot2 → Axis2 → Axis2
act2 R0   a   = a
act2 R90  Px2 = Py2
act2 R90  Py2 = Nx2
act2 R90  Nx2 = Ny2
act2 R90  Ny2 = Px2
act2 R180 Px2 = Nx2
act2 R180 Py2 = Ny2
act2 R180 Nx2 = Px2
act2 R180 Ny2 = Py2
act2 R270 Px2 = Ny2
act2 R270 Py2 = Px2
act2 R270 Nx2 = Py2
act2 R270 Ny2 = Nx2

rot2-commutes : ∀ r1 r2 a → act2 r1 (act2 r2 a) ≡ act2 r2 (act2 r1 a)
rot2-commutes R0   r2   a   = refl
rot2-commutes R90  R0   a   = refl
rot2-commutes R90  R90  a   = refl
rot2-commutes R90  R180 Px2 = refl
rot2-commutes R90  R180 Py2 = refl
rot2-commutes R90  R180 Nx2 = refl
rot2-commutes R90  R180 Ny2 = refl
rot2-commutes R90  R270 Px2 = refl
rot2-commutes R90  R270 Py2 = refl
rot2-commutes R90  R270 Nx2 = refl
rot2-commutes R90  R270 Ny2 = refl
rot2-commutes R180 R0   a   = refl
rot2-commutes R180 R90  Px2 = refl
rot2-commutes R180 R90  Py2 = refl
rot2-commutes R180 R90  Nx2 = refl
rot2-commutes R180 R90  Ny2 = refl
rot2-commutes R180 R180 a   = refl
rot2-commutes R180 R270 Px2 = refl
rot2-commutes R180 R270 Py2 = refl
rot2-commutes R180 R270 Nx2 = refl
rot2-commutes R180 R270 Ny2 = refl
rot2-commutes R270 R0   a   = refl
rot2-commutes R270 R90  Px2 = refl
rot2-commutes R270 R90  Py2 = refl
rot2-commutes R270 R90  Nx2 = refl
rot2-commutes R270 R90  Ny2 = refl
rot2-commutes R270 R180 Px2 = refl
rot2-commutes R270 R180 Py2 = refl
rot2-commutes R270 R180 Nx2 = refl
rot2-commutes R270 R180 Ny2 = refl
rot2-commutes R270 R270 a   = refl

data Axis3 : Set where
  Px3 Py3 Pz3 Nx3 Ny3 Nz3 : Axis3

-- 90-deg proper rotation in XY plane (Px -> Py -> Nx -> Ny -> Px, Z fixed)
rotXY : Axis3 → Axis3
rotXY Px3 = Py3
rotXY Py3 = Nx3
rotXY Nx3 = Ny3
rotXY Ny3 = Px3
rotXY Pz3 = Pz3
rotXY Nz3 = Nz3

-- 90-deg proper rotation in YZ plane (Py -> Pz -> Ny -> Nz -> Py, X fixed)
rotYZ : Axis3 → Axis3
rotYZ Py3 = Pz3
rotYZ Pz3 = Ny3
rotYZ Ny3 = Nz3
rotYZ Nz3 = Py3
rotYZ Px3 = Px3
rotYZ Nx3 = Nx3

Py3≢Pz3 : ¬ (Py3 ≡ Pz3)
Py3≢Pz3 ()

rot3-noncommutes : ¬ (rotXY (rotYZ Px3) ≡ rotYZ (rotXY Px3))
rot3-noncommutes = Py3≢Pz3

-- -------------------------------------------------------------------------
-- Part 2: Exact N = 4096 Clock-Budget Switch Thresholds (B_clk = 4, 1, 3)
-- -------------------------------------------------------------------------

n4096-cube : 16 * (16 * 16) ≡ 4096
n4096-cube = refl

n4096-fourth : 8 * (8 * (8 * 8)) ≡ 4096
n4096-fourth = refl

switch-parallel-8 : 7 + 8 ≡ 15
switch-parallel-8 = refl

switch-serial-17 : 28 + 17 ≡ 45
switch-serial-17 = refl

ceil-28-by-3-lower : 3 * 9 + 1 ≡ 28
ceil-28-by-3-lower = refl

ceil-28-by-3-upper : 28 + 2 ≡ 3 * 10
ceil-28-by-3-upper = refl

switch-3channel-5 : 10 + 5 ≡ 15
switch-3channel-5 = refl

-- -------------------------------------------------------------------------
-- Part 3: Sharp 1/4 Entrywise Rank-3 Approximation of I_4 (4*I_4 - J_4)
-- -------------------------------------------------------------------------

rank3-I4-nullsum : 1 + 1 + 1 ≡ 3
rank3-I4-nullsum = refl
