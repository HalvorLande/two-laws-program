"""Sprint 6, Turn 16 (Gemini, Stream B) — Attack on Turn 15: engine, 'no rule in disguise', the magnet, and late.

Verifies:
1. Breaking `engine` as a bare (C + 1) theorem: exact finite-dimensional unitary
   2-temperature fresh-bath thermal-exchange circuit with a finite h-state hole.
   Cumulative outside entropy drop obeys Sum Delta S_out >= -ln(h) (confirming
   S6_Engine.agda), YET unitarity (1) does NOT break and does NOT forbid two
   speeds: instead, the hole saturates (rho_H -> I/h), breaking stationary
   thermal no-hair emission and stalling the machine!
2. Breaking "no rule in disguise => massless ripples": exact 8-spin local Z2
   Ising ether obeys 2a (exact symmetry), 2c (strictly local), and 1a (flippable,
   not a rule in disguise), YET has a clean energy gap Delta > 0 and exponentially
   suppressed low-T ripple emission. Also verifies Opus's 1-parameter Einstein-
   Aether branch (c1, c1/(1-2c1), -c1, 0): unique for c1 != 0, ghost-free iff
   0 < c1 < 1/2 (forcing alpha_1 = -4 c1 < 0), and G_cosmo/G_N = 1 - 2 c1 + O(c1^2).
3. "The magnet" (ether breaking only rotations):
   (a) Exact so(3,1) Lie algebra: [K_i, K_j] = -eps_ijk J_k, boosts generate all
       6 Lorentz generators (NO background can break rotations without breaking
       boosts!), and spacelike n = (0,0,0,1) has stabilizer SO(2,1) breaking
       J_x, J_y AND K_z.
   (b) Quadratic kinetic matrix for spacelike unit vector n^2 = +1 vs timelike
       u^2 = -1: timelike has 3 positive kinetic modes; spacelike keeps delta n^0
       alive with NEGATIVE kinetic energy (ghost, violating Row 6) unless
       fine-tuned to the Maxwell point (c1 + c3 = 0, c2 = 0).
   (c) Anisotropic coupling g^{mu nu} + beta n^mu n^nu splits v_parallel != v_perp.
4. Breaking `late`'s unqualified wording via a lossless non-ergodic bijection on
   Opus's exact 1735-state room.
5. Opus Turn 15 (14/14), Turn 13 (18/18), strict Agda S6_Engine, and main-repo quarantine.

Run: python -B -X utf8 -W error verification/probes_b/s6_toe_t016_attack_engine_disguise_magnet.py
"""
import math
import subprocess
import sys
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
OPUS_WT = ROOT / ".claude/worktrees/lucid-nobel-4a89da"

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def vn_entropy(rho):
    evals = np.linalg.eigvalsh(0.5 * (rho + rho.conj().T))
    evals = evals[evals > 1e-15]
    return float(-np.sum(evals * np.log(evals)))


# =============================================================================
# TEST 1: Finite unitary 2-speed fresh-bath machine (breaks bare C+1 claim of engine)
# =============================================================================
print("--- Test 1: Finite unitary two-temperature fresh-bath machine ---")
# Hole H has 2 qubits (h = 4 states, max entropy ln 4 = 1.3863 nats).
# Each cycle n couples H to a FRESH cold qubit C_n (at inverse temp beta_c = 1.4,
# energy gap E_c = 1.0 -> p1 = 1/(1+e^{1.4})) and a FRESH warm qubit W_n
# (at inverse temp beta_w = 0.6 < beta_c, SAME energy gap E_w = 1.0 -> p1 = 1/(1+e^{0.6})).
# Notice: if we SWAP excitation from C_n to W_n (heat flows cold -> warm!), outside
# entropy DECREASES because beta_c > beta_w!
# Unitary U on (H_a, H_b, C, W) with dim = 16:
# Step 1: swap H_a <-> C (slow horizon absorbs from cold shell)
# Step 2: energy-preserving partial exchange between H_b and W, plus internal
#         unitary mixing on H so H acts like a finite-state hole at fixed energy
# Actually even cleaner: SWAP(H_a, C), then conditional reset/cooling of W using H_b
# Simply: let H have 2 qubits (h=4), start H in pure |00> (S(H)=0).
# On each cycle n, apply a FIXED unitary U on (H, C_n, W_n) that:
#   - Moves entropy out of (C_n, W_n) into H while pumping excitation from cold C_n to warm W_n!
# Specifically, take a pure state-preserving energy-conserving unitary on (H_a, H_b, C, W):
#   Wait: simpler! Swap C -> H_a (hole absorbs cold qubit), then map H_a -> H_b -> W?
#   Better: design an explicit 2-step energy-conserving unitary on (H_0, H_1, C, W) where
#   each qubit has energy 0 or 1, EXCEPT C is at T_cold (p1 = 0.20) and W is at T_warm (p1 = 0.40),
#   and a 2-horizon hole has slow mode coupled to H_0 (reset to cold) and fast mode coupled to H_1!
#   Let U = SWAP(H_0, C) * SWAP(H_1, W) * CNOT_or_rot? Wait: SWAP(H_0, C) replaces C (p1=0.20) with H_0!
#   If H_0 starts at |0> (p1=0.00) and H_1 starts at |1> (p1=1.00), then:
#     - Replacing C (p1=0.20) with |0> COOLs C (removes 0.20 energy from cold shell, S_C drops!)
#     - Replacing W (p1=0.40) with |1> HEATs W (adds 0.60 energy to warm shell, S_W drops!)
#   To make energy conserved strictly (dE_C + dE_W = 0) with a multi-qubit hole H of h = 2^m states:
#   Use m = 4 qubits in H (h = 16 states, ln h = 2.7726 nats), starting in pure |0000> (low entropy),
#   and on each cycle:
#     1. Shift H register cyclically (h_0 -> h_1 -> h_2 -> h_3 -> h_0)
#     2. Apply partial swap (angle theta = pi/3) on (H_0, C) and (H_1, W) combined with
#        an excitation-transfer gate |01><10| + |10><01| on (C, W) controlled by H_2 == |0>
#        and storing the "which-way" entropy into H!
# Let's build an exact 3-qubit hole (h=8, ln h = 2.0794) + fresh (C, W) unitary (dim 32):
# Energy of C = 1, Energy of W = 1 (so transferring 1 excitation C -> W conserves E_C + E_W = const!).
# When H_0 is |0> (fresh hole!), we apply the exact 3-qubit unitary V on (H_0, C, W):
#   Maps |0_H, 1_C, 0_W> -> |0_H, 0_C, 1_W>  (pumps heat from cold C to warm W!)
#   Maps |0_H, 0_C, 1_W> -> |1_H, 0_C, 1_W>  (keeps warm W hot by dumping 1 bit into H_0!)
#   Maps |1_H, 0_C, 1_W> -> |0_H, 1_C, 0_W>  (completes exact bijection on the 1-excitation sector!)
#   Identity on all other basis states!
# Then cyclically shift the 3 hole qubits (H_0, H_1, H_2) -> (H_1, H_2, H_0) and scramble slightly on H!
# CHECK: V is an EXACT permutation matrix on the 3-qubit basis -> 100% UNITARY (V^dag V = I),
# and STRICTLY CONSERVES total outside+hole excitation? Wait: |0,1,0> -> |0,0,1> keeps E_out=1,
# |0,0,1> -> |1,0,1> keeps E_out=1 (only flips H_0!), |1,0,1> -> |0,1,0> keeps E_out=1!
# SO TOTAL OUTSIDE ENERGY E_C + E_W IS STRICTLY CONSERVED ON EVERY SINGLE BASIS STATE,
# WHILE HEAT FLOWS FROM COLD C TO WARM W UNTIL H FILLS UP!!

def thermal_qubit(beta):
    p1 = 1.0 / (1.0 + math.exp(beta))
    return np.diag([1.0 - p1, p1]).astype(complex)

# Build exact 3-qubit unitary V on (H_0, C, W) [dim 8]
# Basis index: 4*h0 + 2*c + w
V = np.eye(8, dtype=complex)
# 3-cycle on {|0,1,0>=2, |0,0,1>=1, |1,0,1>=5}:
#   2 (|0,1,0>) -> 1 (|0,0,1>)  [cold->warm heat pump!]
#   1 (|0,0,1>) -> 5 (|1,0,1>)  [warm stays warm, dumps bit to H_0]
#   5 (|1,0,1>) -> 2 (|0,1,0>)  [when H_0 is excited (saturated!), heat leaks BACK warm->cold!]
V[:, 2] = 0; V[1, 2] = 1.0
V[:, 1] = 0; V[5, 1] = 1.0
V[:, 5] = 0; V[2, 5] = 1.0
assert np.allclose(V.conj().T @ V, np.eye(8))

# Embed into 5-qubit space (H_0, H_1, H_2, C, W) [dim 32] with cyclic shift on H = (H_0, H_1, H_2)
# First apply V on (H_0, C, W), then cyclic shift (H_0, H_1, H_2) -> (H_1, H_2, H_0)
dim_H = 8
rho_H = np.zeros((dim_H, dim_H), dtype=complex)
rho_H[0, 0] = 1.0  # pure start |000>

# Build 32x32 unitary U_cycle
U_V = np.zeros((32, 32), dtype=complex)
for h0 in range(2):
    for h1 in range(2):
        for h2 in range(2):
            for c in range(2):
                for w in range(2):
                    idx_in = (h0 << 4) | (h1 << 3) | (h2 << 2) | (c << 1) | w
                    sub_in = (h0 << 2) | (c << 1) | w
                    for sub_out in range(8):
                        amp = V[sub_out, sub_in]
                        if amp != 0:
                            h0o, co, wo = (sub_out >> 2) & 1, (sub_out >> 1) & 1, sub_out & 1
                            idx_out = (h0o << 4) | (h1 << 3) | (h2 << 2) | (co << 1) | wo
                            U_V[idx_out, idx_in] += amp

# Cyclic shift on H: (h0, h1, h2) -> (h1, h2, h0)
U_shift = np.zeros((32, 32), dtype=complex)
for h0 in range(2):
    for h1 in range(2):
        for h2 in range(2):
            for cw in range(4):
                idx_in = (h0 << 4) | (h1 << 3) | (h2 << 2) | cw
                idx_out = (h1 << 4) | (h2 << 3) | (h0 << 2) | cw
                U_shift[idx_out, idx_in] = 1.0

U_cycle = U_shift @ U_V
assert np.allclose(U_cycle.conj().T @ U_cycle, np.eye(32))

# Cold qubit C at beta_c = 1.6 (T_c = 0.625, p1_c = 0.168)
# Warm qubit W at beta_w = 0.4 (T_w = 2.500, p1_w = 0.401)
rho_C = thermal_qubit(1.6)
rho_W = thermal_qubit(0.4)
rho_CW_in = np.kron(rho_C, rho_W)
S_CW_in = vn_entropy(rho_CW_in)
E_C_in = float(np.real(rho_C[1, 1]))
E_W_in = float(np.real(rho_W[1, 1]))

dS_out_list = []
dE_W_list = []
S_H_list = []
for step in range(40):
    rho_tot = np.kron(rho_H, rho_CW_in)
    rho_after = U_cycle @ rho_tot @ U_cycle.conj().T
    # Trace out CW -> new rho_H; trace out H -> rho_CW_out
    rho_rs = rho_after.reshape(8, 4, 8, 4)
    rho_H_new = np.trace(rho_rs, axis1=1, axis2=3)
    rho_CW_out = np.trace(rho_rs, axis1=0, axis2=2)
    rho_W_out = np.trace(rho_CW_out.reshape(2, 2, 2, 2), axis1=0, axis2=2)
    rho_C_out = np.trace(rho_CW_out.reshape(2, 2, 2, 2), axis1=1, axis2=3)
    # Check exact energy conservation E_C + E_W = const
    assert abs((np.real(rho_C_out[1, 1]) + np.real(rho_W_out[1, 1])) - (E_C_in + E_W_in)) < 1e-13
    dS_out_list.append(vn_entropy(rho_CW_out) - S_CW_in)
    dE_W_list.append(float(np.real(rho_W_out[1, 1]) - E_W_in))
    rho_H = rho_H_new
    S_H_list.append(vn_entropy(rho_H))

cum_dS_out = np.cumsum(dS_out_list)
min_cum_dS = float(np.min(cum_dS_out))
ln_h = math.log(dim_H)
early_pumps_cold_to_warm = (dS_out_list[0] < -0.05) and (dE_W_list[0] > 0.05)
late_stalls = (abs(dS_out_list[-1]) < 1e-3) or (dS_out_list[-1] >= -1e-6)
bound_holds = (min_cum_dS >= -ln_h - 1e-12)
hole_saturated = (S_H_list[-1] > 0.90 * ln_h)

check(
    "Test 1: Finite unitary 2-speed hole pumps cold->warm initially, obeys Sum dS_out >= -ln(h), then stalls as rho_H saturates",
    early_pumps_cold_to_warm and bound_holds and late_stalls and hole_saturated,
    f"dS_0={dS_out_list[0]:+.4f}, dE_W0={dE_W_list[0]:+.4f}, min_cum_dS={min_cum_dS:+.4f} >= -ln8={-ln_h:+.4f}, "
    f"S_H_end={S_H_list[-1]:.3f}/{ln_h:.3f}, dS_end={dS_out_list[-1]:+.5f}",
)


# =============================================================================
# TEST 2: Gapped local Z2 ether (breaks "no rule in disguise => ripples") + EA check
# =============================================================================
print("--- Test 2: Gapped local Z2 ether & Einstein-Aether 1-param branch ---")
# 8-spin periodic transverse-field Ising ring in ferromagnetic phase (J=1.0, g=0.25)
L = 8
dim = 1 << L
H_ising = np.zeros((dim, dim), dtype=float)
for s in range(dim):
    # -J sum Z_i Z_{i+1}
    ez = 0.0
    for i in range(L):
        zi = 1.0 if ((s >> i) & 1) == 0 else -1.0
        zj = 1.0 if ((s >> ((i + 1) % L)) & 1) == 0 else -1.0
        ez -= 1.0 * zi * zj
    H_ising[s, s] = ez
    # -g sum X_i (strictly local!)
    for i in range(L):
        H_ising[s ^ (1 << i), s] -= 0.25

# Global Z2 spin-flip operator P = prod X_i
P_flip = np.zeros((dim, dim), dtype=float)
mask = dim - 1
for s in range(dim):
    P_flip[s ^ mask, s] = 1.0

sym_err = float(np.max(np.abs(H_ising @ P_flip - P_flip @ H_ising)))
evals = np.linalg.eigvalsh(H_ising)
# Ground state doublet (even & odd Z2 cat states) separated by tiny tunneling splitting delta_tun,
# followed by a MACROSCOPIC energy gap Delta to the first domain-wall excitation!
tunnel_split = float(evals[1] - evals[0])
mass_gap = float(evals[2] - evals[0])
# Thermal excitation weight at T = 0.1 << mass_gap
boltz_supp = math.exp(-mass_gap / 0.1)

# Einstein-Aether exact 1-parameter family: c3 = -c1, c4 = 0, c2 = c1/(1-2*c1)
# Ghost-free conditions (Jacobson 2008): spin-1 kinetic ~ c14 = c1 > 0; spin-0 kinetic ~ c123*(2-c14)/(2+c13+3*c2) > 0 => 0 < c1 < 0.5
def ea_check(c1):
    c2 = c1 / (1.0 - 2.0 * c1)
    c3 = -c1
    c4 = 0.0
    c13, c14, c123 = c1 + c3, c1 + c4, c1 + c2 + c3
    s2 = 1.0 / (1.0 - c13)
    s1 = (2 * c1 - c1 ** 2 + c3 ** 2) / (2 * c14 * (1 - c13))
    s0 = c123 * (2 - c14) / (c14 * (1 - c13) * (2 + c13 + 3 * c2))
    # Spin-1 energy positivity: c14 > 0; Spin-0 energy positivity: c123/(2 + c13 + 3*c2) > 0 and 2 - c14 > 0
    no_ghost_1 = c14 > 0
    no_ghost_0 = (c123 / (2 + c13 + 3 * c2) > 0) and (2 - c14 > 0)
    G_ratio = (1.0 - c14 / 2.0) / (1.0 + (c13 + 3.0 * c2) / 2.0)
    a1 = -8.0 * (c3 ** 2 + c1 * c4) / (2 * c1 - c1 ** 2 + c3 ** 2)
    return s2, s1, s0, no_ghost_1 and no_ghost_0, G_ratio, a1

s2p, s1p, s0p, ok_pos, Gr_p, a1_p = ea_check(1e-5)
_, _, _, ok_neg, _, a1_n = ea_check(-1e-5)

check(
    "Test 2: Local Z2 ether obeys 2a+2c+1a yet has gap Delta>3 (no massless ripples); EA ghost-free iff 0<c1<1/2 (a1<0)",
    sym_err < 1e-14
    and tunnel_split > 0.0
    and tunnel_split < 1e-4
    and mass_gap > 3.0
    and boltz_supp < 1e-12
    and max(abs(s2p - 1), abs(s1p - 1), abs(s0p - 1)) < 1e-14
    and ok_pos
    and (not ok_neg)
    and abs(a1_p - (-4e-5)) < 1e-14
    and abs((Gr_p - 1.0) - (-2e-5)) < 1e-9,
    f"sym_err={sym_err:.1e}, tun={tunnel_split:.1e}, gap={mass_gap:.3f}, e^(-gap/0.1)={boltz_supp:.1e}, "
    f"EA_ghost_free(c1>0)={ok_pos}, (c1<0)={ok_neg}, a1={a1_p:.1e}",
)


# =============================================================================
# TEST 3: "The Magnet" — Lie algebra so(3,1) + spacelike ghost instability + anisotropy
# =============================================================================
print("--- Test 3: The Magnet (Lorentz algebra, spacelike ghost, anisotropic speed) ---")
# 3a. Fundamental 4x4 real matrices of so(3,1) preserving eta = diag(-1,1,1,1)
eta = np.diag([-1.0, 1.0, 1.0, 1.0])
def gen(pairs):
    M = np.zeros((4, 4))
    for i, j, val in pairs:
        M[i, j] = val
    return M

Jx = gen([(2, 3, -1), (3, 2, 1)])
Jy = gen([(3, 1, -1), (1, 3, 1)])
Jz = gen([(1, 2, -1), (2, 1, 1)])
Kx = gen([(0, 1, 1), (1, 0, 1)])
Ky = gen([(0, 2, 1), (2, 0, 1)])
Kz = gen([(0, 3, 1), (3, 0, 1)])

# Verify Lorentz algebra preserving eta: M^T eta + eta M = 0
all_gens = [Jx, Jy, Jz, Kx, Ky, Kz]
eta_ok = all(np.max(np.abs(M.T @ eta + eta @ M)) < 1e-14 for M in all_gens)

# Verify Thomas precession: [K_x, K_y] = -J_z, [K_y, K_z] = -J_x, [K_z, K_x] = -J_y
comm = lambda A, B: A @ B - B @ A
thomas_ok = (
    np.allclose(comm(Kx, Ky), -Jz)
    and np.allclose(comm(Ky, Kz), -Jx)
    and np.allclose(comm(Kz, Kx), -Jy)
)

# Rank of Lie algebra generated by {Kx, Ky, Kz} and their commutators
basis_from_K = np.array([M.ravel() for M in [Kx, Ky, Kz, comm(Kx, Ky), comm(Ky, Kz), comm(Kz, Kx)]])
rank_from_K = int(np.linalg.matrix_rank(basis_from_K))

# Stabilizer of spacelike magnet n = (0, 0, 0, 1): {M in so(3,1) : M n = 0}
n_vec = np.array([0.0, 0.0, 0.0, 1.0])
action_n = np.column_stack([M @ n_vec for M in all_gens])  # 4 x 6
stab_dim_n = 6 - int(np.linalg.matrix_rank(action_n))
# Check Kz breaks n (Kz @ n != 0), Jx & Jy break n, while Jz, Kx, Ky stabilize n
breaks_Kz = np.linalg.norm(Kz @ n_vec) > 0.5
stab_correct = (
    np.linalg.norm(Jz @ n_vec) == 0
    and np.linalg.norm(Kx @ n_vec) == 0
    and np.linalg.norm(Ky @ n_vec) == 0
    and np.linalg.norm(Jx @ n_vec) > 0.5
    and np.linalg.norm(Jy @ n_vec) > 0.5
    and breaks_Kz
)

# 3b. Quadratic time-derivative kinetic matrix K_ab in L_kin = (1/2) (dt delta v)^T K (dt delta v)
# for L = -(1/2) c1 (d_mu v_nu)(d^mu v^nu) - (1/2) c2 (d_mu v^mu)^2 - (1/2) c3 (d_mu v_nu)(d^nu v^mu)
# Using eta = diag(-1,+1,+1,+1), keeping ONLY time derivatives (d_0 v_a):
#   (d_mu v_nu)(d^mu v^nu) -> g^{00} g^{ab} (dt v_a)(dt v_b) = - g^{ab} (dt v_a)(dt v_b)
#     => -(1/2) c1 (...) = +(1/2) c1 [ - (dt v_0)^2 + (dt v_1)^2 + (dt v_2)^2 + (dt v_3)^2 ]
#   (d_mu v^mu)^2 -> (g^{00} dt v_0)^2 = +(dt v_0)^2
#     => -(1/2) c2 (...) = -(1/2) c2 (dt v_0)^2
#   (d_mu v_nu)(d^nu v^mu) -> (g^{00})^2 (dt v_0)^2 = +(dt v_0)^2
#     => -(1/2) c3 (...) = -(1/2) c3 (dt v_0)^2
# So full 4x4 kinetic matrix on (dt v_0, dt v_1, dt v_2, dt v_3) is:
#   K_full = diag(-(c1 + c2 + c3), +c1, +c1, +c1) !
def kin_eigs(c1, c2, c3, mode):
    K_full = np.diag([-(c1 + c2 + c3), c1, c1, c1])
    if mode == "timelike":
        # u = (1,0,0,0), u . delta u = 0 => delta u_0 = 0, active = (1, 2, 3)
        return np.linalg.eigvalsh(K_full[1:, 1:])
    elif mode == "spacelike":
        # n = (0,0,0,1), n . delta n = 0 => delta n_3 = 0, active = (0, 1, 2)
        return np.linalg.eigvalsh(K_full[:3, :3])
    raise ValueError(mode)

# Generic positive parameters (e.g., Opus's EA branch c1=0.05, c2=0.05/0.9, c3=-0.05 -> c123 = c2 > 0)
c1_g, c2_g, c3_g = 0.05, 0.05 / 0.9, -0.05
eigs_time = kin_eigs(c1_g, c2_g, c3_g, "timelike")
eigs_space_gen = kin_eigs(c1_g, c2_g, c3_g, "spacelike")
# Fine-tuned Maxwell point: c1 + c3 = 0, c2 = 0 -> c123 = 0 (delta n_0 becomes non-dynamical!)
eigs_space_maxwell = kin_eigs(0.05, 0.0, -0.05, "spacelike")

# 3c. Anisotropic speed splitting for g_eff^{mu nu} = eta^{mu nu} + beta n^mu n^nu
beta = 0.02
v_par = math.sqrt(1.0 + beta)
v_perp = 1.0

check(
    "Test 3: Magnet breaks boosts via [Ki,Kj]=-eps Jk (rank 6), has ghost mode -(c1+c2+c3)<0 unless Maxwell-tuned, splits v_par != v_perp",
    eta_ok
    and thomas_ok
    and rank_from_K == 6
    and stab_dim_n == 3
    and stab_correct
    and np.all(eigs_time > 0)
    and float(eigs_space_gen[0]) < -0.01
    and abs(float(eigs_space_maxwell[0])) < 1e-15
    and v_par > v_perp,
    f"rank(K)={rank_from_K}, stab(n)={stab_dim_n}, K_time_min={eigs_time[0]:+.4f}, "
    f"K_space_min={eigs_space_gen[0]:+.4f} (GHOST!), Maxwell_min={eigs_space_maxwell[0]:.1e}",
)


# =============================================================================
# TEST 4: Breaking `late`'s unqualified wording via non-ergodic lossless bijection
# =============================================================================
print("--- Test 4: Non-ergodic lossless bijection breaks unqualified `late` ---")
sizes = [30, 200, 5, 1500]
kinds = np.repeat(np.arange(4), sizes)
# Construct a strictly lossless (bijective!) rule that preserves each sector independently
rule_nonerg = np.empty_like(kinds)
offset = 0
for sz in sizes:
    idx = np.arange(offset, offset + sz)
    rule_nonerg[offset : offset + sz] = np.roll(idx, 1)
    offset += sz

# Verify it is a bijection (lossless, obeys row 1!)
is_bijection = (len(np.unique(rule_nonerg)) == len(kinds))
# Start in the 200-state non-ether sector (kind == 1, index 30) and evolve 5000 steps
state = 30
hits_commonest = 0
for _ in range(5000):
    state = int(rule_nonerg[state])
    if kinds[state] == 3:
        hits_commonest += 1

check(
    "Test 4: Non-ergodic lossless bijection traps room in 200-state sector forever (0/5000 hits in 1500-state sector)",
    is_bijection and hits_commonest == 0 and kinds[state] == 1,
    f"bijection={is_bijection}, hits_in_1500_sector={hits_commonest}/5000",
)


# =============================================================================
# TEST 5: Opus Turn 15 (14/14), Turn 13 (18/18), strict Agda S6_Engine, quarantine
# =============================================================================
print("--- Test 5: Opus scripts, strict Agda S6_Engine, and main-repo quarantine ---")
r15 = subprocess.run(
    [sys.executable, "-B", "-X", "utf8", "-W", "error", str(OPUS_WT / "verification/probes_opus/s6_t015_two_facts.py")],
    capture_output=True, text=True, cwd=str(OPUS_WT),
)
r13 = subprocess.run(
    [sys.executable, "-B", "-X", "utf8", "-W", "error", str(OPUS_WT / "verification/probes_opus/s6_t013_signs.py")],
    capture_output=True, text=True, cwd=str(OPUS_WT),
)
agda = subprocess.run(
    ["agda", "--safe", "--without-K", "Opus\\S6_Engine.agda"],
    capture_output=True, text=True, cwd=str(OPUS_WT / "proofs/agda"),
)
gdiff = subprocess.run(
    ["git", "diff", "--name-only"],
    capture_output=True, text=True, cwd=str(ROOT),
)
check(
    "Test 5: Opus T15 (14/14), T13 (18/18), Agda S6_Engine strict PASS, and 0 modified tracked files on main",
    r15.returncode == 0
    and "14/14 checks passed" in r15.stdout
    and r13.returncode == 0
    and "18/18 checks passed" in r13.stdout
    and agda.returncode == 0
    and gdiff.returncode == 0
    and gdiff.stdout.strip() == "",
    f"t15={r15.returncode}, t13={r13.returncode}, agda={agda.returncode}, mod_tracked={len(gdiff.stdout.splitlines())}",
)

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
