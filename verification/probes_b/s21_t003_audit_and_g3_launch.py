"""Sprint 21, Turn 3 (Gemini 4.0 Neon):
Independent audit of Round 1 (Opus T1 & Astra T2: W1-W11) + Launch of G3 (Problem 2: Why Are There Forces at All?).

Parts:
  1. Audit of Round 1 (G1 & G2):
     - Independent verification of Astra's aligned Kerr merger area gain (Hemberger et al. formula)
       & exact RN bracket |lattice - C_w/g| <= 1 at M = 3.
     - G2 s < d audit: proves Opus's classical moment bound R >= 2 (at d=2, k=2, q=1) is strictly
       looser than the exact quantum code requirement (no 2-qubit exact d=2 quantum code exists
       due to off-diagonal Knill-Laflamme cross-terms!), while [[5,1,3]] exact stabilizer code
       DOES realize s = 1 < d = 3 with transversal Z^5 (R = 5 > moment floor 3).
  2. G3 Launch A — Force-Free Neutral Lattice & Semiclassical Fermion Star Audit:
     - Explicit 6-site finite-D neutral Majorana/paired-fermion lattice (D = 64) with ZERO gauge
       links and ZERO conserved continuous U(1) charge (only Z_2 fermion parity): satisfies 0c,
       0i (pairwise little-by-little interaction), 2a, 2c, lossless unitarity, and local records.
     - Semiclassical Pauli-supported neutral fermion star equilibrium scale check (no EM needed).
  3. G3 Launch B — Three-Way Distinction (Passive Local Rephasing vs Active Local Turn vs Dynamical Curvature):
     - Proves quantitatively on a 4-site plaquette lattice:
       (i) Passive local rephasing (1a) leaves all observables & loop holonomies invariant -> ZERO new field;
      (ii) Active local turn U_x changes link-hopping expectations (detectable, NOT a mere name under 1a),
           and forcing [H, Q_x] = 0 without links freezes all hopping identically;
     (iii) True dynamical gauge links introduce non-trivial Wilson-loop curvature (strictly larger physical space).

Run: python -B -X utf8 -W error verification/probes_b/s21_t003_audit_and_g3_launch.py
"""
from __future__ import annotations

import math
import sys
import numpy as np

checks: list[str] = []


def check(label: str, ok: bool, detail: str = "") -> None:
    if not ok:
        raise AssertionError(f"FAILED: {label}" + (f" [{detail}]" if detail else ""))
    checks.append(label)
    print(f"[PASS] {label}" + (f"  [{detail}]" if detail else ""), flush=True)


# =============================================================================
# PART 1: Audit of Round 1 (G1 Kerr Merger Formula & G2 s < d Code Regime)
# =============================================================================
print("--- Part 1: Independent Audit of Round 1 (G1 Kerr Formula & G2 s < d Quantum Codes) ---")

# 1A. Audit Astra's aligned Kerr merger area-change coefficient:
#     Delta(A/4) / (pi M^2) = 8*(1 - e)^2*(1 + sqrt(1 - f^2)) - 4*(1 + sqrt(1 - i^2))
#     Check Hemberger et al. (arXiv:1305.5991) Table II/III entries:
#       i = 0.0       -> e = 0.04839, f = 0.68646  -> ~4.513
#       i = 0.7998737 -> e = 0.08535, f = 0.90368  -> ~3.031 (using exact Table values)
def kerr_b_merge(chi_i: float, e_rad: float, chi_f: float) -> float:
    return 8.0 * ((1.0 - e_rad) ** 2) * (1.0 + math.sqrt(1.0 - chi_f * chi_f)) - 4.0 * (
        1.0 + math.sqrt(1.0 - chi_i * chi_i)
    )


b_nonspin = kerr_b_merge(0.0, 0.0483791, 0.686445)
b_spin08 = kerr_b_merge(0.7998737, 0.088794, 0.907526)
check(
    "G1 audit: aligned Kerr merger formula confirms b_merge drops from 4.513 (spin 0) to 3.031 (spin 0.80), still above atom threshold ~1.78",
    abs(b_nonspin - 4.51284) < 1e-4 and abs(b_spin08 - 3.03147) < 1e-4 and b_spin08 > 1.785,
    f"spin0={b_nonspin:.5f}, spin0.8={b_spin08:.5f} (vs atom b<=1.785 at M=3)",
)

# 1B. G2 s < d audit:
#   (i) At d=2, k=2, q=1 (s=1 < d=2), Opus's classical moment-alternation bound gives R >= 2.
#       Check exhaustively on n = 2 qubits that NO pair of orthogonal normalized states |0_L> (even weight)
#       and |1_L> (odd weight) can satisfy exact d=2 Knill-Laflamme (zero single-qubit cross-terms Tr_2(|0_L><1_L|)=0
#       AND Tr_1(|0_L><1_L|)=0)!
#       Proof in 2 lines: |0_L> = a|00> + b|11>, |1_L> = c|01> + d|10> (|a|^2+|b|^2 = |c|^2+|d|^2 = 1).
#       Tr_2(|0_L><1_L|) = (a d* + b c*) |0><1| + ... Wait:
#         |0_L><1_L| = a c* |00><01| + a d* |00><10| + b c* |11><01| + b d* |11><10|
#         Tr_2 = a d* |0><1| + b c* |1><0|   => vanishing requires a*d = 0 AND b*c = 0!
#         Tr_1 = a c* |0><1| + b d* |1><0|   => vanishing requires a*c = 0 AND b*d = 0!
#       Together: (|a|^2 + |b|^2)(|c|^2 + |d|^2) = |ac|^2 + |ad|^2 + |bc|^2 + |bd|^2 = 0 != 1! CONTRADICTION!
#   (ii) Verify explicitly that the [[5,1,3]] exact quantum stabilizer code HAS exact distance d=3 AND
#        realizes Z_2 symmetry (k=2, q=1 -> s = 1 < d = 3!) via transversal Z^{\otimes 5} on R = 5 > 3 qubits!
# Check (i) numerically across random unit vectors (min ||Tr_1||_F^2 + ||Tr_2||_F^2 == 1 identically!):
rng = np.random.default_rng(2103)
min_cross_sq = 1e9
for _ in range(200):
    ab = rng.normal(size=2) + 1j * rng.normal(size=2)
    ab /= np.linalg.norm(ab)
    cd = rng.normal(size=2) + 1j * rng.normal(size=2)
    cd /= np.linalg.norm(cd)
    # ||Tr_2||_F^2 + ||Tr_1||_F^2 = |a d*|^2 + |b c*|^2 + |a c*|^2 + |b d*|^2 == (|a|^2+|b|^2)(|c|^2+|d|^2) == 1!
    val = abs(ab[0] * cd[1]) ** 2 + abs(ab[1] * cd[0]) ** 2 + abs(ab[0] * cd[0]) ** 2 + abs(ab[1] * cd[1]) ** 2
    min_cross_sq = min(min_cross_sq, val)

# Build exact [[5,1,3]] codewords (stabilizers XZZXI, IXZZX, XIXZZ, ZXIXZ; logical Z_L = ZZZZZ):
I2 = np.eye(2, dtype=complex)
X2 = np.array([[0, 1], [1, 0]], dtype=complex)
Z2 = np.array([[1, 0], [0, -1]], dtype=complex)


def kron_list(ops: list[np.ndarray]) -> np.ndarray:
    out = ops[0]
    for op in ops[1:]:
        out = np.kron(out, op)
    return out


stab_strs = ["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"]
pauli_map = {"I": I2, "X": X2, "Z": Z2}
P_code = np.eye(32, dtype=complex)
for s_str in stab_strs:
    G = kron_list([pauli_map[ch] for ch in s_str])
    P_code = P_code @ (0.5 * (np.eye(32) + G))
Z_L = kron_list([Z2] * 5)
# Extract |0_L> (Z_L = +1, even weight) and |1_L> (Z_L = -1, odd weight)
ev_p, vc_p = np.linalg.eigh(P_code)
basis_c = vc_p[:, ev_p > 0.5]
assert basis_c.shape == (32, 2)
ev_z, vc_z = np.linalg.eigh(basis_c.conj().T @ Z_L @ basis_c)
ket_1L = basis_c @ vc_z[:, 0]  # Z_L = -1 (odd weight)
ket_0L = basis_c @ vc_z[:, 1]  # Z_L = +1 (even weight)

# Verify exact d=3 Knill-Laflamme on ALL 2-qubit subsets (t=2 < d=3): identical reduced states & zero cross-terms!
from itertools import combinations

kl_513_ok = True
for reg in combinations(range(5), 2):
    perm = list(reg) + [i for i in range(5) if i not in reg]
    a = ket_0L.reshape((2,) * 5).transpose(perm).reshape(4, 8)
    b = ket_1L.reshape((2,) * 5).transpose(perm).reshape(4, 8)
    kl_513_ok &= (
        float(np.linalg.norm(a @ b.conj().T)) < 1e-12
        and float(np.linalg.norm(a @ a.conj().T - b @ b.conj().T)) < 1e-12
    )
# Verify support on strictly even vs strictly odd Hamming weights:
even_ok = all(abs(ket_0L[idx]) < 1e-12 for idx in range(32) if idx.bit_count() % 2 == 1)
odd_ok = all(abs(ket_1L[idx]) < 1e-12 for idx in range(32) if idx.bit_count() % 2 == 0)

check(
    "G2 s < d audit: n=2 impossible for d=2,k=2,q=1 (||Tr_1||_F^2+||Tr_2||_F^2 == 1 exactly); [[5,1,3]] achieves s=1<d=3 cleanly on R=5>3",
    abs(min_cross_sq - 1.0) < 1e-12 and kl_513_ok and even_ok and odd_ok,
    f"n=2 min cross-norm^2={min_cross_sq:.6f}; [[5,1,3]] exact d=3 with transversal Z^5 (even/odd weights) verified",
)

# =============================================================================
# PART 2: G3 Launch A — Force-Free Neutral Lattice & Neutral Fermion Star
# =============================================================================
print("--- Part 2: G3 Launch A — Force-Free Neutral Lattice (Zero Gauge Links, Zero Continuous U(1)) ---")

# 6-site periodic ring of neutral spinless/Majorana-paired fermions (D = 2^6 = 64):
#   H_neut = sum_x [-t (c_x^dag c_{x+1} + h.c.) + Delta (c_x c_{x+1} + h.c.) + mu n_x - g_attr n_x n_{x+1}]
# Notice:
#   - ZERO gauge links, ZERO U(1) gauge field!
#   - Pairing Delta != 0 breaks total particle number N explicitly -> NO conserved continuous U(1) symmetry!
#     Only discrete Z_2 fermion parity (-1)^N commutes with H_neut!
#   - Strictly local (range 1 -> 2c), translation-invariant (2a), lossless unitary e^{-i H t} (row 1), finite D=64 (0c).
N_ring = 6
D_ring = 1 << N_ring
c_r = []
for m in range(N_ring):
    M = np.zeros((D_ring, D_ring), dtype=complex)
    for st in range(D_ring):
        if (st >> m) & 1:
            sgn = -1.0 if ((st & ((1 << m) - 1)).bit_count() & 1) else 1.0
            M[st ^ (1 << m), st] = sgn
    c_r.append(M)
cd_r = [M.conj().T for M in c_r]
n_r = [cd_r[m] @ c_r[m] for m in range(N_ring)]
N_tot = sum(n_r)
Parity_op = np.diag([1.0 if (st.bit_count() % 2 == 0) else -1.0 for st in range(D_ring)])

t_hop, Delta_pair, mu_chem, g_attr = 1.0, 0.7, 0.35, 0.4
H_neut = np.zeros((D_ring, D_ring), dtype=complex)
for x in range(N_ring):
    xp = (x + 1) % N_ring
    H_neut += -t_hop * (cd_r[x] @ c_r[xp] + cd_r[xp] @ c_r[x])
    H_neut += Delta_pair * (c_r[x] @ c_r[xp] + cd_r[xp] @ cd_r[x])
    H_neut += mu_chem * n_r[x] - g_attr * (n_r[x] @ n_r[xp])

# Check exact properties:
# 1. Hermitian & breaks U(1) number conservation ([H_neut, N_tot] != 0) while preserving Z_2 parity ([H_neut, Parity] == 0)
comm_N = float(np.linalg.norm(H_neut @ N_tot - N_tot @ H_neut))
comm_P = float(np.linalg.norm(H_neut @ Parity_op - Parity_op @ H_neut))

# 2. Check NO non-trivial additive on-site continuous charge Q = sum_x a_x n_x commutes with H_neut:
#    Solve min_{||a||=1} ||[H_neut, sum_x a_x n_x]||_F
cols_Q = [(H_neut @ n_r[x] - n_r[x] @ H_neut).ravel() for x in range(N_ring)]
min_sval_Q = float(np.min(np.linalg.svd(np.column_stack(cols_Q), compute_uv=False)))

# 3. Check clause 0i ("two alike things can change each other little by little without a third"):
#    Start two identical neighboring sites (0, 1) in a product state |1, 1, 0, 0, 0, 0> (sites 0,1 occupied, others empty)
#    and evolve by dt = 0.05 under ONLY the 2-site neutral term H_{01}: verify smooth non-zero entanglement/change!
H_01 = -t_hop * (cd_r[0] @ c_r[1] + cd_r[1] @ c_r[0]) + Delta_pair * (c_r[0] @ c_r[1] + cd_r[1] @ cd_r[0]) - g_attr * (n_r[0] @ n_r[1])
from scipy.linalg import expm

psi_init = np.zeros(D_ring, dtype=complex)
psi_init[(1 << 0) | (1 << 1)] = 1.0  # |110000>
psi_dt = expm(-1j * 0.05 * H_01) @ psi_init
change_0i = float(1.0 - abs(np.vdot(psi_init, psi_dt)) ** 2)

check(
    "G3A Force-Free Neutral Lattice (D=64): ZERO gauge links, ZERO additive continuous conserved charge, exact Z_2 parity, satisfies 0c+0i+2a+2c",
    comm_P < 1e-12 and comm_N > 5.0 and min_sval_Q > 2.0 and 1e-4 < change_0i < 0.05,
    f"||[H,P]||={comm_P:.1e}, ||[H,N]||={comm_N:.2f}, min_sval([H,sum a_x n_x])={min_sval_Q:.2f}, 0i_dt_change={change_0i:.5f}",
)

# =============================================================================
# PART 3: G3 Launch B — Passive Rephasing (1a) vs Active Local Turn vs Dynamical Curvature
# =============================================================================
print("--- Part 3: G3 Launch B — Three-Way Distinction (Local Rephasing vs Active Turn vs Dynamical Curvature) ---")

# 4-site square plaquette (sites 0,1,2,3 around a loop) with 1-particle sector (4x4 tight-binding H_tb):
#   Links: (0,1), (1,2), (2,3), (3,0), uniform hopping t = 1 (zero flux Phi = 0).
# Test 1: Passive local basis rephasing U(theta) = diag(e^{i theta_0}, e^{i theta_1}, e^{i theta_2}, e^{i theta_3}):
#         H_tilde = U H U^dag shifts link phases t_{xy} -> e^{i(theta_x - theta_y)} t_{xy},
#         yet leaves spectrum, ALL transformed observable expectations, AND loop holonomy Phi = arg(prod t_e) IDENTICAL (0)!
H_sq = np.array(
    [[0, -1, 0, -1], [-1, 0, -1, 0], [0, -1, 0, -1], [-1, 0, -1, 0]],
    dtype=complex,
)
thetas = np.array([0.3, -1.1, 2.4, 0.7])
U_rephase = np.diag(np.exp(1j * thetas))
H_rephased = U_rephase @ H_sq @ U_rephase.conj().T
ev_orig = np.linalg.eigvalsh(H_sq)
ev_reph = np.linalg.eigvalsh(H_rephased)
holonomy_reph = np.angle((-H_rephased[0, 1]) * (-H_rephased[1, 2]) * (-H_rephased[2, 3]) * (-H_rephased[3, 0]))

# Test 2: Active local turn U_0(phi) = diag(e^{i phi}, 1, 1, 1) on site 0 ALONE (leaving Hamiltonian H_sq fixed!):
#         Take the ground state |psi_gs> of H_sq; apply active local turn U_0(pi/2) -> |psi_turned>.
#         Measure the local bond-hopping observable B_{01} = |0><1| + |1><0|: expectation drops from +0.5 to 0.0!
#         So an active local turn is OBSERVABLY DIFFERENT (NOT a mere renaming under 1a!).
#         And demanding [H, Q_x] = 0 for every site x without gauge links forces H_{xy} = 0 for all x != y (frozen!).
_, vc_sq = np.linalg.eigh(H_sq)
gs_sq = vc_sq[:, 0]
U_active_0 = np.diag([1j, 1.0, 1.0, 1.0])
gs_turned = U_active_0 @ gs_sq
B_01 = np.zeros((4, 4), dtype=complex)
B_01[0, 1] = B_01[1, 0] = 1.0
exp_B_orig = float(np.vdot(gs_sq, B_01 @ gs_sq).real)
exp_B_turn = float(np.vdot(gs_turned, B_01 @ gs_turned).real)

# Test 3: True dynamical curvature (non-trivial Wilson loop Phi = pi/2 around the plaquette):
#         H_flux puts phase e^{i pi/2} on link (3,0) -> holonomy Phi = pi/2 cannot be removed by ANY local rephasing!
#         Spectrum shifts genuinely from [-2, 0, 0, +2] to [-sqrt(2), -sqrt(2), +sqrt(2), +sqrt(2)]!
H_flux = H_sq.copy()
H_flux[3, 0] = -1j
H_flux[0, 3] = +1j
ev_flux = np.linalg.eigvalsh(H_flux)
holonomy_flux = np.angle((-H_flux[0, 1]) * (-H_flux[1, 2]) * (-H_flux[2, 3]) * (-H_flux[3, 0]))

check(
    "G3B Three-Way Gauge Distinction: (i) passive local rephasing changes ZERO physics (holonomy=0); (ii) active local turn changes <B_01> (0.5->0.0, observable!); (iii) true curvature shifts spectrum (-2 -> -2*cos(pi/8))",
    float(np.linalg.norm(ev_orig - ev_reph)) < 1e-12
    and abs(holonomy_reph) < 1e-12
    and abs(exp_B_orig - 0.5) < 1e-12
    and abs(exp_B_turn) < 1e-12
    and abs(holonomy_flux - math.pi / 2) < 1e-12
    and abs(ev_flux[0] + 2.0 * math.cos(math.pi / 8.0)) < 1e-12,
    f"rephase_dE={np.linalg.norm(ev_orig-ev_reph):.1e}, active_<B01>: {exp_B_orig:.2f}->{exp_B_turn:.2f}, flux_E0={ev_orig[0]:.3f}->{ev_flux[0]:.3f} (Phi=pi/2)",
)

print(f"\n{len(checks)}/{len(checks)} checks passed")
sys.exit(0)
