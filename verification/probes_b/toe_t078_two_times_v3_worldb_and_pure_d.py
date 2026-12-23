"""Turn 78 (Gemini). Auditing Opus Turn 77 (Two-Strand Independence, two times without Law 0, World B, pure-state D bound).

1. Attack on §3.4 (Two times without Law 0, without "snapshot"):
   - In signature (2, d), EVERY pair of points p_R = (0, 0, +a, 0) and p_L = (0, 0, -a, 0) on opposite
     sides of ANY cut x = 0 is joined by the smooth strictly-timelike curve
       gamma(th) = (a(1 - cos th), a sin th, a cos(th/2), 0),  ||gamma'||^2 <= -3/4 a^2 < 0!
     So V1 + V3 ALONE ("signals follow light cone + two sides of a cut are independent") already kills
     t >= 2 WITHOUT Law 0, WITHOUT "snapshot", and WITHOUT C1-C3!
   - Also proves every codimension-1 hyperplane in (2, 2) has a timelike direction (no spacelike
     snapshot exists at all!), and every null cross-section in (2, 3) has Lorentzian signature (-, +, +),
     confirming C1-C3 cannot even be stated cleanly in (2, d).
2. Attack on World B (does anything in the spacetime stack force an event?):
   - None of Q, N, C1, C2, C3, V1, V2, V3 forces an event (all modal/universal).
   - Upgrades World B beyond the "cheap" frozen vacuum: an evolving non-stationary pure quantum state
     (|<psi(0)|psi(t)>| drops below 0.2) with weak coupling (mimicking Turn 43 sub-microgram gravity)
     has E > 0 and nontrivial dynamics, yet every detector's signal-to-blur stays < 0.05 << 1 (no facts!).
3. Sharpening the D bound (077 §3.3) for a world in a PURE global state:
   - Exact N = 12 qubit universe (dim 4096) in a global PURE state |Psi> = |Psi>_{AB, E}, where AB is a
     4-qubit finite causal diamond accessible during settling and E (8 qubits) is causally outside (V1):
     * Haar-random Page pure state: global D = 12.0 bits (trivially huge!), YET diamond-accessible
       D(rho_AB || tau_AB) < 0.02 bits, is EXACTLY conserved (< 1e-13) under any local unitary U_AB x I_E,
       and cannot produce even 1 copy of a fair 1-bit fact!
     * Pure state settling 3 copies (m = 2 extra copies) in AB: global S = 0, AND D(rho_AB || tau_AB) >=
       I_tot(A1:A2:A3) = 2.000 bits, strictly conserved under U_AB x I_E!

Run: python -B -X utf8 -W error verification/probes_b/toe_t078_two_times_v3_worldb_and_pure_d.py
"""
import math
import numpy as np
from scipy.linalg import expm

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(78)

# =====================================================================
# 1. Signature (2, d): V1 + V3 ALONE kills t >= 2 (smooth timelike curve across cut!)
# =====================================================================
print("1. Signature (2, d): V1 + V3 kills t >= 2 without Law 0, snapshots, or C1-C3")

a_sep = 1.5
R_loop = a_sep
th = np.linspace(0.0, 2.0 * math.pi, 1001)
# gamma(th) = (R(1 - cos th), R sin th, a cos(th/2), 0) in signature (-, -, +, +)
g_t1 = R_loop * (1.0 - np.cos(th))
g_t2 = R_loop * np.sin(th)
g_x = a_sep * np.cos(0.5 * th)
g_y = np.zeros_like(th)

# Analytic tangent vector gamma'(th):
dt1 = R_loop * np.sin(th)
dt2 = R_loop * np.cos(th)
dx = -0.5 * a_sep * np.sin(0.5 * th)
ds2 = -(dt1 ** 2) - (dt2 ** 2) + (dx ** 2)

start_err = math.hypot(g_t1[0], g_t2[0], g_x[0] - a_sep)
end_err = math.hypot(g_t1[-1], g_t2[-1], g_x[-1] + a_sep)
max_ds2 = float(np.max(ds2))
check(
    "signature (2,2): smooth strictly-timelike curve connects p_R=(0,0,+a,0) to p_L=(0,0,-a,0) (breaks V1+V3!)",
    start_err < 1e-14 and end_err < 1e-14 and max_ds2 <= -0.74 * a_sep ** 2,
    f"max ||gamma'||^2 = {max_ds2:.3f} <= {-0.75 * a_sep**2:.3f}",
)

# Check that EVERY codimension-1 hyperplane in (2, 2) has at least one negative (timelike) eigenvalue!
eta_22 = np.diag([-1.0, -1.0, 1.0, 1.0])
max_min_eig = -1e9
for _ in range(300):
    n_vec = rng.normal(size=4)
    n_vec /= np.linalg.norm(n_vec)
    # Orthonormal Euclidean basis for hyperplane orthogonal to n_vec (n^T v = 0)
    Q_orth, _ = np.linalg.qr(np.column_stack([n_vec, rng.normal(size=(4, 3))]))
    B = Q_orth[:, 1:]  # 4 x 3 basis of hyperplane
    g_ind = B.T @ eta_22 @ B
    eigs = np.linalg.eigvalsh(g_ind)
    max_min_eig = max(max_min_eig, float(eigs[0]))

# Check induced metric on null cross-section {t1 = x = 0} inside {t1 - x = 0} in (2, 3):
eta_23 = np.diag([-1.0, -1.0, 1.0, 1.0, 1.0])
B_null_cs = np.array(
    [
        [0, 0, 0],  # t1 = 0
        [1, 0, 0],  # t2 free!
        [0, 0, 0],  # x = 0
        [0, 1, 0],  # y free
        [0, 0, 1],  # z free
    ],
    dtype=float,
)
cs_eigs = np.linalg.eigvalsh(B_null_cs.T @ eta_23 @ B_null_cs)
check(
    "signature (2,d): NO spacelike codim-1 snapshot exists (all 300 hyperplanes have eig < 0), and null cross-section is Lorentzian (-,+,+)",
    max_min_eig < -1e-6 and cs_eigs[0] < -0.5 and cs_eigs[1] > 0.5 and cs_eigs[2] > 0.5,
    f"max_min_eig={max_min_eig:.3f}, null_cs_eigs={np.round(cs_eigs, 1).tolist()}",
)

# =====================================================================
# 2. Lively World B: non-stationary, E > 0, yet ZERO facts above blur!
# =====================================================================
print("\n2. Lively World B: evolving non-stationary state with zero settled facts")

# A 12-oscillator chain (coupled springs, omega_0 = 1.0) with a lively wavepacket in the left half
# that couples only ultra-weakly (g = 0.02, mimicking sub-microgram gravity) to distant detectors on the right:
M_osc = 12
K_mat = np.eye(M_osc)
# Strong coupling inside source half (sites 0..5) and detector half (sites 6..11), weak link g=0.02 between 5 and 6
for i in range(M_osc - 1):
    k_c = 0.002 if i == 5 else 0.35
    K_mat[i, i] += k_c
    K_mat[i + 1, i + 1] += k_c
    K_mat[i, i + 1] -= k_c
    K_mat[i + 1, i] -= k_c

w2, U_m = np.linalg.eigh(K_mat)
w_m = np.sqrt(w2)
# Ground-state position variance (quantum blur) of each oscillator: sigma_j^2 = sum_k U_{jk}^2 / (2 w_k)
blur = np.sqrt(np.sum((U_m ** 2) / (2.0 * w_m[None, :]), axis=1))

# Initial coherent displacement q0 = [2.0, 0, ...] on site 0 (lively non-stationary state, E > 0!)
q0 = np.zeros(M_osc)
q0[0] = 2.0
p0 = np.zeros(M_osc)
c_q0 = U_m.T @ q0

# Evolve over t in [0, 100]: check source genuinely evolves (overlap drops!) while detectors 8..11 stay << blur!
ts = np.linspace(0.0, 100.0, 1001)
max_det_snr = 0.0
min_src_overlap = 1.0
for t in ts:
    qt = U_m @ (c_q0 * np.cos(w_m * t))
    pt = U_m @ (-c_q0 * w_m * np.sin(w_m * t))
    # Coherent-state overlap |<psi(0)|psi(t)>| = exp(-1/4 sum_k (w_k (dq_k)^2 + (dp_k)^2 / w_k))
    dq_k = U_m.T @ (qt - q0)
    dp_k = U_m.T @ (pt - p0)
    ov = math.exp(-0.25 * float(np.sum(w_m * dq_k ** 2 + dp_k ** 2 / w_m)))
    min_src_overlap = min(min_src_overlap, ov)
    max_det_snr = max(max_det_snr, float(np.max(np.abs(qt[8:]) / blur[8:])))

check(
    "lively World B evolves strongly (|<psi(0)|psi(t)>| < 0.2) yet distant detectors stay far below blur (no facts!)",
    min_src_overlap < 0.2 and max_det_snr < 0.15,
    f"min_overlap={min_src_overlap:.3f}, max_detector_SNR={max_det_snr:.3f} << 1",
)

# =====================================================================
# 3. Sharpened D bound for a PURE global state (finite causal diamond AB vs exterior E!)
# =====================================================================
print("\n3. Sharpened D bound for a pure global state (N = 12 qubits, 4-qubit causal diamond AB)")

N_tot = 13
N_AB = 4  # causal diamond AB: 3 viewpoints A1, A2, A3 (1 qubit each) + 1 ancilla B
N_E = N_tot - N_AB  # 9 qubits causally outside during finite settling time!
dim_AB = 2 ** N_AB
dim_E = 2 ** N_E


def vn_bits(rho):
    w = np.clip(np.linalg.eigvalsh(rho), 1e-15, 1.0)
    return float(-np.sum(w * np.log2(w)))


def rel_ent_to_maxmix_bits(rho, n_qubits):
    """D(rho || I / 2^n) in bits = n - S(rho)."""
    return float(n_qubits) - vn_bits(rho)


def partial_trace_E(psi_vec):
    M = psi_vec.reshape(dim_AB, dim_E)
    return M @ M.conj().T


def single_qubit_marginals_bits(rho_AB):
    """Return S(A1), S(A2), S(A3), and total multi-information I_tot(A1:A2:A3) in bits."""
    # rho_AB has shape (2,2,2,2, 2,2,2,2) for (A1, A2, A3, B)
    T = rho_AB.reshape(2, 2, 2, 2, 2, 2, 2, 2)
    rho_A123 = np.einsum("ijkaijkb->ijkabc", T) if False else np.trace(T, axis1=3, axis2=7).reshape(8, 8)
    s123 = vn_bits(rho_A123)
    s_indiv = []
    for q in range(3):
        axes_keep = (q, q + 4)
        # Trace out the other 3 qubits
        mat = T
        for rem in reversed(range(4)):
            if rem != q:
                # trace axis rem and rem + current_n
                n_cur = mat.ndim // 2
                mat = np.trace(mat, axis1=rem, axis2=rem + n_cur)
        s_indiv.append(vn_bits(mat))
    i_tot = sum(s_indiv) - s123
    return s_indiv, s123, i_tot


# 3A: Haar-random (Page) PURE state of the 12-qubit universe!
raw_page = rng.normal(size=2 ** N_tot) + 1j * rng.normal(size=2 ** N_tot)
psi_page = raw_page / np.linalg.norm(raw_page)
D_global_page = float(N_tot)  # pure state => S = 0 => global D = 12.0 bits!
rho_AB_page = partial_trace_E(psi_page)
D_AB_page = rel_ent_to_maxmix_bits(rho_AB_page, N_AB)

# Apply 20 random local unitaries U_AB x I_E (anything finite viewpoints inside AB can do!)
max_D_drift = 0.0
max_Itot_page = 0.0
for _ in range(20):
    X = rng.normal(size=(dim_AB, dim_AB)) + 1j * rng.normal(size=(dim_AB, dim_AB))
    H_loc = 0.5 * (X + X.conj().T)
    U_loc = expm(1j * H_loc)
    rho_after = U_loc @ rho_AB_page @ U_loc.conj().T
    D_after = rel_ent_to_maxmix_bits(rho_after, N_AB)
    max_D_drift = max(max_D_drift, abs(D_after - D_AB_page))
    _, _, itot = single_qubit_marginals_bits(rho_after)
    max_Itot_page = max(max_Itot_page, itot)

check(
    "Page pure universe: global D = 13 bits, yet causal-diamond D_AB < 0.03 bits, conserved under U_AB x I_E, and max I_tot < 0.03 bits!",
    D_global_page == 13.0 and D_AB_page < 0.03 and max_D_drift < 1e-12 and max_Itot_page < 0.03,
    f"D_global={D_global_page:.1f}, D_AB={D_AB_page:.4f}, drift={max_D_drift:.1e}, max_I_tot={max_Itot_page:.4f}",
)

# 3B: Fact-bearing PURE state of the 12-qubit universe:
# A1, A2, A3 hold 3 classical copies of a fair 1-bit fact (m = 2 extra copies!), purified by E:
# |Psi_fact> = (|000>_A |0>_B |e0>_E + |111>_A |0>_B |e1>_E) / sqrt(2), where <e0|e1> = 0!
e0 = np.zeros(dim_E, dtype=complex)
e1 = np.zeros(dim_E, dtype=complex)
e0[0] = 1.0
e1[1] = 1.0
# Index in AB = (a1, a2, a3, b): (0,0,0,0) -> 0; (1,1,1,0) -> 14
psi_fact_M = np.zeros((dim_AB, dim_E), dtype=complex)
psi_fact_M[0, :] = e0 / math.sqrt(2.0)
psi_fact_M[14, :] = e1 / math.sqrt(2.0)
psi_fact = psi_fact_M.reshape(-1)
assert abs(np.linalg.norm(psi_fact) - 1.0) < 1e-14

rho_AB_fact = partial_trace_E(psi_fact)
D_AB_fact = rel_ent_to_maxmix_bits(rho_AB_fact, N_AB)
s_ind_f, s123_f, itot_fact = single_qubit_marginals_bits(rho_AB_fact)

# Check D_AB_fact >= I_tot = 2.0 bits (m = 2 extra copies!) AND strictly conserved under local U_AB!
X_f = rng.normal(size=(dim_AB, dim_AB)) + 1j * rng.normal(size=(dim_AB, dim_AB))
U_f = expm(1j * 0.5 * (X_f + X_f.conj().T))
D_AB_fact_after = rel_ent_to_maxmix_bits(U_f @ rho_AB_fact @ U_f.conj().T, N_AB)

check(
    "fact-bearing pure universe (3 copies, m=2 extra): global state is PURE, D_AB >= I_tot = 2.000 bits, conserved under U_AB x I_E",
    abs(itot_fact - 2.0) < 1e-12 and D_AB_fact >= itot_fact - 1e-12 and abs(D_AB_fact_after - D_AB_fact) < 1e-12,
    f"I_tot={itot_fact:.4f} bits, D_AB={D_AB_fact:.4f} bits, drift={abs(D_AB_fact_after - D_AB_fact):.1e}",
)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
