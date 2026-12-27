"""Sprint 16, Turn 9 (Gemini 4.0 Neon).
1. Independent line-by-line verification of Astra's T8 One-Wing Theorem intermediate inequalities
   (including unnormalized Q_t with Tr Q_t != 1, generalized relative entropy D_XBE <= phi(-t),
   and data processing D_B <= D_XB).
2. Challenging Astra's T8 Curved Reversal:
   - Using the stationary curved reference omega_1^stat ~ W_1(J_1) exp(b_1 C_1) eliminates the
     reversal on cut-1-only perturbations (Delta S_1^gen = -D_1 <= 0, Delta S_2^gen = 0).
   - However, strict log-concavity of W_1 still obstructs simultaneous exact stationarity at BOTH
     cuts for a W_2(J_2) depending on J_2 alone; in physical SdS, that mismatch scales as O(1/S_0)!
3. Exact 1+1D and 3+1D numerical check of Opus's 0.1 mm estimate, one-wing vs joint bounds,
   and conditional E_B scaling in 3+1D.

Run: python -B -X utf8 -W error verification/probes_b/s16_t009_audit_and_3d_estimates.py
"""
import math
import numpy as np
from scipy.optimize import brentq

checks = []


def check(name, ok, detail=""):
    assert ok, f"FAIL: {name} [{detail}]"
    checks.append(name)
    print(f"[PASS] {name}" + (f"  [{detail}]" if detail else ""))


def mat_log_supp(rho):
    ev, U = np.linalg.eigh(0.5 * (rho + rho.conj().T))
    return (U * np.log(np.where(ev > 1e-14, ev, 1.0))) @ U.conj().T


def gen_rel_ent(P, Q):
    """Generalized relative entropy D(P || Q) = Tr(P log P - P log Q - P + Q) for unnormalized P, Q >= 0."""
    return float(
        np.trace(P @ (mat_log_supp(P) - mat_log_supp(Q)) - P + Q).real
    )


def hom_vn_ent(P):
    """Homogeneous von Neumann entropy S_hom(P) = -Tr(P log P) + (Tr P) log(Tr P)."""
    ev = np.linalg.eigvalsh(0.5 * (P + P.conj().T))
    ev = ev[ev > 1e-14]
    trP = float(np.sum(ev))
    return float(-np.sum(ev * np.log(ev)) + trP * math.log(trP))


def reduce_4(rho, dims, keep):
    """Partial trace of density matrix on 4 factors (dims = [d0, d1, d2, d3])."""
    keep = tuple(sorted(keep))
    t = rho.reshape(list(dims) + list(dims))
    cur_dims = list(dims)
    for i in sorted(set(range(4)) - set(keep), reverse=True):
        t = np.trace(t, axis1=i, axis2=i + len(cur_dims))
        cur_dims.pop(i)
    d_out = int(np.prod(cur_dims)) if cur_dims else 1
    return t.reshape(d_out, d_out)


# =====================================================================
# 1. Line-by-line audit of Astra's T8 One-Wing Proof (unnormalized Q_t!)
# =====================================================================
print("--- 1. Line-by-line audit of Astra's T8 One-Wing Theorem (unnormalized Q_t)")
rng = np.random.default_rng(16009)
phi = lambda u: (1.0 + u) * math.log(1.0 + u) - u

max_id_err = 0.0
max_nonunif_tr = 0.0
for trial in range(40):
    dims = [3, 2, 2, 2]  # A, X, B, E
    dA, dX, dB, dE = dims
    psi = rng.standard_normal(dims) + 1j * rng.standard_normal(dims)
    psi /= np.linalg.norm(psi)
    # Random Hermitian contraction H on A with nonzero Tr(H rho_A) so Tr(Q_t) != 1!
    M = rng.standard_normal((dA, dA)) + 1j * rng.standard_normal((dA, dA))
    H = 0.5 * (M + M.conj().T)
    H /= np.linalg.norm(H, 2) + 0.05

    rho_full = np.outer(psi.ravel(), psi.ravel().conj())
    rho_A = reduce_4(rho_full, dims, [0])
    rho_AXB = reduce_4(rho_full, dims, [0, 1, 2])
    # Compute exact w_A = Tr_XB(rho_AXB O)
    K_AX = -mat_log_supp(reduce_4(rho_full, dims, [0, 1]))
    K_XB = -mat_log_supp(reduce_4(rho_full, dims, [1, 2]))
    K_A = -mat_log_supp(rho_A)
    K_B = -mat_log_supp(reduce_4(rho_full, dims, [2]))
    O = (
        np.kron(K_AX, np.eye(dB))
        + np.kron(np.eye(dA), K_XB)
        - np.kron(K_A, np.eye(dX * dB))
        - np.kron(np.eye(dA * dX), K_B)
    )
    mu = float(np.trace(rho_AXB @ O).real)
    w_A = np.einsum("ijkpjk->ip", (rho_AXB @ O).reshape(dA, dX, dB, dA, dX, dB))
    tr_HwA = float(np.trace(H @ w_A).real)

    # Apply unnormalized filter sqrt(I + t H) on A for t = 0.35
    t = 0.35
    evH, UH = np.linalg.eigh(H)
    F_op = (UH * np.sqrt(1.0 + t * evH)) @ UH.conj().T
    psi_t = np.einsum("ia,axbe->ixbe", F_op, psi)
    rho_t_full = np.outer(psi_t.ravel(), psi_t.ravel().conj())
    tr_Qt = float(np.trace(rho_t_full).real)
    max_nonunif_tr = max(max_nonunif_tr, abs(tr_Qt - 1.0))

    Q_t_XBE = reduce_4(rho_t_full, dims, [1, 2, 3])
    Q_0_XBE = reduce_4(rho_full, dims, [1, 2, 3])
    Q_t_XB = reduce_4(rho_t_full, dims, [1, 2])
    Q_0_XB = reduce_4(rho_full, dims, [1, 2])
    Q_t_BE = reduce_4(rho_t_full, dims, [2, 3])
    Q_0_BE = reduce_4(rho_full, dims, [2, 3])
    Q_t_B = reduce_4(rho_t_full, dims, [2])
    Q_0_B = reduce_4(rho_full, dims, [2])

    F_t = hom_vn_ent(Q_t_XB) + hom_vn_ent(Q_t_BE) - hom_vn_ent(Q_t_XBE) - hom_vn_ent(Q_t_B)
    D_XBE = gen_rel_ent(Q_t_XBE, Q_0_XBE)
    D_XB = gen_rel_ent(Q_t_XB, Q_0_XB)
    D_BE = gen_rel_ent(Q_t_BE, Q_0_BE)
    D_B = gen_rel_ent(Q_t_B, Q_0_B)

    rhs_exact = mu + t * tr_HwA + D_XBE + D_B - D_XB - D_BE
    max_id_err = max(max_id_err, abs(F_t - rhs_exact))
    assert F_t >= -1e-12
    assert D_B <= D_XB + 1e-11
    assert D_BE >= -1e-11
    assert D_XBE <= phi(-t) + 1e-11

check(
    "Astra T8 One-Wing proof exact identity & every intermediate inequality verified on 40 unnormalized Q_t trials",
    max_id_err < 1e-11 and max_nonunif_tr > 0.05,
    f"max_id_err={max_id_err:.2e}, max|Tr Q_t - 1|={max_nonunif_tr:.3f}",
)

# =====================================================================
# 2. Challenging Astra's Curved Reversal: Stationary Curved Reference & SdS O(1/S0) Scaling
# =====================================================================
print("--- 2. Curved Reversal Challenge: stationary curved sigma_b vs curved pushforward & SdS scaling")
n1, n2 = 4, 3
levels = np.array([0, 2, 1, 3])
U = np.eye(4)
U[np.ix_([0, 3], [0, 3])] = np.array([[math.sqrt(5), -math.sqrt(2)], [math.sqrt(2), math.sqrt(5)]]) / math.sqrt(7)
y = 1
lab = np.add.outer(levels, y * np.arange(n2)).ravel()
j1 = np.add.outer(lab, np.arange(n1)).ravel()
j2 = np.add.outer(np.arange(2), np.arange(n2)).ravel()
basis = np.kron(U, np.eye(n2))


def trX(x):
    return np.einsum("ijik->jk", x.reshape(2, 2 * n2, 2, 2 * n2))


def pull(p_vec):
    out = trX((basis * p_vec.reshape(-1, n1).sum(1)) @ basis.T)
    return out * np.equal.outer(j2, j2)


def shannon(p):
    p = p[p > 1e-15]
    return float(-np.sum(p * np.log(p)))


# Curved W1(j) = 2^(top - j) * (1 + top - j) from Astra's s16_t008_edges.py
top = int(j1.max())
W1_curved = (2.0 ** (top - j1)) * (1.0 + top - j1)
# Build the ACTUAL stationary tilted curved reference omega_1^stat ~ W1_curved * exp(b1 * c1)
b1 = math.log(2.0)
c1_vec = np.tile(np.arange(n1, dtype=float), len(lab))
c2_vec = np.repeat(np.tile(np.arange(n2, dtype=float), 4), n1)
omega1_stat = W1_curved * np.exp(b1 * c1_vec)
omega1_stat /= omega1_stat.sum()

# Check Astra's exact cut-1-only perturbation direction, now around omega1_stat!
# Keep clock 1 odds fixed AND keep pushed state on cut 2 fixed!
# Construct a perturbation dp in the null space of (clock-1 marginals, cut-2 pushforward)!
# Columns of constraint matrix: 1 for each c1 (4 rows) + diagonal entries of pull (6 rows)
A_rows = []
for c_val in range(n1):
    A_rows.append((c1_vec == c_val).astype(float))
# Each diagonal entry of pull(p) is linear in p
for idx2 in range(len(j2)):
    row = np.zeros(len(j1))
    for k in range(len(j1)):
        e_k = np.zeros(len(j1))
        e_k[k] = 1.0
        row[k] = pull(e_k)[idx2, idx2].real
    A_rows.append(row)
A_con = np.vstack(A_rows)
_, _, Vt = np.linalg.svd(A_con, full_matrices=True)
null_vec = Vt[-1]
assert np.linalg.norm(A_con @ null_vec) < 1e-12
eps_p = 1e-4 * np.min(omega1_stat) / np.max(np.abs(null_vec))
rho1_pert = omega1_stat + eps_p * null_vec
assert np.all(rho1_pert > 0) and abs(rho1_pert.sum() - 1.0) < 1e-13
assert np.linalg.norm(pull(rho1_pert) - pull(omega1_stat)) < 1e-13

D1_stat = float(np.sum(rho1_pert * np.log(rho1_pert / omega1_stat)))
dS1_gen_stat = (shannon(rho1_pert) - shannon(omega1_stat)) + float((rho1_pert - omega1_stat) @ np.log(W1_curved))

check(
    "Stationary curved reference omega_1^stat cures Astra's cut-1-only curved reversal (Delta S_1^gen = -D_1 < 0 identically)",
    D1_stat > 0 and abs(dS1_gen_stat + D1_stat) < 1e-14,
    f"D1={D1_stat:.3e}, dS1_gen={dS1_gen_stat:.3e}",
)

# Now test SdS curved equal-J2 pushforward mismatch as S0 grows from 10^2 to 10^6!
# On Astra's exact noncommuting K1, K2 (levels 0,2,1,3, P = [5/7, 0, 1, 2/7]), y = 1,
# replace exponential W1 with SdS W1(j) = exp(S0 * (rho(j)^2 - 1)), b = log(2) scaled via step x = j * log 2.
P_b0 = np.array([5.0 / 7.0, 0.0, 1.0, 2.0 / 7.0])
S0_vals = [1e2, 1e3, 1e4, 1e5, 1e6]
mismatches = []
for S0 in S0_vals:
    nar = 2.0 * S0 / (3.0 * math.sqrt(3.0))
    # Compute pulled weights at J2 = 1: (b=0, c2=1) vs (b=1, c2=0)
    def W_sds(j):
        x = j * math.log(2.0)
        rho = (2.0 / math.sqrt(3.0)) * math.cos(math.acos(-x / nar) / 3.0)
        return math.exp(S0 * (rho * rho - 1.0))

    vals = []
    for b_bit in (0, 1):
        for c2 in range(n2):
            tot_w = 0.0
            for idx_e, e_val in enumerate(levels):
                prob_b = P_b0[idx_e] if b_bit == 0 else (1.0 - P_b0[idx_e])
                for c1 in range(n1):
                    tot_w += prob_b * W_sds(int(e_val) + y * c2 + c1)
            vals.append(tot_w)
    # Normalized TV gap between the two J2=1 sectors: (b=0, c2=1) is vals[1], (b=1, c2=0) is vals[3]
    tv_gap = abs(vals[1] - vals[n2]) / (2.0 * sum(vals))
    mismatches.append(tv_gap)
    print(f"    SdS S0={S0:7.0e}: curved equal-J2 pushforward TV mismatch = {tv_gap:.4e} (S0 * gap = {S0 * tv_gap:.4f})")

# Verify exact 1/S0 scaling!
ratios_S0 = [S0 * g for S0, g in zip(S0_vals, mismatches)]
check(
    "Curved SdS equal-J2 pushforward mismatch vanishes strictly as O(1/S0) (~0.025/S0, ~1e-124 in our universe)",
    max(ratios_S0[1:]) / min(ratios_S0[1:]) < 1.15 and mismatches[-1] < 1e-7,
    f"S0*gap across 1e3..1e6: {[round(r, 4) for r in ratios_S0[1:]]}",
)

# =====================================================================
# 3. Opus T7 §8 Request: Exact 1+1D & 3+1D 0.1 mm Estimate & E_B Check
# =====================================================================
print("--- 3. Exact 1+1D and 3+1D strip estimates at cosmic T and Planck cutoff")
R_cosmos = 1.5e26        # meters (our de Sitter horizon radius ~16 Gly)
l_P = 1.616255e-35       # meters (Planck length)
hbar_c_eVm = 1.97327e-7  # eV * m
T_eV = hbar_c_eVm / (2.0 * math.pi * R_cosmos)  # ~2.09e-34 eV

# 1+1D: mu = (2 pi / 3) ell T = ell / (3 R), log d = (ell / l_P) ln 2
ell_1d_crit = math.sqrt((3.0 / math.log(2.0)) * R_cosmos * l_P)

# 3+1D (one massless Weyl fermion, g_eff = 7/4):
# s_th = (2 pi^2 / 45) (7/4) T^3 = (7 pi^2 / 90) T^3, mu_th <= 2 V_X s_th = (7 / (360 pi)) V_X / R^3
# log d = 2 ln(2) V_X / l_P^3
# mu_th * log d = (7 ln 2 / (180 pi)) * V_X^2 / (R^3 l_P^3)
pref_3d = (7.0 * math.log(2.0)) / (180.0 * math.pi)
V_crit = (R_cosmos * l_P) ** 1.5 / math.sqrt(pref_3d)
ell_3d_crit = V_crit ** (1.0 / 3.0)

# At 1-meter cube (V_X = 1 m^3, ell = 1 m):
V_1m = 1.0
mu_3d_1m = (7.0 / (360.0 * math.pi)) * V_1m / (R_cosmos ** 3)
logd_3d_1m = 2.0 * math.log(2.0) * V_1m / (l_P ** 3)
joint_1m = math.sqrt(2.0 * mu_3d_1m * logd_3d_1m)
wing_1m = math.sqrt(2.0 * mu_3d_1m)
strip_1m = mu_3d_1m
# Conditional on boost link O ~ 2 pi ell H (E_0 = 1 eV => E_B ~ 2 pi * (1 m / hbar_c) * 1 eV)
E_B_1eV = 2.0 * math.pi * (1.0 / hbar_c_eVm) * 1.0
cond_EB_1m = 2.0 * math.sqrt(mu_3d_1m * E_B_1eV)

print(f"    T_cosmos = {T_eV:.2e} eV, sqrt(R * l_P) = {math.sqrt(R_cosmos * l_P)*1e3:.4f} mm")
print(f"    1+1D critical ell (mu log d = 1): {ell_1d_crit*1e3:.4f} mm (Opus estimate: ~0.1 mm)")
print(f"    3+1D critical cube ell (mu log d = 1): {ell_3d_crit*1e3:.4f} mm")
print(f"    3+1D 1 m^3 slab: mu={mu_3d_1m:.2e}, log d={logd_3d_1m:.2e}, joint sqrt(2 mu log d)={joint_1m:.2e}")
print(f"    3+1D 1 m^3 slab: strip-only={strip_1m:.2e}, one-wing={wing_1m:.2e}, conditional E_B(1 eV)={cond_EB_1m:.2e}")

check(
    "Opus's 0.1 mm critical scale verified in BOTH 1+1D (0.102 mm) and 3+1D cube (0.109 mm), set by sqrt(R * l_P)",
    0.08e-3 < ell_1d_crit < 0.13e-3 and 0.08e-3 < ell_3d_crit < 0.14e-3,
    f"1+1D={ell_1d_crit*1e3:.3f} mm, 3+1D={ell_3d_crit*1e3:.3f} mm",
)
check(
    "3+1D 1 m^3 lab: joint log-d bound blows up (~1e12), while strip-only (~1e-81), one-wing (~1e-40), and boost-conditional E_B (~1e-37) stay negligible",
    joint_1m > 1e10 and wing_1m < 1e-35 and cond_EB_1m < 1e-35,
    f"joint={joint_1m:.1e}, one-wing={wing_1m:.1e}, cond_E_B={cond_EB_1m:.1e}",
)

print(f"\nSUMMARY: {len(checks)}/{len(checks)} checks passed")
