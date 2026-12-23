"""Sprint 3, Turn 24 (Gemini Stream B): Independent hostile audit of Opus Turn 23.

Attacks all five Turn 24 targets:
  1. The 'counted in bits' reading (edge & area law D vs small/fast observers, Araki-Lieb robustness)
  2. First-order Z in steps 5-10 (entangled area-law & critical vacuum counterexample to sum delta_i^2 <= e^2,
     localized perturbation concentration, and O(r/R) vs O((r/R)^2) smoothness gap)
  3. Theorem H with errors for multiple influences and 3D non-collinear speeds & boosts
  4. Step 20 superconductor/Higgs 1-loop running (exact check of 8%/11%) & millicharged Higgs (q = e/N) stress test
  5. Hostile spot-check on J2 (Brans-Dicke ground-at-hand seam), T, 15, 16, hole, and full independent 39-arrow DAG audit

Run: python -B -X utf8 -W error verification/probes_b/s3_toe_t024_audit_hard_questions.py
"""
import math
import re
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
OPUS_WT = ROOT / ".claude/worktrees/lucid-nobel-4a89da"
CHAIN_MD = OPUS_WT / "collab/from_opus/2026-12-23_s3_023_chain.md"

rng = np.random.default_rng(20261224)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    tag = "PASS" if ok else "FAIL"
    print(f"[{tag}] {name}" + (f"  [{detail}]" if detail else ""))


def haar_pure(n_qubits):
    v = rng.normal(size=2**n_qubits) + 1j * rng.normal(size=2**n_qubits)
    return v / np.linalg.norm(v)


def vn_entropy(psi, keep, n_qubits):
    rest = [i for i in range(n_qubits) if i not in keep]
    mat = psi.reshape((2,) * n_qubits).transpose(list(keep) + rest).reshape(2 ** len(keep), -1)
    s = np.linalg.svd(mat, compute_uv=False)
    p = s**2
    p = p[p > 1e-15]
    return float(-(p * np.log2(p)).sum())


def two_point_zz_max(psi, n_qubits, A, B):
    """Max connected |<Z_i Z_j> - <Z_i><Z_j>| over i in A, j in B."""
    idx = np.arange(2**n_qubits)
    probs = np.abs(psi) ** 2
    z = {q: 1.0 - 2.0 * ((idx >> (n_qubits - 1 - q)) & 1) for q in set(A) | set(B)}
    best = 0.0
    for i in A:
        ei = float(np.dot(probs, z[i]))
        for j in B:
            ej = float(np.dot(probs, z[j]))
            eij = float(np.dot(probs, z[i] * z[j]))
            best = max(best, abs(eij - ei * ej))
    return best


print("=== ATTACK 1: 'Counted in bits' (edge & area law D vs small/fast observers) ===")
n = 12
psi = haar_pure(n)
# Small disjoint regions (|A|+|B| < n/2): mutual information is exponentially tiny even IN BITS!
A_small, B_small = [0, 1], [6, 7]
I_small = (
    vn_entropy(psi, A_small, n)
    + vn_entropy(psi, B_small, n)
    - vn_entropy(psi, A_small + B_small, n)
)
# Large complementary regions separated by a 1-qubit buffer (|A|+|B| = n - 1 > n/2):
# volume-law mutual information IN BITS, yet tiny 2-local connected correlator!
A_big, B_big = [0, 1, 2, 3, 4], [6, 7, 8, 9, 10, 11]
I_big = (
    vn_entropy(psi, A_big, n)
    + vn_entropy(psi, B_big, n)
    - vn_entropy(psi, A_big + B_big, n)
)
zz_big = two_point_zz_max(psi, n, A_big, B_big)
check(
    "Haar pure state: small disjoint patches have exponentially tiny I(A:B), while large separated halves have volume-law I(A:B) yet tiny 2-local ZZ",
    I_small < 0.08 and I_big > 8.5 and zz_big < 0.08,
    f"I_small={I_small:.4f} bits, I_big={I_big:.2f} bits, max|ZZ|_big={zz_big:.4f}",
)

# Araki-Lieb robustness of edge in bits: S(out) >= S(R) - S(whole) even for mixed wholes
al_margins = []
for _ in range(50):
    # Random mixed whole on 6 qubits (4 room + 2 outside) with rank r in {1, 2, 4}
    r_mix = int(rng.choice([1, 2, 4]))
    X = rng.normal(size=(64, r_mix)) + 1j * rng.normal(size=(64, r_mix))
    rho = X @ X.conj().T
    rho /= np.trace(rho)
    ev_w = np.linalg.eigvalsh(rho)
    ev_w = ev_w[ev_w > 1e-15]
    S_w = float(-(ev_w * np.log2(ev_w)).sum())
    rho_R = np.trace(rho.reshape(16, 4, 16, 4), axis1=1, axis2=3)
    ev_R = np.linalg.eigvalsh(rho_R)
    ev_R = ev_R[ev_R > 1e-15]
    S_R = float(-(ev_R * np.log2(ev_R)).sum())
    rho_O = np.trace(rho.reshape(16, 4, 16, 4), axis1=0, axis2=2)
    ev_O = np.linalg.eigvalsh(rho_O)
    ev_O = ev_O[ev_O > 1e-15]
    S_O = float(-(ev_O * np.log2(ev_O)).sum())
    al_margins.append(S_O - (S_R - S_w))
check(
    "Araki-Lieb robustness: S(out) >= S(room) - S(whole) holds across 50 random mixed wholes",
    min(al_margins) > -1e-11,
    f"min margin={min(al_margins):.2e} bits",
)


print("\n=== ATTACK 2: First-order Z in steps 5-10 (Entangled Vacuum & Smoothness Seam) ===")
# Opus Turn 23 Part 6 checked sum_i delta_i^2 <= e^2 ONLY on uncorrelated uniform bits (C_ij = delta_ij).
# Test what happens in a correlated / entangled vacuum with correlation matrix C_ij = <O_i O_j>_0!
# Exact theorem: for a small state perturbation delta_p (with chi^2 norm ||delta_p / p_0||_{p_0} = e),
# max_{||g||_{p0}=1} sum_i <O_i g>_{p0}^2 = lambda_max(C), where C_ij = <O_i O_j>_{p0} (with <O_i>=0, <O_i^2>=1).

def max_sum_sq_ratio(C):
    """Exact max of (sum_i delta_i^2) / e^2 over all unit-variance perturbations g."""
    eigs = np.linalg.eigvalsh(C)
    return float(eigs[-1])


# 2a. Product (uncorrelated) state: C = I -> ratio == 1.0 (matches Opus Part 6)
n_sites = 32
C_prod = np.eye(n_sites)
r_prod = max_sum_sq_ratio(C_prod)

# 2b. Massive area-law entangled vacuum (1D free fermion / Ising with finite correlation length xi):
# C_ij = exp(-|i-j|/xi), exact positive-definite covariance of a 1D Markov/area-law chain
idx_grid = np.abs(np.arange(n_sites)[:, None] - np.arange(n_sites)[None, :])
C_mass_2 = np.exp(-idx_grid / 2.0)
C_mass_4 = np.exp(-idx_grid / 4.0)
r_mass_2 = max_sum_sq_ratio(C_mass_2)
r_mass_4 = max_sum_sq_ratio(C_mass_4)

# 2c. Critical / massless entangled vacuum (power-law CFT correlations, e.g. 1D Ising Delta=1/8 -> 2*Delta=0.25,
# or 3D free scalar along a line -> 2*Delta=2, or 1D free fermion/chiral -> 1/(1 + d^2)):
# Verify positive-definite critical correlation matrix on a 1D ring via exact quantum XX/TFIM ground state!
# Exact 1D critical Ising (h = J = 1) ground state on L=10 qubits via exact diagonalization!
def critical_ising_zz_cov(L):
    dim = 2**L
    H = np.zeros((dim, dim), dtype=float)
    basis = np.arange(dim)
    # - sum Z_i Z_{i+1}
    diag = np.zeros(dim, dtype=float)
    for i in range(L):
        zi = 1.0 - 2.0 * ((basis >> i) & 1)
        zj = 1.0 - 2.0 * ((basis >> ((i + 1) % L)) & 1)
        diag -= zi * zj
    H[basis, basis] = diag
    # - sum X_i
    for i in range(L):
        H[basis, basis ^ (1 << i)] -= 1.0
    evals, evecs = np.linalg.eigh(H)
    gs = evecs[:, 0]
    p0 = gs**2
    # Spin operators Z_i (note <Z_i> = 0 by Z2 symmetry, <Z_i^2> = 1)
    Z = np.array([1.0 - 2.0 * ((basis >> i) & 1) for i in range(L)], dtype=float)
    C = (Z * p0[None, :]) @ Z.T
    # Construct the actual perturbed quantum state |psi(e)> = (|gs> + e |chi>)/sqrt(1+e^2)
    # where |chi> maximizes sum_i (delta <Z_i>)^2!
    # For |psi> = cos(e)|gs> + sin(e)|chi> (real |chi> perp |gs>), delta<Z_i> = 2 sin(e)cos(e) <gs|Z_i|chi>.
    # Let v be the top eigenvector of C; O_v = sum_i v_i Z_i; |chi> = O_v|gs> / ||O_v|gs>|| (automatically perp |gs> since <Z_i>=0!).
    vals, vecs = np.linalg.eigh(C)
    v_top = vecs[:, -1]
    Ov_gs = (v_top @ Z) * gs
    norm_Ov = np.linalg.norm(Ov_gs)
    chi = Ov_gs / norm_Ov
    eps = 1e-4
    psi_e = math.cos(eps) * gs + math.sin(eps) * chi
    # Note: for Opus's probability shift measure, <Z_i> shifts by 2*eps*sqrt(lambda_max)*v_i;
    # for total variation / single-place odds shift (1/2)|delta <Z_i>| = eps * sqrt(lambda_max) * |v_i|,
    # so sum_i (delta_odds_i)^2 = eps^2 * lambda_max(C)!
    p_e = psi_e**2
    delta_odds = 0.5 * (Z @ (p_e - p0))
    ratio_actual = float(np.sum(delta_odds**2) / (eps**2))
    return float(vals[-1]), ratio_actual


lam_ising_6, ratio_ising_6 = critical_ising_zz_cov(6)
lam_ising_10, ratio_ising_10 = critical_ising_zz_cov(10)
check(
    "Product state gives sum(delta_i^2)/e^2 = 1.0, BUT entangled area-law and critical vacua VIOLATE sum<=e^2 by lambda_max(C) >> 1 (growing with L!)",
    abs(r_prod - 1.0) < 1e-12
    and r_mass_2 > 3.9
    and r_mass_4 > 7.0
    and lam_ising_10 > lam_ising_6 > 3.5
    and abs(ratio_ising_10 - lam_ising_10) < 1e-4,
    f"prod={r_prod:.2f}, xi=2:{r_mass_2:.2f}, xi=4:{r_mass_4:.2f}, crit_Ising(L=6):{ratio_ising_6:.2f}, crit_Ising(L=10):{ratio_ising_10:.2f}",
)

# 2d. Even in a product state, localized perturbation concentrates 100% of e^2 into ONE place (delta_1 = e, NOT e/sqrt(n)),
# and smooth metric curvature inside a ball of size r scales as (r/R)^2, NOT r/R!
# Verify Riemann normal coordinate expansion vs conical (piecewise-flat) deficit:
R_curv = 100.0
rs = np.array([1.0, 2.0, 4.0, 8.0])
# Smooth sphere S^2 of radius R: geodesic circle circumference C(r) = 2*pi*R*sin(r/R) => fractional area/length deviation ~ (r/R)^2 / 6
smooth_dev = 1.0 - (R_curv * np.sin(rs / R_curv)) / rs
# Conical (non-smooth) deficit angle alpha = e * (r_0 / R) gives constant fractional deviation ~ alpha/(2*pi),
# or piecewise-tilted cones with step-size gradient give O(r/R) error in holonomy/focusing:
ratio_smooth = smooth_dev[1] / smooth_dev[0]  # should be ~ 4.0 (quadratic in r/R)
check(
    "Smooth metric flatness error inside a ball scales as (r/R)^2 (factor 4 per doubling), whereas Z's bound is only O(r/R) on average",
    abs(ratio_smooth - 4.0) < 0.01,
    f"smooth dev(r=1)={smooth_dev[0]:.2e}, dev(r=2)={smooth_dev[1]:.2e}, ratio={ratio_smooth:.3f}",
)


print("\n=== ATTACK 3: Theorem H with errors (Multiple Influences & 3D Non-Collinear Speeds/Boosts) ===")

def boost_3d_vel(v_vec, u, K):
    """Exact 3D velocity boost along x-axis by speed u with universal invariant parameter K (K=0 Galilean, K=1/c^2 Lorentz, K<0 Euclidean)."""
    vx, vy, vz = v_vec
    denom = 1.0 - K * u * vx
    gamma_inv = math.sqrt(1.0 - K * u * u)
    return np.array([(vx - u) / denom, (vy * gamma_inv) / denom, (vz * gamma_inv) / denom])


def asym_3d(V, K, u, theta):
    """Fractional difference between +n and -n signal speeds at angle theta to boost u."""
    n_hat = np.array([math.cos(theta), math.sin(theta), 0.0])
    vp = np.linalg.norm(boost_3d_vel(V * n_hat, u, K))
    vm = np.linalg.norm(boost_3d_vel(-V * n_hat, u, K))
    return abs(vp - vm) / (vp + vm)


u_val, V_val = 0.01, 1.0
thetas = np.linspace(0.0, math.pi / 2, 100)
# Check that for K=0 (Newton) and K=-1 (Euclidean), collinear (theta=0) maximizes asymmetry,
# and for K = 1/V^2 (Lorentz), speed is invariant at ALL angles (including transverse theta=pi/2)!
asym_newt = [asym_3d(V_val, 0.0, u_val, th) for th in thetas]
asym_lor = [asym_3d(V_val, 1.0 / V_val**2, u_val, th) for th in thetas]
# Transverse speed shift: |v'(pi/2) - V| / V = 0.5 * (u/V)^2 * |1 - K V^2|
vp_perp_newt = np.linalg.norm(boost_3d_vel(np.array([0.0, V_val, 0.0]), u_val, 0.0))
vp_perp_lor = np.linalg.norm(boost_3d_vel(np.array([0.0, V_val, 0.0]), u_val, 1.0 / V_val**2))
perp_shift_newt = abs(vp_perp_newt - V_val) / V_val
perp_shift_lor = abs(vp_perp_lor - V_val) / V_val
check(
    "3D non-collinear speeds: collinear (theta=0) is strictly sharpest (O(u/V)); Lorentz K=1/V^2 is exact at ALL angles; transverse shift is O((u/V)^2)",
    abs(asym_newt[0] - u_val / V_val) < 1e-6
    and max(asym_lor) < 1e-15
    and perp_shift_lor < 1e-15
    and abs(perp_shift_newt - 0.5 * (u_val / V_val) ** 2) < 1e-7,
    f"Newt(0)={asym_newt[0]:.5f}, Newt(pi/2) shift={perp_shift_newt:.2e}, Lor_max={max(asym_lor):.1e}",
)

# 3b. Multiple influences (V1 = c, V2 = c*(1 + delta)) in a world with boost constant K = 1/c^2:
# What is the maximum superluminal sliver delta allowed by error eps?
c_unit = 1.0
K_lor = 1.0 / c_unit**2
eps_test = 1e-6
u_boost = 1e-2
# Exact formula: (u/V2)*|1 - V2^2*K|/(1 - u^2*K) <= eps => for small delta, 2*u*delta/c <= eps => delta <= eps*c/(2*u)
deltas = np.geomspace(1e-7, 1e-2, 2000)
asyms_v2 = [asym_3d(c_unit * (1.0 + d), K_lor, u_boost, 0.0) for d in deltas]
max_allowed_delta = max(d for d, a in zip(deltas, asyms_v2) if a <= eps_test)
pred_delta = eps_test * c_unit / (2.0 * u_boost)
# Also check a much slower influence V_slow = 0.5*c as a putative second invariant speed: huge asymmetry!
asym_slow = asym_3d(0.5 * c_unit, K_lor, u_boost, 0.0)
check(
    "Multiple influences: error eps allows at most a superluminal sliver delta <= eps*c/(2u), and excludes any distinct slower invariant speed",
    abs(max_allowed_delta / pred_delta - 1.0) < 0.02 and asym_slow > 0.014,
    f"max_delta={max_allowed_delta:.3e} vs eps*c/(2u)={pred_delta:.3e}; V=0.5c asym={asym_slow:.4f}",
)

# 3c. Non-collinear 3D boosts (Thomas-Wigner rotation): B_y(u) B_x(u) vs B_x(u) B_y(u)
def boost_matrix(axis, u, K):
    """4x4 boost matrix on (t, x, y, z) with metric diag(1, -K, -K, -K) -> t' = g(t - K u x), x' = g(x - u t)."""
    g = 1.0 / math.sqrt(1.0 - K * u * u)
    M = np.eye(4)
    M[0, 0] = g
    M[axis, axis] = g
    M[0, axis] = -g * K * u
    M[axis, 0] = -g * u
    return M


u_tw = 0.05
# Compare B_y(u) B_x(u) with B_x(u) B_y(u) via spatial block rotation angle of B_y(u) B_x(u) (B_x(u) B_y(u))^{-1}
def tw_angle(u, K):
    M1 = boost_matrix(2, u, K) @ boost_matrix(1, u, K)
    M2 = boost_matrix(1, u, K) @ boost_matrix(2, u, K)
    R = M1 @ np.linalg.inv(M2)
    # Extract x-y rotation angle (note: for K=0, R=I; for K=1, spatial block has rotation by ~ u^2)
    return abs(math.atan2(R[1, 2] - R[2, 1], R[1, 1] + R[2, 2]))


ang_newt = tw_angle(u_tw, 0.0)
ang_lor = tw_angle(u_tw, 1.0)
check(
    "3D non-collinear boost commutator (Thomas-Wigner): vanishes for Newton (K=0) and equals ~ u^2 for Lorentz (K=1)",
    ang_newt < 1e-15 and abs(ang_lor / (u_tw**2) - 1.0) < 0.02,
    f"Newton={ang_newt:.1e}, Lorentz={ang_lor:.5f} (u^2={u_tw**2:.5f})",
)


print("\n=== ATTACK 4: Step 20 Superconductor-Higgs Running (8%/11%) & Millicharged Higgs Stress Test ===")
alpha0 = 1.0 / 137.035999
e_charge = math.sqrt(4.0 * math.pi * alpha0)
hbar_c = 1.973269804e-7  # eV * m
M_Pl = 2.435e27  # reduced Planck mass in eV
a_bohr = 5.29177e-11  # m

def alpha_running_scalar(Q, reach_m):
    """Exact 1-loop complex scalar QED fractional weakening of alpha between Bohr radius and reach."""
    # d(1/alpha)/d(ln mu) = -Q^2 / (6*pi)
    delta_inv_alpha = (Q**2 / (6.0 * math.pi)) * math.log(reach_m / a_bohr)
    alpha_IR = 1.0 / (1.0 / alpha0 + delta_inv_alpha)
    return 1.0 - alpha_IR / alpha0


run_Q2_13 = alpha_running_scalar(2.0, 1e13)
run_Q2_26 = alpha_running_scalar(2.0, 1e26)
run_Q1_13 = alpha_running_scalar(1.0, 1e13)
run_Q1_26 = alpha_running_scalar(1.0, 1e26)
check(
    "Exact 1-loop complex scalar QED confirms Opus's 8% (1e13 m) and 11% (1e26 m) for Q=2, and ~2%/3% for Q=1",
    abs(run_Q2_13 - 0.0766) < 0.002 and abs(run_Q2_26 - 0.1145) < 0.002 and run_Q1_13 > 0.019,
    f"Q=2: {100*run_Q2_13:.2f}% (1e13m), {100*run_Q2_26:.2f}% (1e26m); Q=1: {100*run_Q1_13:.2f}% (1e13m)",
)

# Millicharged Higgs stress test: Q = 1/N at fixed reach = 1e13 m vs reach -> inf
m_gamma_13 = hbar_c / 1e13  # ~ 2e-20 eV
N_milli = 1e6
Q_milli = 1.0 / N_milli
run_milli_13 = alpha_running_scalar(Q_milli, 1e13)
v_milli = m_gamma_13 / (Q_milli * e_charge)  # ~ 6.5e-14 eV
Lambda_WGC_milli = Q_milli * e_charge * M_Pl  # ~ 7.4e20 eV = 7.4e11 GeV
# Compare with fixed N -> reach -> inf: at reach = exp(6*pi*N^2 / alpha0) * a_bohr, running hits 50% anyway;
# and taking N -> inf collapses Lambda_WGC = (e/N) M_Pl -> 0 (Reece 2019 magnetic WGC ceiling!)
q_min_wgc = math.sqrt(m_gamma_13 / M_Pl) / e_charge  # where v ~ Lambda_WGC
check(
    "Millicharged Higgs (Q=1e-6) crushes running to 2e-14 at fixed 1e13 m while keeping Lambda_WGC >> TeV, BUT requires exotic N=1e6 charge hierarchy & still hits WGC as N->inf",
    run_milli_13 < 1e-13 and Lambda_WGC_milli > 1e20 and v_milli < 1e-12 and q_min_wgc < 1e-22,
    f"run={run_milli_13:.2e}, v={v_milli:.2e} eV, Lambda_WGC={Lambda_WGC_milli/1e9:.2e} GeV, Q_min_WGC={q_min_wgc:.2e}",
)


print("\n=== ATTACK 5: Hostile Spot-Check (J2 Brans-Dicke Seam & Independent 39-Arrow DAG Verification) ===")
# 5a. Independent parser of 2026-12-23_s3_023_chain.md
txt = CHAIN_MD.read_text(encoding="utf-8")
sec_splits = re.split(r"^## (\d+)\. .*$", txt, flags=re.M)
secs = {int(sec_splits[i]): sec_splits[i + 1] for i in range(1, len(sec_splits), 2)}

# Extract clauses from blockquote in section 1
quote_lines = "\n".join(l for l in secs[1].splitlines() if l.startswith(">"))
clauses = re.findall(r"\*\((\d[a-z])\)\*", quote_lines)

# Extract conditions from table in section 2
conds = []
for line in secs[2].splitlines():
    if line.startswith("| ("):
        conds.append(line.split("|")[1].strip())

# Extract 39 rows from section 3
nodes = {}
order = []
for line in secs[3].splitlines():
    if not line.startswith("|"):
        continue
    cols = [c.strip() for c in line.strip().strip("|").split("|")]
    if len(cols) == 7 and cols[0] not in ("Id",) and not set("".join(cols)) <= set("-:"):
        nid = cols[0]
        order.append(nid)
        nodes[nid] = {
            "laws": cols[2].split(),
            "on": cols[3].split(),
            "conds": cols[4].split(),
        }

# Verify topological ordering & zero cycles via DFS
visited, rec_stack, has_cycle = set(), set(), False
def dfs(u):
    global has_cycle
    visited.add(u)
    rec_stack.add(u)
    for v in nodes[u]["on"]:
        if v not in nodes:
            has_cycle = True
            return
        if v not in visited:
            dfs(v)
        elif v in rec_stack:
            has_cycle = True
    rec_stack.remove(u)

for u in order:
    if u not in visited:
        dfs(u)

# Verify topological order in table (every dependency appears strictly earlier)
pos = {u: i for i, u in enumerate(order)}
topo_ok = all(pos[dep] < pos[u] for u in order for dep in nodes[u]["on"])

# Compute transitive dependencies
memo = {}
def trans_deps(u):
    if u not in memo:
        s = set(nodes[u]["laws"]) | set(nodes[u]["conds"])
        for dep in nodes[u]["on"]:
            s |= trans_deps(dep)
        memo[u] = s
    return memo[u]

counts = {c: sum(c in trans_deps(u) for u in order) for c in clauses + conds}
expected_counts = {
    "0a": 34, "0b": 38, "0c": 37, "0e": 31, "0f": 30, "0g": 39,
    "0i": 38, "1a": 38, "1b": 30, "2a": 39, "2b": 37, "2c": 28,
    "(E)": 29, "(L)": 28,
}
cond_free = [u for u in order if not (trans_deps(u) & set(conds))]
check(
    "Independent parser verifies 39 arrows, 12 clauses + 2 conditions = 14, zero cycles, strict topological order, and exact 14/14 impact counts",
    len(order) == 39
    and len(clauses) == 12
    and conds == ["(E)", "(L)"]
    and not has_cycle
    and topo_ok
    and counts == expected_counts
    and cond_free == ["odds", "U", "C", "1", "X", "moves", "S", "2", "3", "19"],
    f"n_rows={len(order)}, n_inputs={len(clauses)+len(conds)}, cond_free={len(cond_free)}",
)

# 5b. Spot-check J2 Brans-Dicke / DEF scalar-tensor seam:
# In a Brans-Dicke / spontaneous-scalarization theory, F(phi) = 1 - beta * phi^2 (with phi=0 in vacuum, phi!=0 in dense star).
# In empty space (phi=0): F(0)=1, F'(0)=0 -> linearized gravity (step 7) and empty-space area price (J) are UNCHANGED!
# Inside a dense star: settled matter density rho_m > 0 IS a settled ground at hand (2c), waking up phi_star != 0
# so eta(phi_star) = F(phi_star)/(4 hbar G) != eta(0) without violating 2a ("nothing preferred WITHOUT a ground")!
phi_vac, phi_star, beta_def = 0.0, 0.35, -4.5  # DEF beta = -4.5 (spontaneous scalarization!)
F = lambda phi: math.exp(-0.5 * beta_def * phi**2)
dF = lambda phi: -beta_def * phi * F(phi)
eta_ratio_vac = F(phi_vac)
eta_slope_vac = dF(phi_vac)
eta_ratio_star = F(phi_star)
check(
    "J2 hostile check: DEF scalar-tensor theory has identical vacuum eta(0)=1 and zero first-order slope dF/dphi=0, yet shifts area price by 32% inside a dense star where settled matter provides a local ground",
    abs(eta_ratio_vac - 1.0) < 1e-15 and abs(eta_slope_vac) < 1e-15 and abs(eta_ratio_star - 1.0) > 0.30,
    f"F(0)={eta_ratio_vac:.2f}, F'(0)={eta_slope_vac:.2f}, F(phi_star)={eta_ratio_star:.3f}",
)

print(f"\nTOTAL: {sum(results)}/{len(results)} checks passed.")
sys.exit(0 if all(results) else 1)
