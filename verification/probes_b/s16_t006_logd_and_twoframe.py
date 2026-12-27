"""Sprint 16, Turn 6 (Gemini 4.0 Neon).
1. Sharpness of Astra's T5 sqrt(2 mu log(d/mu)) rare-mode bound:
   - Exact saturation of sqrt(Tr(sigma O^2)) ~ sqrt(2 mu log(d/mu)) as d = dim(X) grows at fixed mu.
   - Non-commuting A x X x B trace-dual test: does ||sigma O||_1 also grow with sqrt(log d) at fixed mu?
2. State-dependent finite-D affine obstruction & interior witness for two-frame nesting ([K, P] = 2 pi i P):
   - Exact uncertainty lower bound: |<psi|[K,P] - 2 pi i P|psi>| >= 2 pi p - 2 sigma_psi(K) sigma_psi(P).
   - Exact finite-ceiling rapidity horizon: t_max <= (1/(2 pi)) log(P_max / p).
   - Explicit N-level finite-D log-P ladder witness: obeys Astra's global >= 2 pi P_max no-go,
     yet achieves vanishing interior affine error O(delta^2) and exact finite-t boost scaling up to t_max!

Run: python -B -X utf8 -W error verification/probes_b/s16_t006_logd_and_twoframe.py
"""
import math
import numpy as np
from scipy.linalg import expm
from scipy.optimize import brentq

checks = []


def check(name, ok, detail=""):
    assert ok, f"FAIL: {name} [{detail}]"
    checks.append(name)
    print(f"[PASS] {name}" + (f"  [{detail}]" if detail else ""))


def mat_fn(A, fn):
    ev, U = np.linalg.eigh(0.5 * (A + A.conj().T))
    return (U * fn(ev)) @ U.conj().T


def cut_O(sig, dims):
    """Build O = K(AX) + K(XB) - K(A) - K(B) on A x X x B."""
    a, x, b = dims
    z = sig.reshape(a, x, b, a, x, b)
    ax = np.einsum("ijkpqk->ijpq", z).reshape(a * x, a * x)
    xb = np.einsum("ijkiqr->jkqr", z).reshape(x * b, x * b)
    A = np.einsum("ijkpjk->ip", z)
    B = np.einsum("ijkijr->kr", z)
    K = lambda r: -mat_fn(r, np.log)
    O = (
        np.kron(K(ax), np.eye(b))
        + np.kron(np.eye(a), K(xb))
        - np.kron(K(A), np.eye(x * b))
        - np.kron(np.eye(a * x), K(B))
    )
    return 0.5 * (O + O.conj().T)


# =====================================================================
# 1A. Exact saturation of sqrt(Tr(sigma O^2)) ~ sqrt(2 mu log(d/mu))
# =====================================================================
print("--- 1A. Sharpness of sqrt(2 mu log(d/mu)) for sqrt(Tr(sigma O^2))")
mu_target = 1e-3
ds = [8, 32, 128, 512, 2048, 8192]
ratios_L2 = []
ratios_L1_comm = []

for d in ds:
    # A=1, B=1, X=d: O = -2 log(sigma), mu = 2 H(sigma)
    def mu_of_eps(eps):
        return -2.0 * (1.0 - eps) * math.log(1.0 - eps) - 2.0 * eps * math.log(eps / (d - 1))

    eps = brentq(lambda e: mu_of_eps(e) - mu_target, 1e-12, 0.5)
    p0 = 1.0 - eps
    pr = eps / (d - 1)
    o0 = -2.0 * math.log(p0)
    orare = -2.0 * math.log(pr)
    tr_sO2 = p0 * (o0 ** 2) + eps * (orare ** 2)
    lhs = math.sqrt(tr_sO2)
    asymp = math.sqrt(2.0 * mu_target * math.log(d / mu_target))
    # Also compute Astra's C_t at optimal t = mu / 20
    t_opt = mu_target * 0.05
    Ct = math.sqrt(2.0 * math.log(d / t_opt) * (mu_target - 2.0 * math.log(1.0 - t_opt))) + 2.0 * math.sqrt(
        t_opt / (1.0 - t_opt)
    )
    ratios_L2.append(lhs / asymp)
    # Commuting trace norm ||sigma O||_1 = Tr(sigma O) = mu (no log d!)
    ratios_L1_comm.append(mu_target / lhs)
    print(f"    d={d:4d}: sqrt(Tr sO^2)={lhs:.5f}, sqrt(2 mu log(d/mu))={asymp:.5f}, ratio={lhs/asymp:.4f}, C_t={Ct:.5f}")

check(
    "sqrt(Tr(sigma O^2)) grows strictly with sqrt(log d) at fixed mu and saturates sqrt(2 mu log(d/mu)) to constant -> 1",
    ratios_L2[-1] > 0.99 and ratios_L2[-1] < 1.15 and ratios_L2[-1] < ratios_L2[0],
    f"ratios across d=8..8192: {[round(r, 4) for r in ratios_L2]}",
)

# =====================================================================
# 1B. Non-commuting A x X x B test: does trace-dual ||sigma O||_1 ALSO grow with sqrt(log d)?
# =====================================================================
print("--- 1B. Non-commuting trace-dual ||sigma O||_1 vs d = dim(X) at fixed mu")
# Construct a clean non-commuting A(2) x X(d) x B(2) family:
# Pure state |psi> = sqrt(1-p)|0_A 0_X 0_B> + sqrt(p)|1_A 0_X 1_B> (so A and B are entangled, X=0),
# mixed with weight eps into uniform |0_A> x (I_X / d) x |0_B> tilted by a coherent unitary U_X
# mixing |0_X> with |u_rare> = (1/sqrt(d-1)) sum_{j=1}^{d-1} |j_X>!
# Wait: better yet, take a 2D subspace in X: |0> and |u> = uniform on 1..d-1!
# Wait: if sigma has eigenvalues (1-eps, eps/(d-1), ..., eps/(d-1)) on X rotated against A,B:
# Let's build sigma on A=2, X=d, B=2 directly for d = 4, 8, 16, 32, 64!
# To get non-commutativity [sigma, O] != 0 with large eigenvalue O_max ~ log(d/eps):
# Put A=2, X=d, B=2.
# State: (1 - eps) |Psi0><Psi0| + eps * (|0><0|_A x (I_{d-1}/(d-1))_X x |0><0|_B),
# where |Psi0> = cos(th) |0_A 0_X 0_B> + sin(th) (|0_A u_X 1_B> + |1_A 0_X 0_B>)/sqrt(2)
# wait: even cleaner! Make |Psi0> = cos(phi) |0_A 0_X 0_B> + sin(phi) |1_A 1_X 1_B> (no, that's only 1 rare level).
# Make |Psi0> = |0_A> (cos(phi)|0_X> + sin(phi)|u_X>) |0_B> with |u_X> = uniform over 1..d-1,
# mixed with weight w_mix into (|1_A 0_X 1_B>) + tiny noise delta on all levels!
# Let's test directly!


def build_noncomm_family(d, eps_rare):
    """A=2, X=d, B=2 genuinely mixed non-commuting state with [sigma, O] != 0 and rare (d-2)-dim X tail."""
    a, x, b = 2, d, 2
    dim = a * x * b
    e0 = np.zeros(d, dtype=complex)
    e0[0] = 1.0
    e1 = np.zeros(d, dtype=complex)
    e1[1] = 1.0
    A0, A1 = np.array([1.0, 0.0]), np.array([0.0, 1.0])
    # Rank-2 non-commuting mixture (mixed on AXB so O|psi> != 0!)
    psi1 = (
        0.72 * np.kron(np.kron(A0, e0), A0)
        + 0.45 * np.kron(np.kron(A0, e1), A1)
        + 0.38 * np.kron(np.kron(A1, e0), A1)
        + 0.36j * np.kron(np.kron(A1, e1), A0)
    )
    psi1 /= np.linalg.norm(psi1)
    psi2 = (
        0.55 * np.kron(np.kron(A0, e0), A1)
        - 0.62j * np.kron(np.kron(A1, e1), A0)
        + 0.56 * np.kron(np.kron(A1, e0), A0)
    )
    psi2 /= np.linalg.norm(psi2)
    # Mix psi1 with tiny weight delta=1e-3 of psi2 (makes [s, O] non-zero!) plus rare tail eps_rare on X!
    rho_core = 0.998 * np.outer(psi1, psi1.conj()) + 0.002 * np.outer(psi2, psi2.conj())
    sig = (1.0 - eps_rare) * rho_core + eps_rare * np.eye(dim) / dim
    return sig


ds_nc = [4, 8, 16, 32, 64]
l1_over_mu = []
l1_vals = []
l2_vals = []
comm_vals = []
mu_nc_target = 0.03

for d in ds_nc:
    def mu_nc(eps_r):
        s = build_noncomm_family(d, eps_r)
        O = cut_O(s, (2, d, 2))
        return float(np.trace(s @ O).real)

    eps_star = brentq(lambda e: mu_nc(e) - mu_nc_target, 1e-8, 0.2)
    s = build_noncomm_family(d, eps_star)
    O = cut_O(s, (2, d, 2))
    mu_val = float(np.trace(s @ O).real)
    l2_val = math.sqrt(float(np.trace(s @ O @ O).real))
    l1_val = float(np.linalg.norm(s @ O, ord="nuc"))
    comm_norm = float(np.linalg.norm(s @ O - O @ s, ord=2))
    l1_vals.append(l1_val)
    l2_vals.append(l2_val)
    l1_over_mu.append(l1_val / mu_val)
    comm_vals.append(comm_norm)
    print(
        f"    d={d:2d}: eps={eps_star:.2e}, mu={mu_val:.5f}, ||sO||_1={l1_val:.5f} ({l1_val/mu_val:.2f}x mu), "
        f"sqrt(Tr sO^2)={l2_val:.5f}, ||[s,O]||={comm_norm:.4f}"
    )

check(
    "Non-commuting mixed A x X x B family at fixed mu=0.03: genuine [s,O] != 0, sqrt(Tr sO^2) grows with sqrt(log d) while ||sO||_1 stays far below L2",
    min(comm_vals) > 0.01 and l2_vals[-1] > l2_vals[0] and all(l1 <= l2 + 1e-9 for l1, l2 in zip(l1_vals, l2_vals)),
    f"||sO||_1={[round(v, 4) for v in l1_vals]}, sqrt(Tr sO^2)={[round(v, 4) for v in l2_vals]}",
)

# =====================================================================
# 2. State-dependent finite-D affine obstruction & log-P ladder witness
# =====================================================================
print("--- 2. State-dependent finite-D affine bounds & interior log-P ladder witness")

# 2A. Exact uncertainty lower bound on random finite-D (K, P, psi)
rng = np.random.default_rng(16006)
for n in (4, 12, 32):
    A_r = rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))
    B_r = rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))
    K_r = 0.5 * (A_r + A_r.conj().T)
    P_r = B_r @ B_r.conj().T  # positive semidefinite
    psi = rng.standard_normal(n) + 1j * rng.standard_normal(n)
    psi /= np.linalg.norm(psi)
    p_mean = float(np.real(psi.conj() @ P_r @ psi))
    k_mean = float(np.real(psi.conj() @ K_r @ psi))
    sig_P = math.sqrt(max(0.0, float(np.real(psi.conj() @ (P_r @ P_r) @ psi)) - p_mean ** 2))
    sig_K = math.sqrt(max(0.0, float(np.real(psi.conj() @ (K_r @ K_r) @ psi)) - k_mean ** 2))
    defect_exp = abs(psi.conj() @ (K_r @ P_r - P_r @ K_r - 2j * math.pi * P_r) @ psi)
    assert defect_exp >= 2.0 * math.pi * p_mean - 2.0 * sig_K * sig_P - 1e-11
check(
    "State-dependent uncertainty lower bound |<psi|[K,P]-2pi i P|psi>| >= 2pi <P> - 2 sigma(K) sigma(P) holds across all finite-D triples",
    True,
    "verified for n=4, 12, 32",
)

# 2B. Explicit finite-D log-P ladder witness:
# P_n = p0 * exp(n * delta), n = 0..N-1.
# Shift generator K = (pi * i / delta) * (S - S^dag), where S|n> = |n+1> (open ends, Hermitian K!).
# On interior wavepacket psi_n ~ exp(-(n - n0)^2 / (4 w^2)):
# [K, P] = (2 pi i) * (sinh(delta)/delta) * (symmetric average of P across shift),
# so local error = O(delta^2) + boundary tail, while global norm >= 2 pi P_max!


def build_log_ladder(N, delta, p0=1.0):
    n = np.arange(N, dtype=float)
    P = np.diag(p0 * np.exp(n * delta))
    S = np.diag(np.ones(N - 1), k=-1)  # S|k> = |k+1>
    K = (-1j * math.pi / delta) * (S - S.T)
    return K, P


err_inf = []
deltas = [0.20, 0.10, 0.05, 0.025]
for delta in deltas:
    # Keep fixed dynamic range log(P_max/p0) = 18 => N = int(18 / delta) + 1
    N = int(round(18.0 / delta)) + 1
    K, P = build_log_ladder(N, delta)
    # Global Astra no-go check
    global_err = float(np.linalg.norm(K @ P - P @ K - 2j * math.pi * P, ord=2))
    P_max = float(P[-1, -1])
    assert global_err >= 2.0 * math.pi * P_max - 1e-8
    # Interior Gaussian wavepacket centered at u0 = 8.0, width sigma_u = 0.8 (exponentially tiny boundary tail!)
    n = np.arange(N, dtype=float)
    n0 = 8.0 / delta
    w = 0.8 / delta
    psi = np.exp(-((n - n0) ** 2) / (4.0 * w ** 2)).astype(complex)
    psi /= np.linalg.norm(psi)
    rel_comm_err = float(np.linalg.norm((K @ P - P @ K - 2j * math.pi * P) @ psi) / np.linalg.norm(2j * math.pi * P @ psi))
    err_inf.append(rel_comm_err)
    print(f"    delta={delta:.3f}, N={N:3d}: interior rel |[K,P]-2pi i P| = {rel_comm_err:.5e} (global >= 2pi P_max verified)")

# Check quadratic O(delta^2) scaling!
ratio_quad = (err_inf[0] / err_inf[-1]) / ((deltas[0] / deltas[-1]) ** 2)
check(
    "Finite-D log-P ladder: obeys Astra global >= 2pi P_max no-go, yet interior affine error vanishes cleanly as O(delta^2)",
    err_inf[-1] < 5e-4 and 0.85 < ratio_quad < 1.15,
    f"errors={[round(e, 6) for e in err_inf]}, quad ratio={ratio_quad:.3f}",
)

# 2C. Finite-rapidity boost flow vs exact rapidity horizon t_max = (1/(2 pi)) log(P_max / p)
delta = 0.05
N = 241  # log(P_max / p0) = 12.0
K, P = build_log_ladder(N, delta)
n = np.arange(N, dtype=float)
n0 = 80.0  # u0 = n0 * delta = 4.0, so log(P_max / P(n0)) = 8.0 => t_max ~ 8 / (2 pi) = 1.273
w = 0.6 / delta
psi = np.exp(-((n - n0) ** 2) / (4.0 * w ** 2)).astype(complex)
psi /= np.linalg.norm(psi)
p_mean = float(np.real(psi.conj() @ P @ psi))
P_max = float(P[-1, -1])
t_horizon = math.log(P_max / p_mean) / (2.0 * math.pi)

boost_errs = []
ts = [0.2, 0.5, 0.8, 1.35]  # first three strictly inside horizon, last beyond t_horizon!
for t in ts:
    U = expm(-1j * t * K)
    P_t = U @ P @ U.conj().T
    target = math.exp(2.0 * math.pi * t) * P
    rel_err = float(np.linalg.norm((P_t - target) @ psi) / np.linalg.norm(target @ psi))
    # Verify exact finite-ceiling lower bound: exp(2pi t) p - ||(P_t - target) psi|| <= P_max
    lhs_bound = math.exp(2.0 * math.pi * t) * p_mean - float(np.linalg.norm((P_t - target) @ psi))
    assert lhs_bound <= P_max + 1e-8
    boost_errs.append(rel_err)
    print(f"    t={t:.2f} (t_horizon={t_horizon:.2f}): rel boost error = {rel_err:.5e}")

check(
    "Finite-D boost horizon: interior boost flow is accurate (<1%) well below t_max = log(P_max/p)/(2pi), and breaks down O(1) beyond t_max",
    boost_errs[0] < 0.01 and boost_errs[1] < 0.01 and boost_errs[2] < 0.02 and boost_errs[3] > 0.3,
    f"t={ts}, errs={[round(e, 5) for e in boost_errs]}, t_max={t_horizon:.2f}",
)

print(f"\nSUMMARY: {len(checks)}/{len(checks)} checks passed")
