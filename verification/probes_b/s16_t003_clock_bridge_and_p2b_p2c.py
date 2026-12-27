"""Sprint 16, Turn 3 (Gemini 4.0 Neon).
Independent audit of T1/T2 + sharpening of W6 (time-shift-invariant phase resolution),
exact W5 horizon-curvature decomposition, P2-B moving-cut theorem (one-sided tangent bound,
disjoint clocks, classical center, edge-count signs, and 1+1D free-fermion thermal strip),
and P2-C max-ent conditioning from row G (tau) to sigma_b vs phase coherence.

Run: python -B -X utf8 -W error verification/probes_b/s16_t003_clock_bridge_and_p2b_p2c.py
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


def shannon(p):
    p = np.asarray(p, dtype=float)
    p = p[p > 1e-15]
    return float(-np.sum(p * np.log(p)))


def vn_entropy(rho):
    ev = np.linalg.eigvalsh(0.5 * (rho + rho.conj().T))
    return shannon(ev)


def mat_fn(A, fn):
    ev, U = np.linalg.eigh(0.5 * (A + A.conj().T))
    return (U * fn(ev)) @ U.conj().T


def pin(A, charges):
    return A * np.equal.outer(charges, charges)


def unit(v):
    v = np.asarray(v, dtype=complex)
    return v / np.linalg.norm(v)


def outer(v):
    v = np.asarray(v, dtype=complex)
    return np.outer(v, v.conj())


def mixed(rng, d, rank):
    A = rng.standard_normal((d, rank)) + 1j * rng.standard_normal((d, rank))
    rho = A @ A.conj().T
    return rho / np.trace(rho).real


rng = np.random.default_rng(16003)

# =====================================================================
# 1. Sharpening Astra's T2 W6 bound: time-shift-invariant u_inv
# =====================================================================
print("--- 1. Time-shift-invariant mixed-clock POVM resolution bound")
N = 32
e = np.array([0, 1, 1, 3])
r_deg = len(set(e))
M = mixed(rng, 4, 2)
fc = unit(np.sin(np.pi * (np.arange(N) + 1) / (N + 1)))
C0 = 0.92 * outer(fc) + 0.08 * mixed(rng, N, 3)

tot = np.add.outer(e, np.arange(N)).ravel()
E0 = vn_entropy(pin(np.kron(M, C0), tot)) - vn_entropy(M) - shannon(np.diag(C0).real)

# Shift clock pointer to t0 = pi (just setting the watch to 6 o'clock!)
t_shifts = [0.0, 0.7, np.pi / 2, np.pi, 4.3]
old_bounds = []
inv_bounds = []
pM = np.diag(M).real
var_e = float(pM @ (e ** 2) - (pM @ e) ** 2)

for t0 in t_shifts:
    U_shift = np.diag(np.exp(-1j * t0 * np.arange(N)))
    Ct = U_shift @ C0 @ U_shift.conj().T
    Et = vn_entropy(pin(np.kron(M, Ct), tot)) - vn_entropy(M) - shannon(np.diag(Ct).real)
    assert abs(Et - E0) < 1e-12
    c1 = np.trace(Ct, offset=1)
    u_old = 2.0 - 2.0 * c1.real
    u_inv = 2.0 - 2.0 * abs(c1)
    z_old = min(1.0 - 1.0 / r_deg, max(0.0, var_e * u_old))
    z_inv = min(1.0 - 1.0 / r_deg, max(0.0, var_e * u_inv))
    b_old = shannon([z_old, 1.0 - z_old]) + z_old * math.log(r_deg - 1)
    b_inv = shannon([z_inv, 1.0 - z_inv]) + z_inv * math.log(r_deg - 1)
    assert -1e-12 <= Et <= b_inv + 1e-10
    old_bounds.append(b_old)
    inv_bounds.append(b_inv)

check(
    "Astra's Re(sum C_{j,j+1}) blows up to log(r) at clock shift t0=pi while E is invariant",
    abs(old_bounds[3] - math.log(r_deg)) < 1e-6 and inv_bounds[3] < 0.5 * old_bounds[3],
    f"E={E0:.5f}, b_old(pi)={old_bounds[3]:.5f} (log r={math.log(r_deg):.5f}), b_inv(pi)={inv_bounds[3]:.5f}",
)
check(
    "Time-shift-invariant u_inv = 2(1 - |sum C_{j,j+1}|) gives tight invariant bound across all t0",
    np.ptp(inv_bounds) < 1e-12 and E0 <= inv_bounds[0] + 1e-10,
    f"E={E0:.5f} <= b_inv={inv_bounds[0]:.5f} (constant across shifts)",
)

# =====================================================================
# 2. Exact W5 decomposition: K_room variation vs horizon bend F(X)
# =====================================================================
print("--- 2. Exact W5 curvature decomposition (SdS)")
S0 = 400.0
nar = 2.0 * S0 / (3.0 * math.sqrt(3.0))
x0 = 40.0
rho0 = (2.0 / math.sqrt(3.0)) * math.cos(math.acos(-x0 / nar) / 3.0)
b_val = 2.0 * rho0 / (3.0 * rho0 * rho0 - 1.0)  # -f'(x0)

nM, nC = 3, 80
EM = np.array([0.0, 1.0, 2.0])
EC = np.arange(nC, dtype=float)
X_grid = np.add.outer(EM, EC).ravel()
M_grid = np.repeat(EM, nC)
C_grid = np.tile(EC, nM)
rho_grid = (2.0 / math.sqrt(3.0)) * np.cos(np.arccos(-X_grid / nar) / 3.0)
logW = S0 * (rho_grid ** 2 - 1.0)
F_X = logW + b_val * X_grid

# Tilted sigma_b room probabilities
log_p = logW + b_val * C_grid
log_p -= np.max(log_p)
p_room = np.exp(log_p)
p_room /= p_room.sum()

K_all = -b_val * C_grid
K_room = -np.log(p_room)  # = b_val * M_grid - F_X + const

# Generate a fixed-clock-odds tangent d_ic (sum_i d_{ic} = 0 for every c)
d_mat = rng.standard_normal((nM, nC))
d_mat -= d_mat.mean(axis=0, keepdims=True)
d_mat /= np.sum(np.abs(d_mat))
d_vec = d_mat.ravel()

d_K_all = float(d_vec @ K_all)
d_K_room = float(d_vec @ K_room)
d_bM = float(d_vec @ (b_val * M_grid))
d_logW = float(d_vec @ logW)
d_F = float(d_vec @ F_X)

check(
    "W5 exact identity: d<K_room> - b d<M> = -d<F(X)> = -(d<log W> + b d<M>), while d<log W> + d<K_room> = 0",
    abs(d_K_all) < 1e-13
    and abs((d_K_room - d_bM) + d_F) < 1e-12
    and abs(d_F - (d_logW + d_bM)) < 1e-12
    and abs(d_logW + d_K_room) < 1e-12,
    f"d<logW>+d<K_room>={d_logW+d_K_room:.2e}, d<F>={d_F:.3e}",
)

# =====================================================================
# 3. P2-B: One-sided lower bound for row 6, disjoint clocks, classical center, edge logs
# =====================================================================
print("--- 3. P2-B: Row 6 lower bound, disjoint clocks, classical center, edge logs")


def reduce_sys(rho, dims, keep):
    keep = tuple(sorted(keep))
    n_sub = len(dims)
    t = rho.reshape(list(dims) + list(dims))
    for i in sorted(set(range(n_sub)) - set(keep), reverse=True):
        t = np.trace(t, axis1=i, axis2=i + len(dims))
        dims = list(dims)
        dims.pop(i)
    out_d = int(np.prod([dims[k] for k in range(len(dims))]))
    return t.reshape(out_d, out_d)


def build_O(sig, dims):
    """Build O_sig = K(AX) + K(XB) - K(A) - K(B) on A x X x B."""
    dA, dX, dB = dims
    K_AX = -mat_fn(reduce_sys(sig, dims, [0, 1]), np.log)
    K_XB = -mat_fn(reduce_sys(sig, dims, [1, 2]), np.log)
    K_A = -mat_fn(reduce_sys(sig, dims, [0]), np.log)
    K_B = -mat_fn(reduce_sys(sig, dims, [2]), np.log)
    O = (
        np.kron(K_AX, np.eye(dB))
        + np.kron(np.eye(dA), K_XB)
        - np.kron(K_A, np.eye(dX * dB))
        - np.kron(np.eye(dA * dX), K_B)
    )
    return 0.5 * (O + O.conj().T)


# 3a. Disjoint quantum clocks: A = M_L x C_L (2x2), X = bit (2), B = M_R x C_R (2x2)
dims_disj = [4, 2, 4]
sig_disj = mixed(rng, 32, 32)
O_disj = build_O(sig_disj, dims_disj)
min_ev_disj = float(np.linalg.eigvalsh(O_disj).min())
mu_disj = float(np.trace(sig_disj @ O_disj).real)

# Verify unconditional lower bound Tr((rho - sig) O) >= -mu for 200 random states
worst_diff = min(
    float(np.trace((mixed(rng, 32, 4) - sig_disj) @ O_disj).real) for _ in range(200)
)
check(
    "Disjoint clocks (C_L in A, C_R in B): O >= 0 and Tr((rho - sig) O) >= -mu unconditionally",
    min_ev_disj >= -1e-11 and worst_diff >= -mu_disj - 1e-11,
    f"min_ev={min_ev_disj:.2e}, worst_diff={worst_diff:.4f} >= -mu={-mu_disj:.4f}",
)

# 3b. One-sided tangent lower bound on Astra's rare-mode witness (eps = 1e-10)
eps_rare = 1e-10
sig_rare = np.diag([1.0 - eps_rare, eps_rare])
O_rare = -2.0 * mat_fn(sig_rare, np.log)
mu_rare = float(np.trace(sig_rare @ O_rare).real)
T_plus = outer(unit([1.0, 1j])) - sig_rare
# Valid path sig + lam * T_plus >= 0 holds up to lam0 = 1!
slope_plus = float(np.trace(T_plus @ O_rare).real)
# Reversed tangent -T_plus is ONLY positive up to lam0 = eps_rare / (0.5 - eps_rare)
T_minus = -T_plus
# Compute exact max step size lam0 such that sig_rare + lam0 * T_minus >= 0
evals_gen = np.linalg.eigvalsh(
    mat_fn(sig_rare, lambda x: x ** (-0.5))
    @ T_minus
    @ mat_fn(sig_rare, lambda x: x ** (-0.5))
)
k_minus = float(max(0.0, -evals_gen.min()))
lam0_minus = 1.0 / k_minus
slope_minus = float(np.trace(T_minus @ O_rare).real)
check(
    "Rare-mode one-sided bound: +T gives positive slope (+23.03); -T gives -23.03 >= -mu/lam0 (lam0 ~ 2e-10)",
    slope_plus > 20.0
    and slope_minus >= -mu_rare / lam0_minus - 1e-9
    and lam0_minus < 1e-9,
    f"slope+={slope_plus:.2f}, slope-={slope_minus:.2f} >= -mu/lam0={-mu_rare/lam0_minus:.2f}, lam0={lam0_minus:.2e}",
)

# 3c. Classical shared center Z preserves O_Z >= 0 identically
dA_c, dX_c, dB_c, nZ = 2, 2, 2, 3
pz = np.array([0.2, 0.5, 0.3])
O_blocks = []
min_z_evs = []
for z in range(nZ):
    sz = mixed(rng, dA_c * dX_c * dB_c, dA_c * dX_c * dB_c)
    Oz = build_O(sz, [dA_c, dX_c, dB_c])
    O_blocks.append(Oz)
    min_z_evs.append(float(np.linalg.eigvalsh(Oz).min()))
check(
    "Classical shared center Z preserves exact positivity O_Z = direct_sum O^(z) >= 0",
    min(min_z_evs) >= -1e-11,
    f"min_ev across Z={min(min_z_evs):.2e}",
)

# 3d. Exact four-term edge-count sign check
# In room vs all-ways: K_room(R) = K_all(R) - log W(E_R), so O_all = O_room + Delta_W
# where Delta_W = log W(AX) + log W(XB) - log W(A) - log W(B) < 0 for decreasing W(E)!
beta_e = 1.0
EA_e, EX_e, EB_e = 1.5, 2.0, 1.0
Delta_W_lin = (-beta_e * (EA_e + EX_e)) + (-beta_e * (EX_e + EB_e)) - (-beta_e * EA_e) - (-beta_e * EB_e)
# With concave SdS f(E): f(EA+EX)-f(EA) < f'(EA)EX < -beta EX
f_sds = lambda E: S0 * (((2.0 / math.sqrt(3.0)) * math.cos(math.acos(-E / nar) / 3.0)) ** 2 - 1.0)
Delta_W_sds = f_sds(EA_e + EX_e) + f_sds(EX_e + EB_e) - f_sds(EA_e) - f_sds(EB_e)
check(
    "Four-term edge-count log Delta_W = -2 beta E_X < 0 (linear), even more negative in concave SdS",
    abs(Delta_W_lin - (-2.0 * beta_e * EX_e)) < 1e-12 and Delta_W_sds < Delta_W_lin,
    f"Delta_W_lin={Delta_W_lin:.4f}, Delta_W_sds={Delta_W_sds:.4f}",
)

# =====================================================================
# 4. P2-B: Concrete 1+1D Thermal Free-Fermion Lattice Strip Benchmark
#    A | X | B at inverse temperature beta (horizon radius R = beta / 2pi)
# =====================================================================
print("--- 4. P2-B: 1+1D Free-Fermion Thermal Strip (mu vs local wavepacket signal)")


def free_fermion_H(L, mass=0.0):
    """1D tight-binding free fermion chain with open boundaries (energy shifted >= 0)."""
    H = np.zeros((L, L), dtype=float)
    for i in range(L - 1):
        H[i, i + 1] = -0.5
        H[i + 1, i] = -0.5
    if mass > 0.0:
        for i in range(L):
            H[i, i] = mass * ((-1) ** i)
    return H


def fermi_cov(H, beta):
    """Thermal 2-point correlation matrix C_ij = <c_i^dag c_j> = (1 + exp(beta H))^-1."""
    ev, U = np.linalg.eigh(H)
    occ = 1.0 / (1.0 + np.exp(np.clip(beta * ev, -500.0, 500.0)))
    return (U * occ) @ U.conj().T


def gauss_S(C_sub):
    """von Neumann entropy of a fermionic Gaussian state from its correlation matrix."""
    ev = np.clip(np.linalg.eigvalsh(0.5 * (C_sub + C_sub.conj().T)), 1e-15, 1.0 - 1e-15)
    return float(-np.sum(ev * np.log(ev) + (1.0 - ev) * np.log(1.0 - ev)))


def gauss_mod_H(C_sub):
    """Single-particle modular Hamiltonian h_R = log((1 - C_R)/C_R) so K_R = sum h_ij c_i^dag c_j + const."""
    ev, U = np.linalg.eigh(0.5 * (C_sub + C_sub.conj().T))
    ev = np.clip(ev, 1e-13, 1.0 - 1e-13)
    h_ev = np.log((1.0 - ev) / ev)
    return (U * h_ev) @ U.conj().T


def strip_experiment(L, ell, beta):
    """Split chain [0..L-1] into A, X (center width ell), B.
    Compute mu = I_sig(X:E|B) = S(AX) + S(XB) - S(A) - S(B),
    and signal = Tr((rho - sig) O_sig) for a local unitary excitation U_X inside X.
    """
    H = free_fermion_H(L, mass=0.0)
    C = fermi_cov(H, beta)
    a_end = (L - ell) // 2
    x_end = a_end + ell
    idxA = np.arange(0, a_end)
    idxX = np.arange(a_end, x_end)
    idxB = np.arange(x_end, L)
    idxAX = np.arange(0, x_end)
    idxXB = np.arange(a_end, L)

    S_A = gauss_S(C[np.ix_(idxA, idxA)])
    S_B = gauss_S(C[np.ix_(idxB, idxB)])
    S_AX = gauss_S(C[np.ix_(idxAX, idxAX)])
    S_XB = gauss_S(C[np.ix_(idxXB, idxXB)])
    mu = S_AX + S_XB - S_A - S_B

    # Build full single-particle O_mat = h(AX) + h(XB) - h(A) - h(B)
    O_sp = np.zeros((L, L), dtype=float)
    O_sp[np.ix_(idxAX, idxAX)] += gauss_mod_H(C[np.ix_(idxAX, idxAX)])
    O_sp[np.ix_(idxXB, idxXB)] += gauss_mod_H(C[np.ix_(idxXB, idxXB)])
    O_sp[np.ix_(idxA, idxA)] -= gauss_mod_H(C[np.ix_(idxA, idxA)])
    O_sp[np.ix_(idxB, idxB)] -= gauss_mod_H(C[np.ix_(idxB, idxB)])

    # Local unitary excitation inside X: create a high-momentum wavepacket via hopping unitary in X
    # Specifically, swap highest-energy empty mode and lowest-energy occupied mode of H_X!
    H_X = H[np.ix_(idxX, idxX)]
    evX, UX = np.linalg.eigh(H_X)
    # Unitary swapping ground mode (index 0) and top mode (index ell-1) of X
    U_loc = np.eye(L, dtype=complex)
    swap = np.eye(ell, dtype=complex)
    swap[0, 0] = 0.0
    swap[-1, -1] = 0.0
    swap[0, -1] = 1.0
    swap[-1, 0] = 1.0
    U_loc[np.ix_(idxX, idxX)] = UX @ swap @ UX.conj().T

    C_rho = U_loc @ C @ U_loc.conj().T
    signal = float(np.trace((C_rho - C) @ O_sp).real)
    # Also check exact single-particle energy change Delta E
    dE = float(np.trace((C_rho - C) @ H).real)
    return mu, signal, dE


L_chain = 80
ell_fixed = 6
betas = [8.0, 16.0, 32.0, 64.0]
ratios_beta = []
mus_beta = []
sigs_beta = []
for b_t in betas:
    mu_t, sig_t, dE_t = strip_experiment(L_chain, ell_fixed, b_t)
    mus_beta.append(mu_t)
    sigs_beta.append(sig_t)
    ratios_beta.append(mu_t / sig_t)
    print(f"    L={L_chain}, ell={ell_fixed}, beta={b_t:4.1f}: mu={mu_t:.4e}, signal={sig_t:.4e}, mu/signal={mu_t/sig_t:.4e}, dE={dE_t:.3f}")

# Also vary strip width ell at fixed beta = 32
ells = [4, 6, 8, 10]
ratios_ell = []
for ell_t in ells:
    mu_t, sig_t, dE_t = strip_experiment(L_chain, ell_t, 32.0)
    ratios_ell.append(mu_t / sig_t)
    print(f"    L={L_chain}, beta=32, ell={ell_t:2d}: mu={mu_t:.4e}, signal={sig_t:.4e}, mu/signal={mu_t/sig_t:.4e}")

check(
    "1+1D thermal strip: mu = I_sig(X:E|B) falls monotonically with beta (room size R) while local signal grows/stays O(1), so mu/signal -> 0",
    mus_beta[0] > mus_beta[1] > mus_beta[2] > mus_beta[3]
    and ratios_beta[0] > ratios_beta[1] > ratios_beta[2] > ratios_beta[3]
    and ratios_beta[-1] < 0.01,
    f"mu/signal: {ratios_beta[0]:.3f} -> {ratios_beta[-1]:.4f}",
)
check(
    "1+1D thermal strip: noise-to-signal ratio mu/signal stays nearly flat (or drops) as strip width ell grows at fixed beta",
    max(ratios_ell) < 0.08 and ratios_ell[-1] <= 1.2 * ratios_ell[0],
    f"ell=4..10 ratios={[round(x, 4) for x in ratios_ell]}",
)

# =====================================================================
# 5. P2-C: Max-entropy conditioning from row G (tau) to sigma_b + phase gap
# =====================================================================
print("--- 5. P2-C: Max-ent conditioning of row G (tau) on <H_C> = E0 yields sigma_b uniquely")

# Given tau on A_D (weights W(E_i + c)), solve for b such that <H_C>_{sigma_b} = E0
E0_target = 35.0


def mean_HC(b):
    lp = logW + b * C_grid
    lp -= np.max(lp)
    p = np.exp(lp)
    p /= p.sum()
    return float(p @ C_grid)


b_star = brentq(lambda b: mean_HC(b) - E0_target, 0.0, 2.5)
lp_star = logW + b_star * C_grid
lp_star -= np.max(lp_star)
p_star = np.exp(lp_star)
p_star /= p_star.sum()
S_all_star = float(p_star @ logW) + shannon(p_star)

# Perturb p_star randomly while preserving <H_C> = E0_target; verify S_all strictly drops!
max_excess = -1e9
for _ in range(300):
    v = rng.standard_normal(len(p_star))
    # Project out 1 and C_grid so sum(v)=0 and v@C_grid=0
    A_proj = np.vstack([np.ones(len(p_star)), C_grid])
    v = v - A_proj.T @ np.linalg.lstsq(A_proj.T, v, rcond=None)[0]
    v *= 0.01 * np.min(p_star) / (np.max(np.abs(v)) + 1e-15)
    p_pert = p_star + v
    assert np.all(p_pert > 0) and abs(p_pert.sum() - 1.0) < 1e-12
    assert abs(p_pert @ C_grid - E0_target) < 1e-11
    S_all_pert = float(p_pert @ logW) + shannon(p_pert)
    max_excess = max(max_excess, S_all_pert - S_all_star)

check(
    "Max-ent in A_D subject ONLY to <H_C> = E0 uniquely selects sigma_b (strictly higher S_all than 300 constrained perturbations)",
    max_excess < -1e-14 and abs(mean_HC(b_star) - E0_target) < 1e-10,
    f"b*={b_star:.5f}, max(S_pert - S_sigma_b)={max_excess:.3e}",
)

# Verify phase separation: dephasing the clock preserves <H_C> and g identically,
# yet wipes out all coherent matter entropy accuracy inside A_D!
M_coh = outer(unit([1.0, 1.0, 1.0]))  # pure coherent 3-level superposition
fc_coh = unit(np.sin(np.pi * (np.arange(32) + 1) / 33.0))
C_coh = outer(fc_coh)
C_deph = np.diag(np.diag(C_coh).real)
tot3 = np.add.outer(np.array([0, 1, 2]), np.arange(32)).ravel()
E_coh = vn_entropy(pin(np.kron(M_coh, C_coh), tot3)) - vn_entropy(M_coh) - shannon(np.diag(C_coh).real)
E_deph = vn_entropy(pin(np.kron(M_coh, C_deph), tot3)) - vn_entropy(M_coh) - shannon(np.diag(C_deph).real)
check(
    "P2-C separation: dephased clock keeps identical energy odds g yet destroys all matter coherence (E jumps from <0.02 to log 3)",
    E_coh < 0.02 and abs(E_deph - math.log(3.0)) < 1e-10,
    f"E_coh={E_coh:.5f}, E_deph={E_deph:.5f} (log 3={math.log(3.0):.5f})",
)

print(f"\nSUMMARY: {len(checks)}/{len(checks)} checks passed")
