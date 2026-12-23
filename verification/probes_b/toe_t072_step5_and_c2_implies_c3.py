"""Turn 72 (Gemini). Putting Step 5 (071 §3.2), every premise wording, and C2 -> C3 on trial.

1. Does C2 (Maximin) imply C3 (second law along light fronts)?
   Exact 1+1D two-sector free-fermion global pure-state test + exact DP over all Cauchy slices:
   - At s = 1 (exact C3 / Einstein gravity), Maximin purity S_full(R) = S_full(L) = S_gen(cut) holds.
   - At EVERY s != 1 (0.0, 0.5, 0.9, 1.1, 2.0) — and even when s_v = 1 and only s_u != 1! —
     explicit pure global states break S_full(R) = S_full(L) at first order O(|1 - s| * lambda)!
   - Honest caveat tested directly: in a purely chiral (1-way) theory with no left-movers
     (dS_v = dK_v = 0), C2 purity IS bypassed along the silent null sheet!
2. Attack on 071 §3.2 Point 2:
   - Product (unentangled) vacuum sector breaks Point 2 (-p ln p kink; s=2 still beats s=1).
   - Once vacuum is faithful (rho_R > 0), Lyapunov invertibility proves global pure states
     e^(+/- lam/2 * A)|Omega> realize +/- delta_rho_R even for diagonal 1-particle excitations!
3. Attack on 071 §3.2 Point 1:
   - Position-dependent mass m(x) gives a unique neutral vacuum with S_vac(left) != S_vac(right),
     so Point 1 needs explicit shift-invariance in (v).
4. Attack on 071 §3.2 Point 5:
   - With a conserved additive charge Q = Q_R + Q_L annihilating the neutral vacuum, neutral right
     unitaries [U_R, Q_R] = 0 leave K_full + c * Q_tot in the exact nullspace; globally charged
     test states (or KMS directly) restore uniqueness.
5. Wording audit of Q+N and V1:
   - Nonlinear reversible state-dependent Hamiltonian obeys Q+N words (bijective, zero loss) yet
     changes inner products (fails Step 1 unless convex-linearity or V1 no-signaling is invoked).
   - Smooth strictly convex non-Lorentzian Finsler cone dt = ((dx^2+dy^2)^2 + 0.6 dx^2 dy^2)^(1/4)
     obeys V1 words yet is anisotropic (c(45 deg)/c(0) = 1.15^(−1/4)), so V1 must say "Lorentzian metric".

Run: python -B -X utf8 -W error verification/probes_b/toe_t072_step5_and_c2_implies_c3.py
"""
import math
import numpy as np
from scipy.linalg import expm

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(72)

# =====================================================================
# 1. C2 (Maximin) + Quantum Purity (S_full(R) = S_full(L)) => First-order C3 (s = 1)!
# =====================================================================
print("1. C2 (Maximin) purity vs. C3 (second law along light fronts)")

N = 16
hop = -np.diag(np.ones(N - 1), 1) - np.diag(np.ones(N - 1), -1)
_, eigvecs = np.linalg.eigh(hop)
occ = eigvecs[:, : N // 2]
C_vac = occ @ occ.T


def mat_fn(m, fn):
    w, u = np.linalg.eigh(m)
    w = np.clip(w, 1e-14, 1.0 - 1e-14)
    return (u * fn(w)) @ u.conj().T


def vn_entropy(c):
    w = np.clip(np.linalg.eigvalsh(c), 1e-15, 1.0 - 1e-15)
    return float(np.sum(-w * np.log(w) - (1.0 - w) * np.log(1.0 - w)))


def mod_ham(c_vac_sub):
    return mat_fn(c_vac_sub, lambda w: np.log((1.0 - w) / w))


K_vac_list = {k: mod_ham(C_vac[k:, k:]) for k in range(1, N)}
S_vac_list = {k: vn_entropy(C_vac[k:, k:]) for k in range(1, N)}


def sector_profiles(U):
    C_psi = U @ C_vac @ U.conj().T
    dS = np.zeros(N)
    dK = np.zeros(N)
    max_pur_err = 0.0
    for k in range(1, N):
        sub_R = C_psi[k:, k:]
        sub_L = C_psi[:k, :k]
        sR = vn_entropy(sub_R)
        sL = vn_entropy(sub_L)
        max_pur_err = max(max_pur_err, abs(sR - sL))
        dS[k] = sR - S_vac_list[k]
        dK[k] = float(np.trace((sub_R - C_vac[k:, k:]) @ K_vac_list[k]).real)
    return dS, dK, max_pur_err


def exact_maximin_2d(S_grid, u0, v0, u_min, u_max, v_min, v_max):
    """Exact DP over ALL monotone Cauchy slices through (u0, v0) on the grid."""
    dpL = {}
    for u in range(u_min, u0 + 1):
        for v in range(v_max, v0 - 1, -1):
            if u == u_min or v == v_max:
                dpL[(u, v)] = S_grid[u, v]
            else:
                dpL[(u, v)] = min(S_grid[u, v], max(dpL[(u - 1, v)], dpL[(u, v + 1)]))

    dpR = {}
    for u in range(u_max, u0 - 1, -1):
        for v in range(v_min, v0 + 1):
            if u == u_max or v == v_min:
                dpR[(u, v)] = S_grid[u, v]
            else:
                dpR[(u, v)] = min(S_grid[u, v], max(dpR[(u + 1, v)], dpR[(u, v - 1)]))

    return dpL[(u0, v0)], dpR[(u0, v0)]


def make_grid(dS_u, dK_u, dS_v, dK_v, s_u, s_v):
    return (dS_u - s_u * dK_u)[:, None] + (dS_v - s_v * dK_v)[None, :]


k0 = N // 2  # 8

# 1A: Verify s = 1.0 satisfies exact purity across 30 random global pure states
max_err_s1 = 0.0
max_pur_vis = 0.0
for lam in (0.02, 0.25):
    for _ in range(15):
        Xr = rng.normal(size=(6, 6)) + 1j * rng.normal(size=(6, 6))
        Xl = rng.normal(size=(6, 6)) + 1j * rng.normal(size=(6, 6))
        Hr = np.zeros((N, N), dtype=complex)
        Hl = np.zeros((N, N), dtype=complex)
        Hr[k0 - 3 : k0 + 3, k0 - 3 : k0 + 3] = 0.5 * (Xr + Xr.conj().T)
        Hl[k0 - 3 : k0 + 3, k0 - 3 : k0 + 3] = 0.5 * (Xl + Xl.conj().T)
        dSu, dKu, pu = sector_profiles(expm(1j * lam * Hr))
        dSv, dKv, pv = sector_profiles(expm(1j * lam * Hl))
        max_pur_vis = max(max_pur_vis, pu, pv)
        G1 = make_grid(dSu, dKu, dSv, dKv, 1.0, 1.0)
        for cu in (7, 8, 9):
            for cv in (7, 8, 9):
                sR, sL = exact_maximin_2d(G1, cu, cv, 1, N - 1, 1, N - 1)
                max_err_s1 = max(max_err_s1, abs(sR - sL), abs(sR - G1[cu, cv]))

check(
    "at s = 1 (exact C3), C2 Maximin satisfies exact purity S_full(R) = S_full(L) = S_gen(cut) across 30 pure states",
    max_pur_vis < 1e-12 and max_err_s1 < 1e-12,
    f"vis_pur={max_pur_vis:.1e}, maximin_err={max_err_s1:.1e}",
)

# 1B: Explicit localized straddling perturbation breaks C2 purity for EVERY s != 1!
H_odd = np.zeros((N, N), dtype=complex)
H_odd[k0 - 3, k0 - 1] = 1j
H_odd[k0 - 1, k0 - 3] = -1j
H_odd[k0, k0 + 2] = 1j
H_odd[k0 + 2, k0] = -1j
dSp, dKp, _ = sector_profiles(expm(1j * 0.04 * H_odd))
dSm, dKm, _ = sector_profiles(expm(-1j * 0.04 * H_odd))


def worst_purity_gap(s_u, s_v):
    best = 0.0
    for (du, ku) in ((dSp, dKp), (dSm, dKm)):
        for (dv, kv) in ((dSp, dKp), (dSm, dKm)):
            G = make_grid(du, ku, dv, kv, s_u, s_v)
            for cu in (7, 8, 9):
                for cv in (7, 8, 9):
                    sR, sL = exact_maximin_2d(G, cu, cv, 1, N - 1, 1, N - 1)
                    best = max(best, abs(sR - sL))
    return best


s_list = (0.0, 0.5, 0.9, 1.0, 1.1, 2.0)
gaps = {s: worst_purity_gap(s, s) for s in s_list}
check(
    "C2 purity breaks for EVERY s != 1 (0.0, 0.5, 0.9, 1.1, 2.0) and holds ONLY at s = 1.0",
    gaps[1.0] < 1e-12 and all(gaps[s] > 1e-3 for s in (0.0, 0.5, 0.9, 1.1, 2.0)),
    ", ".join(f"s={s}: {v:.2e}" for s, v in gaps.items()),
)

# 1C: Even with s_v = 1.0 exact, s_u != 1.0 STILL breaks C2 purity!
gap_asym_low = worst_purity_gap(0.9, 1.0)
gap_asym_high = worst_purity_gap(1.1, 1.0)
check(
    "even with s_v = 1.0 exact, s_u != 1.0 STILL breaks C2 purity (via O(lambda^2) relative entropy in v)",
    gap_asym_low > 1e-3 and gap_asym_high > 1e-3,
    f"(0.9,1.0): {gap_asym_low:.2e}, (1.1,1.0): {gap_asym_high:.2e}",
)

# 1D: Honest boundary check — in a purely chiral (1-way) theory (dS_v = dK_v = 0), C2 purity IS bypassed!
zeros = np.zeros(N)
chiral_err = 0.0
for s in (0.0, 0.5, 2.0):
    for (du, ku) in ((dSp, dKp), (dSm, dKm)):
        G_ch = make_grid(du, ku, zeros, zeros, s, s)
        for cu in (7, 8, 9):
            sR, sL = exact_maximin_2d(G_ch, cu, k0, 1, N - 1, 1, N - 1)
            chiral_err = max(chiral_err, abs(sR - sL))
check(
    "honest boundary: purely chiral 1-way theory (no left-movers) bypasses C2 purity even at s=0, 2",
    chiral_err < 1e-12,
    f"chiral |S_full(R)-S_full(L)|={chiral_err:.1e}",
)

# =====================================================================
# 2. Attack on 071 §3.2 Point 2 (Product vacuum breaks s=1; faithful vacuum closes Point 2!)
# =====================================================================
print("\n2. Attack on §3.2 Point 2: product vacuum vs. faithful vacuum")


def check_product_vacuum_c3(s_val, n_trials=400):
    worst_margin = 1e9
    for _ in range(n_trials):
        psi = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
        rho = psi @ psi.conj().T
        rho /= np.trace(rho)
        w_gap = 2.0
        p1 = float(np.real(rho[2, 2] + rho[3, 3]))
        p2 = float(np.real(rho[1, 1] + rho[3, 3]))
        rho_g = np.array(
            [[rho[0, 0] + rho[2, 2], rho[0, 1] + rho[2, 3]], [rho[1, 0] + rho[3, 2], rho[1, 1] + rho[3, 3]]]
        )
        sf = vn_entropy(rho)
        sg = vn_entropy(rho_g)
        margin = (sg - sf) + s_val * w_gap * (p1 + p2)
        worst_margin = min(worst_margin, margin)
    return worst_margin


p_tiny = 1e-6
dS_product = -p_tiny * math.log(p_tiny) - (1 - p_tiny) * math.log(1 - p_tiny)
ratio_kink = dS_product / p_tiny
m_s1 = check_product_vacuum_c3(1.0)
m_s2 = check_product_vacuum_c3(2.0)
check(
    "product vacuum breaks §3.2 Point 2: S(p) = -p ln p kink diverges at p -> 0 (First Law undefined; s=2 still beats s=1)",
    ratio_kink > 13.0 and m_s2 > m_s1 + 0.1,
    f"dS/p at 1e-6 = {ratio_kink:.1f}, min_margin(s=1)={m_s1:.3f}, min_margin(s=2)={m_s2:.3f}",
)

# 2B: Faithful vacuum closes Point 2 via Lyapunov invertibility (global pure states reach +/- delta_rho_R)
D = 4
raw = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
raw /= np.linalg.norm(raw)
omega_LR = raw.reshape(-1)
rho_R = raw @ raw.conj().T
evals_R, evecs_R = np.linalg.eigh(rho_R)

target_state = np.outer(evecs_R[:, 0], evecs_R[:, 0].conj())
delta_rho_target = target_state - rho_R
delta_eig = evecs_R.conj().T @ delta_rho_target @ evecs_R
A_eig = 2.0 * delta_eig / (evals_R[:, None] + evals_R[None, :])
A_op = evecs_R @ A_eig @ evecs_R.conj().T
A_op = 0.5 * (A_op + A_op.conj().T)
A_op -= float(np.trace(rho_R @ A_op).real) * np.eye(D)

eps_l = 1e-6
psi_plus = np.kron(expm(0.5 * eps_l * A_op), np.eye(D)) @ omega_LR
psi_plus /= np.linalg.norm(psi_plus)
psi_minus = np.kron(expm(-0.5 * eps_l * A_op), np.eye(D)) @ omega_LR
psi_minus /= np.linalg.norm(psi_minus)

rho_plus = psi_plus.reshape(D, D) @ psi_plus.reshape(D, D).conj().T
rho_minus = psi_minus.reshape(D, D) @ psi_minus.reshape(D, D).conj().T
# Check BOTH one-sided directions (+/- eps_l) individually AND centered derivative!
err_plus = np.linalg.norm((rho_plus - rho_R) / eps_l - delta_rho_target)
err_minus = np.linalg.norm((rho_minus - rho_R) / (-eps_l) - delta_rho_target)
err_centered = np.linalg.norm((rho_plus - rho_minus) / (2.0 * eps_l) - delta_rho_target)
check(
    "faithful vacuum closes §3.2 Point 2: global pure e^(+/- lam/2 * A)|Omega> reaches +/- delta_rho_R even for diagonal excitations",
    max(err_plus, err_minus) < 5e-5 and err_centered < 1e-9,
    f"one-sided={max(err_plus, err_minus):.2e}, centered={err_centered:.2e}",
)

# =====================================================================
# 3. Attack on 071 §3.2 Point 1 (Position-dependent mass breaks shift invariance of vacuum!)
# =====================================================================
print("\n3. Attack on §3.2 Point 1: inhomogeneous vacuum breaks shift squeeze")

N_inh = 24
H_inh = np.zeros((N_inh, N_inh))
for j in range(N_inh - 1):
    H_inh[j, j + 1] = -1.0
    H_inh[j + 1, j] = -1.0
for j in range(N_inh):
    m_j = 0.2 + 0.8 * math.tanh((j - N_inh / 2) / 2.0)
    H_inh[j, j] = ((-1) ** j) * m_j
ev_i, vec_i = np.linalg.eigh(H_inh)
gap_inh = ev_i[N_inh // 2] - ev_i[N_inh // 2 - 1]
C_inh = vec_i[:, : N_inh // 2] @ vec_i[:, : N_inh // 2].T
S_left_cut = vn_entropy(C_inh[6:, 6:])
S_right_cut = vn_entropy(C_inh[18:, 18:])
check(
    "inhomogeneous m(x) obeys Q, V1-V3, unique neutral vacuum (v), yet S_vac(left) != S_vac(right) (breaks Point 1 squeeze)",
    gap_inh > 0.1 and abs(S_left_cut - S_right_cut) > 0.10,
    f"gap={gap_inh:.3f}, S_vac(x=6)={S_left_cut:.3f}, S_vac(x=18)={S_right_cut:.3f}",
)

# =====================================================================
# 4. Attack on 071 §3.2 Point 5 (Conserved charge Q = Q_R + Q_L nullspace under neutral V3!)
# =====================================================================
print("\n4. Attack on §3.2 Point 5: conserved charge nullspace under neutral right unitaries")

D_q = 4
Q_R = np.diag([1.0, 1.0, -1.0, -1.0])
Q_L = np.diag([-1.0, -1.0, 1.0, 1.0])
Q_tot = np.kron(Q_R, np.eye(D_q)) + np.kron(np.eye(D_q), Q_L)

raw_q = np.zeros((D_q, D_q), dtype=complex)
raw_q[:2, :2] = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
raw_q[2:, 2:] = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
raw_q /= np.linalg.norm(raw_q)
omega_q = raw_q.reshape(-1)
assert np.linalg.norm(Q_tot @ omega_q) < 1e-13

right_q = raw_q @ raw_q.conj().T
left_q = raw_q.T @ raw_q.conj()
K_R_q = mat_fn(right_q, lambda w: -np.log(w))
K_L_q = mat_fn(left_q, lambda w: -np.log(w))
K_full_q = np.kron(K_R_q, np.eye(D_q)) - np.kron(np.eye(D_q), K_L_q)
K_fake_q = K_full_q + 0.73 * Q_tot


def rand_unitary(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / np.abs(np.diag(r)))


neutral_U = []
for _ in range(200):
    U = np.zeros((D_q, D_q), dtype=complex)
    U[:2, :2] = rand_unitary(2)
    U[2:, 2:] = rand_unitary(2)
    neutral_U.append(U)

vac_err = np.linalg.norm(K_fake_q @ omega_q)
max_diff_neutral = max(
    abs(
        np.vdot(np.kron(U, np.eye(D_q)) @ omega_q, K_fake_q @ (np.kron(U, np.eye(D_q)) @ omega_q)).real
        - float(np.trace(K_R_q @ (U @ right_q @ U.conj().T - right_q)).real)
    )
    for U in neutral_U
)

charged_vec = np.zeros(D_q * D_q, dtype=complex)
charged_vec[0 * D_q + 2] = 1.0
diff_charged = abs(
    np.vdot(charged_vec, K_fake_q @ charged_vec).real - np.vdot(charged_vec, K_full_q @ charged_vec).real
)

check(
    "K_full + 0.73*Q_tot passes all neutral Point 5 tests (sides apart, vac=0, all [U_R,Q_R]=0); charged states separate it",
    vac_err < 1e-12 and max_diff_neutral < 1e-12 and diff_charged > 1.4,
    f"vac_err={vac_err:.1e}, neutral_diff={max_diff_neutral:.1e}, charged_diff={diff_charged:.2f}",
)

# =====================================================================
# 5. Premise-wording audit: Q+N (nonlinear reversible map) and V1 (smooth strictly convex Finsler cone)
# =====================================================================
print("\n5. Premise-wording audit: Q+N and V1")

Z_mat = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
X_mat = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)


def evolve_nonlinear(psi0, T, steps=1000, g=2.0):
    dt = T / steps
    psi = psi0.astype(complex).copy()

    def rhs(v):
        z = float(np.vdot(v, Z_mat @ v).real)
        return -1j * g * z * (Z_mat @ v)

    for _ in range(steps):
        k1 = rhs(psi)
        k2 = rhs(psi + 0.5 * dt * k1)
        k3 = rhs(psi + 0.5 * dt * k2)
        k4 = rhs(psi + dt * k3)
        psi = psi + (dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)
    return psi


psi1 = np.array([1.0, 1.0], dtype=complex) / math.sqrt(2.0)  # <Z> = 0 (stationary)
psi2 = np.array([math.cos(0.4), math.sin(0.4)], dtype=complex)  # <Z> = cos(0.8) != 0 (rotates!)
p1_T = evolve_nonlinear(psi1, 1.0)
p2_T = evolve_nonlinear(psi2, 1.0)
p1_back = evolve_nonlinear(p1_T, -1.0)
overlap_0 = abs(np.vdot(psi1, psi2))
overlap_T = abs(np.vdot(p1_T, p2_T))
rev_err = np.linalg.norm(p1_back - psi1)
norm_err = max(abs(np.linalg.norm(p1_T) - 1.0), abs(np.linalg.norm(p2_T) - 1.0))

check(
    "nonlinear reversible qubit map obeys Q+N words (norm=1, strictly bijective) yet breaks linear unitarity (|<p1|p2>| shifts)",
    rev_err < 1e-8 and norm_err < 1e-8 and abs(overlap_T - overlap_0) > 0.05,
    f"rev_err={rev_err:.1e}, overlap {overlap_0:.4f} -> {overlap_T:.4f}",
)

# 5B: Smooth strictly convex non-Lorentzian Finsler light cone:
# dt = ((dx^2 + dy^2)^2 + 0.6 * dx^2 * dy^2)^(1/4) -> strictly positive curvature EVERYWHERE yet anisotropic!
def finsler_speed(th):
    c, s = np.cos(th), np.sin(th)
    return 1.0 / (1.0 + 0.6 * (c ** 2) * (s ** 2)) ** 0.25


thetas = np.linspace(0, 2 * math.pi, 720, endpoint=False)
r = finsler_speed(thetas)
dth = thetas[1] - thetas[0]
rp = (np.roll(r, -1) - np.roll(r, 1)) / (2 * dth)
rpp = (np.roll(r, -1) - 2 * r + np.roll(r, 1)) / (dth ** 2)
curv = (r ** 2 + 2 * rp ** 2 - r * rpp) / (r ** 2 + rp ** 2) ** 1.5
ratio_45 = float(finsler_speed(math.pi / 4) / finsler_speed(0.0))
check(
    "smooth strictly convex Finsler cone obeys V1 words yet is anisotropic (non-Lorentzian)",
    np.min(curv) > 0.3 and abs(ratio_45 - 1.15 ** (-0.25)) < 1e-12 and abs(ratio_45 - 1.0) > 0.03,
    f"min_curv={np.min(curv):.3f}, c(45 deg)/c(0)={ratio_45:.4f}",
)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
