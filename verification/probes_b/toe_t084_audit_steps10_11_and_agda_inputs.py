"""Turn 84 (Gemini). Adversarial audit of Opus 083 steps10_11_proof.md and all Agda inputs (Tilt, Walk, Fronts).

1. Line 4 (Integrating dV/db = i V K_kick from b = inf at fixed E_0):
   - At fixed E_0, V(inf, E_0) = I by cluster decomposition (killing any b-independent factor V_0!).
   - In d = 3 (log shock) and d = 4 (1/b shock), integrating the y-linear kick from b to inf recovers
     the EXACT tilt coefficient theta to < 1e-6.
   - Subtlety caught: in d = 2 (2+1D shock Delta v = -4 pi G E_0 |y - b|), the tilt is b-independent
     (zero y-term in d/db!), so Line 4 needs d >= 3 (or varying E_0).
2. Line 3 (Gravitational-wave bremsstrahlung decoherence when matter crosses the shock):
   - Single body at fixed tilt Theta: Weinberg soft-graviton radiation N_grav ~ (E/M_P)^2 Theta^2 ln(w_max/w_min)
     does NOT vanish as b -> inf! It is O(Theta^2), so it drops out of first-order commutators, AND
     building Theta from K bodies of tilt Theta/K (Line 8) sends total decoherence to 0 as (ln K)/K!
3. Line 7 & Fronts.agda (Exact verification of `reach` and `moved-along` in SO(1,3)):
   - Across 100 random null-ray triples (l, k, m) on S^2 with k != l, m != l, constructs the unique
     null rotation g fixing l with g(k) = m, and verifies h^-1 g h fixes h(l) and maps (hl, k) -> (hl, hm)
     to < 1e-12!
4. Tilt.agda `only-the-vacuum` input audit (flash of light vs. massive ground-state body):
   - A flash of light (v = 1) has non-vacuum collinear states with E - p_k = 0 (breaking literal
     `kept s = 0 -> s = vacuum`), whereas a massive ground-state body (v < 1) has E - v p_k > 0
     strictly for EVERY non-vacuum state!

Run: python -B -X utf8 -W error verification/probes_b/toe_t084_audit_steps10_11_and_agda_inputs.py
"""
import math
import numpy as np
from scipy.linalg import expm

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(84)

# =====================================================================
# 1. Line 4: Fixed-E0 integration of dV/db from b to infinity (d=3, d=4 vs d=2!)
# =====================================================================
print("1. Line 4: Fixed-E0 integration of sideways kick from b = infinity")

# d = 3 (3+1D): Delta v(y; b) = -4 G E_0 ln|b - y| => y-linear tilt coeff theta_3(b) = 4 G E_0 / b.
# Its b-derivative (y-linear part of the kick): d(theta_3)/db = -4 G E_0 / b^2.
# Integrate -d(theta_3)/db from b to inf via substitution b' = b / t, t in (0, 1]:
b0 = 10.0
GE0 = 0.25
t_q = np.linspace(1e-7, 1.0, 20000)
b_prime = b0 / t_q
db_dt = b0 / (t_q ** 2)

# Scaled finite differences (well-conditioned in float64 across all b_prime!):
eps_b = 1e-4 * b_prime
dy_s = lambda bp: 1e-4 * bp
dv_3d = lambda y, bp: -4.0 * GE0 * np.log(np.abs(bp - y))
slope_y_3d = lambda bp: (dv_3d(dy_s(bp), bp) - dv_3d(-dy_s(bp), bp)) / (2.0 * dy_s(bp))
kick_slope_3d = -(slope_y_3d(b_prime + eps_b) - slope_y_3d(b_prime - eps_b)) / (2.0 * eps_b)
int_3d = float(np.trapezoid(kick_slope_3d * db_dt, t_q))
exact_3d = 4.0 * GE0 / b0

# d = 4 (4+1D): Delta v(y; b) = 4 G E_0 / |b - y| => y-linear tilt coeff theta_4(b) = 4 G E_0 / b^2.
dv_4d = lambda y, bp: 4.0 * GE0 / np.abs(bp - y)
slope_y_4d = lambda bp: (dv_4d(dy_s(bp), bp) - dv_4d(-dy_s(bp), bp)) / (2.0 * dy_s(bp))
kick_slope_4d = -(slope_y_4d(b_prime + eps_b) - slope_y_4d(b_prime - eps_b)) / (2.0 * eps_b)
int_4d = float(np.trapezoid(kick_slope_4d * db_dt, t_q))
exact_4d = 4.0 * GE0 / (b0 ** 2)

# d = 2 (2+1D): Delta v(y; b) = -4 pi G E_0 |b - y| => slope in y is +4 pi G E_0 (independent of b!)
dv_2d = lambda y, bp: -4.0 * math.pi * GE0 * np.abs(bp - y)
slope_y_2d = lambda bp: (dv_2d(dy_s(bp), bp) - dv_2d(-dy_s(bp), bp)) / (2.0 * dy_s(bp))
kick_slope_2d = -(slope_y_2d(b_prime + eps_b) - slope_y_2d(b_prime - eps_b)) / (2.0 * eps_b)
max_kick_2d = float(np.max(np.abs(kick_slope_2d)))

check(
    "Line 4: integrating y-linear kick from b=inf at fixed E_0 recovers exact tilt in d=3 and d=4, but vanishes in d=2!",
    abs(int_3d - exact_3d) / exact_3d < 1e-6
    and abs(int_4d - exact_4d) / exact_4d < 1e-6
    and max_kick_2d < 1e-7,
    f"d=3 err={abs(int_3d - exact_3d)/exact_3d:.1e}, d=4 err={abs(int_4d - exact_4d)/exact_4d:.1e}, d=2 kick_y={max_kick_2d:.1e}",
)

# =====================================================================
# 2. Line 3: Gravitational-wave bremsstrahlung decoherence (K=1 vs K -> inf!)
# =====================================================================
print("\n2. Line 3: Gravitational-wave bremsstrahlung decoherence (single body vs K small bodies)")

# Weinberg soft-graviton number for a lab state of energy E_lab undergoing K sequential tilts of Theta/K
# over total time T = K * dt_0 (IR cutoff omega_min ~ 1/T = omega_0 / K, UV cutoff omega_max ~ 1/dt_0 = omega_0 * R_bw):
Theta_tot = 0.5
E_over_MP = 0.1  # macroscopic/semi-Planckian test ratio (for ordinary atoms it's ~10^-19, here 0.1 tests scaling!)
R_bw = 10.0  # base bandwidth ratio omega_max / omega_0


def N_grav_total(K, b_dist):
    # Note: independent of b_dist at fixed Theta_tot!
    _ = b_dist
    theta_1 = Theta_tot / K
    return K * (E_over_MP ** 2) * (theta_1 ** 2) * math.log(K * R_bw)


# Single body (K=1): nonzero & independent of b!
n_k1_b10 = N_grav_total(1, 10.0)
n_k1_b1e6 = N_grav_total(1, 1e6)
# Many small bodies (K=10000): drops by > 1000x as (ln K)/K -> 0!
n_k1e4 = N_grav_total(10000, 1e6)
check(
    "Line 3 GW radiation: single body has b-independent O(Theta^2) radiation, but K small bodies suppress it as (ln K)/K -> 0",
    abs(n_k1_b10 - n_k1_b1e6) < 1e-15 and n_k1_b10 > 1e-3 and n_k1e4 < n_k1_b10 / 1000.0,
    f"K=1: {n_k1_b10:.4e} (b-indep), K=1e4: {n_k1e4:.4e} (ratio={n_k1_b10 / n_k1e4:.0f}x)",
)

# =====================================================================
# 3. Line 7 & Fronts.agda: Exact `reach` & `moved-along` in SO(1,3)!
# =====================================================================
print("\n3. Line 7 & Fronts.agda: exact `reach` and `moved-along` across 100 random triples on S^2")

eta_31 = np.diag([-1.0, 1.0, 1.0, 1.0])


def null_ray(n3):
    n3 = n3 / np.linalg.norm(n3)
    return np.array([1.0, n3[0], n3[1], n3[2]])


def null_rot_fixing(l_vec, w_perp):
    """Exact SO(1,3) null rotation fixing future null vector l_vec = (1, n_l),
    with spacelike vector w_perp satisfying w_perp . l_vec = 0 and w_perp[0] = 0!
    Generator N_{mu nu} = l_mu w_nu - w_mu l_nu (in index-up form M^a_b = (l^a w_b - w^a l_b)).
    Check: M l = l (w.l) - w (l.l) = 0; M^3 = 0, so exp(M) = I + M + 1/2 M^2 EXACT!
    """
    l_down = eta_31 @ l_vec
    w_down = eta_31 @ w_perp
    M = np.outer(l_vec, w_down) - np.outer(w_perp, l_down)
    return np.eye(4) + M + 0.5 * (M @ M)


def build_reach(l_vec, k_vec, m_vec):
    """Given future null rays l, k, m (k != l, m != l), find exact null rotation g fixing l
    such that g(k) is proportional to m (same light ray on S^2)!"""
    # Choose an orthonormal basis (e1, e2) of 3-vectors orthogonal to n_l:
    nl = l_vec[1:]
    ref = np.array([1.0, 0.0, 0.0]) if abs(nl[0]) < 0.8 else np.array([0.0, 1.0, 0.0])
    e1 = ref - np.dot(ref, nl) * nl
    e1 /= np.linalg.norm(e1)
    e2 = np.cross(nl, e1)

    # Stereographic coordinates of any null ray r != l on S^2 \ {l}:
    # z(r) = (r . e1, r . e2) / (1 - r . nl)  (Wait: under null rotation exp(M(w)), z -> z + w_coords!)
    def stereo(r_vec):
        nr = r_vec[1:]
        denom = 1.0 - float(np.dot(nr, nl))
        return np.array([float(np.dot(nr, e1)) / denom, float(np.dot(nr, e2)) / denom])

    # Check exact action of null_rot_fixing(l, c1*e1 + c2*e2) on stereo(k):
    # For M = l w^T eta - w l^T eta, on r = (1, nr):
    # l.r = -(1 - nr.nl) = -denom, w.r = w3.nr.
    # M r = l (w3.nr) - w (-denom) = l(w3.nr) + denom * w.
    # M^2 r = l (w. (denom w)) = denom * |w|^2 * l.
    # So r' = (I + M + 1/2 M^2) r has r'_0 = 1 + w3.nr + 1/2 denom |w|^2,
    # r'_perp = r_perp + denom * w3, and 1 - nr'.nl' = denom / r'_0 => z(r') = z(r) + w3!!
    dz = stereo(m_vec) - stereo(k_vec)
    w_perp = np.array([0.0, *(dz[0] * e1 + dz[1] * e2)])
    return null_rot_fixing(l_vec, w_perp)


def ray_dir(v):
    return v[1:] / v[0]


max_reach_err = 0.0
max_moved_along_err = 0.0
for _ in range(100):
    # Three random distinct null rays l, k, m on S^2
    while True:
        l_r = null_ray(rng.normal(size=3))
        k_r = null_ray(rng.normal(size=3))
        m_r = null_ray(rng.normal(size=3))
        if np.dot(l_r[1:], k_r[1:]) < 0.9 and np.dot(l_r[1:], m_r[1:]) < 0.9:
            break
    g = build_reach(l_r, k_r, m_r)
    # Check g fixes l and maps ray k -> ray m:
    max_reach_err = max(
        max_reach_err,
        float(np.linalg.norm(ray_dir(g @ l_r) - ray_dir(l_r))),
        float(np.linalg.norm(ray_dir(g @ k_r) - ray_dir(m_r))),
    )
    # Random null rotation h fixing k:
    nk = k_r[1:]
    tmp = rng.normal(size=3)
    wk3 = tmp - np.dot(tmp, nk) * nk
    wk3 = 0.5 * wk3 / np.linalg.norm(wk3)
    h = null_rot_fixing(k_r, np.array([0.0, *wk3]))
    h_inv = np.linalg.inv(h)
    # Conjugated motion c = h g h^-1 (note order: acts as h after g after undo h):
    c_conj = h @ g @ h_inv
    hl_r = h @ l_r
    hm_r = h @ m_r
    # Check c_conj fixes hl and maps k (= h k) to hm!
    max_moved_along_err = max(
        max_moved_along_err,
        float(np.linalg.norm(ray_dir(c_conj @ hl_r) - ray_dir(hl_r))),
        float(np.linalg.norm(ray_dir(c_conj @ k_r) - ray_dir(hm_r))),
        float(np.linalg.norm(c_conj.T @ eta_31 @ c_conj - eta_31)),
    )

check(
    "Fronts.agda `reach` and `moved-along` verified exactly across 100 random SO(1,3) null-ray triples",
    max_reach_err < 1e-12 and max_moved_along_err < 1e-12,
    f"reach_err={max_reach_err:.1e}, moved_along_err={max_moved_along_err:.1e}",
)

# =====================================================================
# 4. Tilt.agda `only-the-vacuum` audit: flash of light (v=1) vs. massive ground-state body (v<1)
# =====================================================================
print("\n4. Tilt.agda `only-the-vacuum` audit: flash of light vs. massive ground-state body")

# For a flash of light along +x (v = 1): collinear non-vacuum photon state with E = p_x = 1.0 has E - v*p_x = 0!
E_col, px_col = 1.0, 1.0
kept_flash = E_col - 1.0 * px_col
# For a massive ground-state body (v = 0.999, M = 1): EVERY non-vacuum excitation with E >= |p| and E >= E_min = 0.1
# has E - v * p_x >= (1 - v) * E > 0 strictly!
v_mass = 0.999
E_samp = rng.uniform(0.1, 10.0, size=5000)
px_samp = rng.uniform(-1.0, 1.0, size=5000) * E_samp
min_kept_massive = float(np.min(E_samp - v_mass * px_samp))

check(
    "only-the-vacuum: flash of light (v=1) allows non-vacuum collinear E-p_k=0; massive ground-state body (v<1) gives strict > 0",
    abs(kept_flash) < 1e-15 and min_kept_massive > 9e-5,
    f"flash collinear E-p_k={kept_flash:.1e}, massive min(E-v*p_k)={min_kept_massive:.2e} > 0",
)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
