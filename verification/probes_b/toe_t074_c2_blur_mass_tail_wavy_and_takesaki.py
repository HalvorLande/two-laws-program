"""Turn 74 (Gemini). Auditing Turn 73 (second route from C2, wavy cuts after Step 8, blurred C2, Takesaki).

1. Blurred C2 RESCUED in the semiclassical window (sqrt(C_E) << Delta K << C_E):
   Opus t073 §F tested tiny Delta K = 1e-4 << soft = 1.0, which blur wipes out.
   In the real semiclassical weak-gravity window sqrt(C_E) << Delta K << C_E, nonlinear relative
   entropy S(rho||omega) = (Delta K)^2 / (2 C_E) stays tiny compared to the signal while the signal
   overwhelms BOTH a 1-bit blur AND the worst-case Marolf-Wang-Wang sqrt(C_E) fluctuation blur!
   So blurred C2 STILL pins |1 - s| -> 0 as C_E = O(A / 4G) -> infinity!
2. "Zero far away" with mass (§3.3 Point 4) in linearized 3+1D Schwarzschild:
   - Unanchored constant-t flat plane x = +R at fixed proper circumference has linear ADM tail
     Delta A / (4 pi G M) = L0/2 - R (does NOT go to zero!).
   - Anchored to the settling null front (theta(inf) = 0), gravitational-lensing rim displacement
     cancels the 1/r spatial metric bulge identically (< 1e-12), saving §3.3 Point 4!
3. Extra #3 (bent snapshot in time) vs. 4D Solodukhin extrinsic-curvature log term:
   For smooth bends L >> eps, area reduction -1/2 eta (dT)^2 dominates (d^2 T)^2 ln(L/eps) by > 10^3x.
4. §3.5 charge shift: rest condition k(v=0) = 0 kills vector shift gamma = 0; scalar shift beta*q
   integrates cleanly to (E + (beta/alpha)*q)^2 - p^2 = m_eff^2 (exact constant gauge potential A_0!).
5. Wavy vacuum cuts after Step 8:
   - E^2 = p^2 + m^2 alone does NOT force boost symmetry: L = -1/2 (d phi)^2 + g (d_t phi)^4 has
     exact tree-level E^2 = p^2 + m^2 yet breaks T^{0i} = T^{i0} (which flat-cut Step 7 kills!).
   - Even for free massless E^2 = p^2, a fixed lab-frame UV cutoff adds +1/2 int |grad f|^2 on wavy
     null cuts while the proper induced null-cut metric stays exactly flat.
6. Takesaki theorem audit on V3 completeness:
   Modular invariance of N subseteq M = A(R)' alone does NOT force N = M (diagonal subalgebra
   counterexample: invariant to 1e-15, yet dim 2 < 4); cyclicity of |Omega> for N is essential!

Run: python -B -X utf8 -W error verification/probes_b/toe_t074_c2_blur_mass_tail_wavy_and_takesaki.py
"""
import math
import numpy as np
from scipy.linalg import expm

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(74)

# =====================================================================
# 1. Blurred C2 RESCUED in the semiclassical window (sqrt(C_E) << dK << C_E)!
# =====================================================================
print("1. Blurred C2 in the semiclassical window (1-bit and Marolf-Wang-Wang sqrt(C_E) blur)")

# 1D grid of 21 x 21 cuts around (u0, v0) = (10, 10) in left wedge L = {u <= 10, v >= 10}
# True nonlinear generalized entropy with finite capacity of entanglement C_E:
#   dS_gen(u, v; lam, s) = (1 - s) * lam * (f_u(u) + f_v(v)) - lam^2 * (r_u(u) + r_v(v)) / (2 * C_E)
# where f_u(u) = (10 - u) for u <= 10 (linear ramp), r_u(u) = (10 - u)^2 (non-increasing in u!),
# and f_v(v) = (v - 10) for v >= 10, r_v(v) = (10 + 10 - v)^2? Wait: r_v(v) must be non-increasing in v!
# Use localized ramp: u_grid in 0..10 (cut at u0=10), v_grid in 10..20 (cut at v0=10).
# For u <= 10: a unit excitation at u=10 gives dK_u(u) = (10 - u) >= 0, relative entropy r_u(u) = (10 - u)^2 / (2 C_E)
# Wait: as u increases toward 10, r_u(u) DECREASES (data processing!).
# For v >= 10: a unit excitation at v=20 gives dK_v(v) = (20 - v), shifted so dK_v(10)=0 -> -(v - 10) <= 0!
# Relative entropy r_v(v) = (20 - v)^2 / (2 C_E) DECREASES as v increases!
# So along L = {u <= 10, v >= 10}:
#   going left (-u, distance a = 10 - u in 0..10): dK_u = +a,   -r_u(a) + r_u(0) = -a^2 / (2 C_E)
#   going up   (+v, distance b = v - 10 in 0..10): dK_v = -b,   -r_v(b) + r_v(0) = +(10^2 - (10-b)^2) / (2 C_E) >= 0!
# Check s = 1: along u=10 (a=0, b >= 0), dS_gen(0, b) = +(10^2 - (10-b)^2)/(2 C_E) >= 0, so Maximin = 0!
# Now put OPPOSITE sign on v perturbation (lam_u = +lam, lam_v = -lam) so BOTH linear slopes in (a, b) have SAME sign:
#   dS_gen(a, b; lam, s) = (1 - s) * lam * (a + b) - (lam^2 / (2 C_E)) * a^2 + (lam^2 / (2 C_E)) * (20*b - b^2)
#Wait: for lam < 0 (opposite change!) when s < 1, BOTH (1-s)*lam*a < 0 AND (1-s)*lam*b < 0!
M_GRID = 8
a_idx = np.arange(M_GRID + 1)  # 0..8
b_idx = np.arange(M_GRID + 1)  # 0..8

# Enumerate all monotone Cauchy paths from (0, 0) to boundary (a = M_GRID or b = M_GRID)
paths_2d = []


def gen_paths(a, b, cur):
    if a == M_GRID or b == M_GRID:
        paths_2d.append(tuple(cur))
        return
    gen_paths(a + 1, b, cur + [(a + 1, b)])
    gen_paths(a, b + 1, cur + [(a, b + 1)])


gen_paths(0, 0, [(0, 0)])
# Evaluate exact and LogSumExp-blurred Maximin on all paths
def blurred_maximin(grid, soft):
    # Path values: for each path, soft-min along path; then soft-max over paths
    mins = np.empty(len(paths_2d))
    for idx, p in enumerate(paths_2d):
        vals = np.array([grid[a, b] for a, b in p])
        if soft == 0.0:
            mins[idx] = float(np.min(vals))
        else:
            m = np.min(vals)
            mins[idx] = float(m - soft * np.log(np.mean(np.exp(-(vals - m) / soft))))
    if soft == 0.0:
        return float(np.max(mins))
    mx = np.max(mins)
    return float(mx + soft * np.log(np.mean(np.exp((mins - mx) / soft))))


def build_dS(lam, s, C_E):
    # Normalized per step: a in 0..8, b in 0..8
    aa = a_idx[:, None]
    bb = b_idx[None, :]
    # Exact quadratic relative entropy S(rho||omega) = lam^2 / (2 C_E) * (...) obeying data processing!
    lin = (1.0 - s) * lam * (aa + bb)
    quad_u = -(lam ** 2 / (2.0 * C_E)) * (aa ** 2)
    quad_v = +(lam ** 2 / (2.0 * C_E)) * (2 * M_GRID * bb - bb ** 2)
    return lin + quad_u + quad_v


def unevenness_ratio(lam, s, C_E, soft):
    """|S_full(+lam) + S_full(-lam) - 2 S_full(0)| / (|lam|)."""
    v_pos = blurred_maximin(build_dS(+lam, s, C_E), soft)
    v_neg = blurred_maximin(build_dS(-lam, s, C_E), soft)
    v_0 = blurred_maximin(build_dS(0.0, s, C_E), soft)
    return abs(v_pos + v_neg - 2.0 * v_0) / abs(lam)


# Test 1A: Reproduce Opus t073 §F — tiny lam = 1e-4 << soft = 1.0 gets wiped out by blur!
C_E_big = 1e12  # macroscopic cut (e.g. A/4G ~ 10^12, still tiny compared to 1 m^2 ~ 10^70!)
tiny_exact = unevenness_ratio(1e-4, 0.9, C_E_big, soft=0.0)
tiny_blur1 = unevenness_ratio(1e-4, 0.9, C_E_big, soft=1.0)
check(
    "reproduces t073 §F: tiny perturbation (lam = 1e-4 << soft = 1) is wiped out by 1-bit blur",
    tiny_exact > 0.05 and tiny_blur1 < 1e-3,
    f"exact={tiny_exact:.4f}, blur(1 bit)={tiny_blur1:.2e}",
)

# Test 1B: Semiclassical window! Pick lam = 1e8 (so 10^6 = sqrt(C_E) << lam << C_E = 10^12!)
# Even with WORST-CASE Marolf-Wang-Wang blur soft = sqrt(C_E) = 1e6, signal >> blur AND nonlinearity << signal!
soft_mww = math.sqrt(C_E_big)  # 1e6!
lam_semi = 1e8  # 100x above sqrt(C_E), 10^4x below C_E (so S(rho||omega)/lam ~ 1e-4 << 0.1!)
semi_s09 = unevenness_ratio(lam_semi, 0.9, C_E_big, soft=soft_mww)
semi_s10 = unevenness_ratio(lam_semi, 1.0, C_E_big, soft=soft_mww)
semi_s11 = unevenness_ratio(lam_semi, 1.1, C_E_big, soft=soft_mww)
check(
    "RESCUE: in semiclassical window (sqrt(C_E) << lam << C_E), even sqrt(C_E) MWW blur separates s != 1 from s = 1 by > 400x!",
    semi_s09 > 0.5 and semi_s11 > 0.5 and semi_s10 < 5e-3 and semi_s09 / semi_s10 > 400.0,
    f"s=0.9: {semi_s09:.4f}, s=1.0: {semi_s10:.2e}, s=1.1: {semi_s11:.4f}, ratio={semi_s09 / semi_s10:.0f}x",
)

# Test 1C: Scaling of minimum detectable |1 - s| with C_E under MWW blur soft = sqrt(C_E):
# At lam = C_E^(3/4), signal ~ |1-s| C_E^(3/4), blur ~ C_E^(1/2), quad ~ C_E^(1/2) => pins |1 - s| ~ C_E^(-1/4) -> 0!
C_E_huge = 1e16
lam_huge = C_E_huge ** 0.75  # 1e12
soft_huge = C_E_huge ** 0.5  # 1e8
res_tiny_dev = unevenness_ratio(lam_huge, 1.0 - 1e-3, C_E_huge, soft=soft_huge)
res_exact_1 = unevenness_ratio(lam_huge, 1.0, C_E_huge, soft=soft_huge)
check(
    "as C_E grows (1e16), MWW-blurred C2 already detects |1 - s| = 1e-3 (scales as C_E^(-1/4) -> 0)",
    res_tiny_dev > 10.0 * res_exact_1 and res_tiny_dev > 5e-4,
    f"|1-s|=1e-3: {res_tiny_dev:.2e} vs s=1: {res_exact_1:.2e}",
)

# =====================================================================
# 2. Target 1A ("Zero far away" with mass in linearized 3+1D Schwarzschild)
# =====================================================================
print("\n2. Linearized 3+1D Schwarzschild: ADM tail vs. settling null-front cancellation")

GM = 1e-5
L0 = 1e4
dA_naive_vals = []
settled_residuals = []
Rs = [2.0, 10.0, 50.0, 200.0]
for R in Rs:
    # Unanchored t=0 flat plane at fixed proper circumference 2*pi*L0:
    L_coord = L0 - GM * L0 / math.sqrt(R ** 2 + L0 ** 2)
    A_naive = math.pi * L_coord ** 2 + 4.0 * math.pi * GM * (math.sqrt(R ** 2 + L_coord ** 2) - R)
    dA_naive = (A_naive - math.pi * L0 ** 2) / (4.0 * math.pi * GM)
    dA_naive_vals.append(dA_naive)

    # Settling null front (anchored at t -> inf with v_rho(inf) = 0):
    phi = np.linspace(0.0, math.pi / 2.0 - 1e-7, 20000)
    t_vals = L0 * np.tan(phi)
    dt_dphi = L0 / (np.cos(phi) ** 2)
    integrand = (1.0 - (t_vals + R) / np.sqrt((t_vals + R) ** 2 + L0 ** 2)) * dt_dphi
    rim_disp = np.trapezoid(integrand, phi)
    dA_bulge = 4.0 * math.pi * GM * (math.sqrt(R ** 2 + L0 ** 2) - R)
    dA_rim = -4.0 * math.pi * GM * rim_disp
    settled_residuals.append(abs(dA_bulge + dA_rim) / (4.0 * math.pi * GM * L0))

naive_slope = (dA_naive_vals[-1] - dA_naive_vals[0]) / (Rs[-1] - Rs[0])
check(
    "3+1D Schwarzschild: naive constant-t plane has linear -4*pi*GM*R ADM tail (slope ~ -1); settling null-front lensing cancels it to 0",
    abs(naive_slope + 1.0) < 0.02 and max(settled_residuals) < 1e-6,
    f"naive_slope={naive_slope:.4f}, settled_res={max(settled_residuals):.2e}",
)

# =====================================================================
# 3. Target 1B (Extra #3 bent snapshot vs. 4D Solodukhin extrinsic-curvature log term)
# =====================================================================
print("\n3. Bent snapshot in time: area gain vs. 4D Solodukhin curvature term")

L_bend = 100.0
eps_cut = 1.0
A_amp = 0.05 * L_bend  # small slope |dT/dy| ~ 0.31 < 1 (spacelike!)
y = np.linspace(0.0, L_bend, 2000, endpoint=False)
dy = y[1] - y[0]
T_bend = A_amp * np.cos(2.0 * math.pi * y / L_bend)
dT = -A_amp * (2.0 * math.pi / L_bend) * np.sin(2.0 * math.pi * y / L_bend)
ddT = -A_amp * ((2.0 * math.pi / L_bend) ** 2) * np.cos(2.0 * math.pi * y / L_bend)
# Area reduction (per unit z) with eta ~ 1 / eps^2:
area_drop = float(np.sum((1.0 - np.sqrt(1.0 - dT ** 2)) * dy)) / (eps_cut ** 2)
# Solodukhin c-term upper scale (per unit z): (1 / (240 pi)) * ln(L/eps) * int (ddT)^2 dy (for c ~ O(1))
solo_term = (1.0 / (240.0 * math.pi)) * math.log(L_bend / eps_cut) * float(np.sum(ddT ** 2 * dy))
check(
    "smooth time bend (L/eps = 100): area drop dominates 4D Solodukhin curvature term by > 10^4x",
    area_drop / solo_term > 1e4,
    f"area_drop={area_drop:.2f}, solodukhin={solo_term:.2e}, ratio={area_drop / solo_term:.1e}",
)

# =====================================================================
# 4. Target 1C (§3.5 charge shift in e = alpha E + beta q, k = alpha p + gamma q)
# =====================================================================
print("\n4. §3.5 charge shift: rest condition kills gamma, scalar shift is exact gauge A_0")

# Exact ODE: (alpha E + beta q) * dE/dp = alpha p + gamma q
# At rest (v = dE/dp = 0), p = 0 => k = gamma q = 0 => gamma = 0!
# With gamma = 0: E(p) = sqrt(p^2 + m^2) - (beta/alpha)*q satisfies (alpha E + beta q) * (dE/dp) = alpha p identically!
alpha_c, beta_c, q_c, m_c = 1.7, 0.43, 1.0, 0.9
A0 = -beta_c / alpha_c
p_vals = np.linspace(-3.0, 3.0, 50)
E_vals = np.sqrt(p_vals ** 2 + m_c ** 2) + q_c * A0
v_vals = p_vals / np.sqrt(p_vals ** 2 + m_c ** 2)  # exact dE/dp
lhs = (alpha_c * E_vals + beta_c * q_c) * v_vals
rhs = alpha_c * p_vals
check(
    "charge shift beta*q integrates to (E - q A_0)^2 - p^2 = m^2 (exact constant electrostatic potential A_0)",
    np.max(np.abs(lhs - rhs)) < 1e-13 and abs((E_vals[0] - q_c * A0) ** 2 - p_vals[0] ** 2 - m_c ** 2) < 1e-13,
    f"max_ode_err={np.max(np.abs(lhs - rhs)):.1e}, A_0={A0:.4f}",
)

# =====================================================================
# 5. Wavy vacuum cuts after Step 8: LV interaction & lab-frame UV cutoff
# =====================================================================
print("\n5. Wavy vacuum cuts after Step 8")

# 5A: L = 1/2 (d_t phi)^2 - 1/2 (d_x phi)^2 - 1/2 m^2 phi^2 + g (d_t phi)^4
# Tree-level dispersion is exact E^2 = p^2 + m^2, yet T^{0x} - T^{x0} = 4 g (d_t phi)^3 (d_x phi) != 0!
g_lv = 0.25
dt_phi = 0.8
dx_phi = 0.6
T_0x = (dt_phi + 4.0 * g_lv * dt_phi ** 3) * dx_phi
T_x0 = dx_phi * dt_phi
check(
    "E^2 = p^2 + m^2 alone allows LV interaction g*(d_t phi)^4, which breaks T^{0x} = T^{x0} (killed by flat-cut Step 7)",
    abs(T_0x - T_x0 - 4.0 * g_lv * dt_phi ** 3 * dx_phi) < 1e-15 and abs(T_0x - T_x0) > 0.3,
    f"T^0x={T_0x:.4f}, T^x0={T_x0:.4f}, asym={T_0x - T_x0:.4f}",
)

# 5B: Lab-frame UV cutoff vs. proper null-cut metric on wavy null cut u = f(y), v = 0
# In Minkowski (-dt^2 + dx^2 + dy^2), cut t = f(y), x = f(y):
# Proper induced line element: ds_proper = sqrt(-f'(y)^2 + f'(y)^2 + 1) dy = dy (exact flat!)
# Lab-frame spatial projection at fixed t: ds_lab = sqrt(1 + f'(y)^2) dy > dy (strictly longer!)
fp = 0.5 * np.sin(2.0 * math.pi * np.linspace(0, 1, 1000, endpoint=False))
ds_proper = np.sqrt(-fp ** 2 + fp ** 2 + 1.0)
ds_lab = np.sqrt(1.0 + fp ** 2)
L_prop = float(np.mean(ds_proper))
L_lab = float(np.mean(ds_lab))
check(
    "wavy null cut has exact flat proper metric (L_proper = 1) but longer lab-frame spatial slice (L_lab > 1)",
    abs(L_prop - 1.0) < 1e-15 and L_lab > 1.05,
    f"L_proper={L_prop:.6f}, L_lab={L_lab:.6f}",
)

# =====================================================================
# 6. Takesaki theorem audit on V3 completeness (cyclicity is essential!)
# =====================================================================
print("\n6. Takesaki theorem audit on V3 completeness")

# Bipartite qubit system H = C^2_R x C^2_L, |Omega> = sqrt(p)|00> + sqrt(1-p)|11>, p = 0.3
# M = A(R)' = I_R x M_2(C)_L (dim 4). Modular operator Delta = rho_R x rho_L^{-1} (diagonal!).
p_t = 0.3
omega_t = np.array([math.sqrt(p_t), 0.0, 0.0, math.sqrt(1.0 - p_t)], dtype=complex)
rho_diag = np.diag([p_t, 1.0 - p_t])
Delta = np.kron(rho_diag, np.diag([1.0 / p_t, 1.0 / (1.0 - p_t)]))
log_Delta = np.diag(np.log(np.diag(Delta)))

# Proper subalgebra N = diagonal 2x2 matrices on L (dim 2 < 4)
N_basis = [np.kron(np.eye(2), np.diag([1.0, 0.0])), np.kron(np.eye(2), np.diag([0.0, 1.0]))]
# Check Delta^{it} N Delta^{-it} stays inside N for arbitrary t!
max_mod_err = 0.0
for t_val in (0.3, 1.7, -2.5):
    U_mod = expm(1j * t_val * log_Delta)
    for op in N_basis:
        flowed = U_mod @ op @ U_mod.conj().T
        # Project onto span of N_basis (diagonal on L)
        max_mod_err = max(max_mod_err, np.linalg.norm(flowed - op))

# Check cyclic subspace dimension dim(N |Omega>) vs dim(M |Omega>) = 4
N_vecs = np.column_stack([op @ omega_t for op in N_basis])
dim_N_cyc = int(np.linalg.matrix_rank(N_vecs, tol=1e-10))
M_basis = [
    np.kron(np.eye(2), np.array([[1, 0], [0, 0]])),
    np.kron(np.eye(2), np.array([[0, 1], [0, 0]])),
    np.kron(np.eye(2), np.array([[0, 0], [1, 0]])),
    np.kron(np.eye(2), np.array([[0, 0], [0, 1]])),
]
M_vecs = np.column_stack([op @ omega_t for op in M_basis])
dim_M_cyc = int(np.linalg.matrix_rank(M_vecs, tol=1e-10))
check(
    "Takesaki audit: modular invariance of N subseteq A(R)' alone allows N != A(R)' (dim 2 < 4); cyclicity of |Omega> is needed",
    max_mod_err < 1e-14 and dim_N_cyc == 2 and dim_M_cyc == 4,
    f"mod_err={max_mod_err:.1e}, dim(N|Omega>)={dim_N_cyc}, dim(M|Omega>)={dim_M_cyc}",
)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
