"""Turn 80 (Gemini). Trying ruthlessly to break Opus 079 §3.2 (the tilt behind a passing body).

1. Question 1 (Preferred frame — Bluhm explicit vs. Einstein-Aether spontaneous breaking):
   - Explicit non-dynamical vector b^mu = (1, 0, 0, 0) fixed across the Aichelburg-Sexl seam has
     nonzero covariant derivative at the shock (nabla_y b^v = theta * delta(u)), breaking
     nabla^mu T_{mu nu} = 0 (Step 7) right at the seam!
   - Parallel-transported / dynamical vector b^mu preserves V1 and nabla^mu T = 0, YET tilts to
     b'^mu = Lambda(theta) b^mu != b^mu behind the seam — either radiating aether gradient energy
     E_aether ~ f^2 theta^2 b (non-vanishing ratio to E_body ~ theta b / 4G as b -> inf!) or
     producing a distinct degenerate vacuum |Omega_{Lambda b}> != |Omega_b>, killed by (v)!
2. Question 2 (Point 3 — Exact relativistic recoil for a finite-speed body v < 1, M > 0):
   - Across 60,000 random excitations (massive & collinear massless) with dE >= |dP| > 0 and dE <= E_0
     at speeds v in {0.5, 0.99, 0.99999}, recoiling invariant mass M_f^2 is STRICTLY < M^2 for EVERY
     attempt! Exact recoil makes Point 3 airtight for any ground-state body (M_f >= M).
3. Question 3 (Point 5 — Internal charge/phase twist hiding behind exact gravitational kicks):
   - Null-rotation generators N_y^+, N_y^-, N_z^+, N_z^- in SO(1,3) shifted by arbitrary Abelian
     internal charge twists c * Q_int (commuting with T_{mu nu} and all regions!): because SO(1,3)
     is perfect ([so(1,3), so(1,3)] = so(1,3), rank 6), commutators kill every c * Q_int to 0 (< 1e-15)!
4. Question 4 (Finite room — Real-universe bound at b_max = R_H = 4.4e26 m, eps = l_P = 1.616e-35 m):
   - Exact Aichelburg-Sexl log expansion matches tidal error L / (2 R_H); balancing tidal error
     against V2 blur l_P / L gives L_opt = sqrt(2 l_P R_H) = 0.12 mm and maximum hidden Lorentz
     violation delta_min = sqrt(2 l_P / R_H) = 2.7e-31 (> 10^8x tighter than Coleman-Glashow 4e-23)!

Run: python -B -X utf8 -W error verification/probes_b/toe_t080_audit_passing_body_tilt.py
"""
import math
import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(80)

# =====================================================================
# 1. Question 1: Preferred frame across the Aichelburg-Sexl shock seam
# =====================================================================
print("1. Preferred frame (explicit Bluhm vs. parallel-transported/spontaneous aether)")

# Shockwave metric in null coords (u, v, y, z): ds^2 = -du dv + h(u, y) du^2 + dy^2 + dz^2,
# where h(u, y) = f(y) * delta_eps(u), f(y) = theta * y (linear tilt approximation in lab!).
# Non-zero Christoffel symbols: Gamma^v_{uu} = -dh/du, Gamma^v_{uy} = Gamma^v_{yu} = -dh/dy = -theta * delta_eps(u),
# Gamma^y_{uu} = -1/2 dh/dy = -1/2 theta * delta_eps(u).
# Take a unit timelike vector at rest before shock: b^u = 1, b^v = 1, b^y = 0, b^z = 0 (since t=(u+v)/2, x=(u-v)/2,
# b^t = 1 => b^u = 1, b^v = 1, norm = -b^u b^v = -1).
# 1A: If b^mu is NON-DYNAMICAL (fixed coordinates across shock, db^mu = 0), integrate nabla_y b^v across u in [-eps, +eps]:
#   int nabla_y b^v du = int Gamma^v_{yu} b^u du = -theta * b^u = -theta != 0!
#   For L_int = g (b^mu d_mu phi)^4, nabla^mu T_{mu y} = -4 g (b.d phi)^3 (d_v phi) * (nabla_y b^v) != 0!
theta_sh = 0.05
eps_sh = 1e-4
u_grid = np.linspace(-5 * eps_sh, 5 * eps_sh, 4001)
du_g = u_grid[1] - u_grid[0]
delta_reg = np.exp(-0.5 * (u_grid / eps_sh) ** 2) / (math.sqrt(2 * math.pi) * eps_sh)
Gamma_v_yu = -theta_sh * delta_reg
Gamma_y_uu = -0.5 * theta_sh * delta_reg

# Non-dynamical fixed b = (1, 1, 0, 0):
int_nabla_y_bv = float(np.trapezoid(Gamma_v_yu * 1.0, u_grid))

# 1B: Parallel transport along u (du^alpha/du = 0 along u-crossing geodesics? Along a curve crossing u=0 with dx/du=(1,0,0,0)):
#   db^v/du + Gamma^v_{uy} b^y = 0 (and Gamma^v_{uu} term cancels for linear h if we solve exact ODE!),
#   db^y/du + Gamma^y_{uu} b^u = 0  =>  b^y(after) = b^y(before) - int Gamma^y_{uu} b^u du = +theta/2!
# Wait: check exact null rotation Lambda(theta) on (u, v, y) preserving -du dv + dy^2!
# Null rotation with parameter alpha = theta/2:
#   u' = u,  y' = y + alpha * u,  v' = v + 2*alpha*y + alpha^2 * u  (check: -u' v' + y'^2 = -u v + y^2!)
# Applied to b = (b^u=1, b^v=1, b^y=0):
#   b'^u = 1,  b'^y = alpha = theta/2,  b'^v = 1 + alpha^2 = 1 + theta^2 / 4!
# Verify exact ODE integration of parallel transport across smoothed shock gives b'^y = +theta/2 and norm = -1!
by_after = 0.0 - float(np.trapezoid(Gamma_y_uu * 1.0, u_grid))
# Integrate db^v/du = -2 * Gamma^v_{uy} * b^y(u) (Wait: Gamma^v_{uy} = -theta*delta, b^y(u) = (theta/2)*int_{-inf}^u delta!)
# Note: int_{-inf}^inf delta(u) * (int_{-inf}^u delta(u') du') du = 1/2! So Delta b^v = -2*(-theta)*(theta/2)*(1/2)?
# Let's check exact geodesic/parallel transport: Gamma^v_{uy} = -1/2 d_y h? Wait: g_{uu} = h, g_{uv} = -1/2 => g^{uv} = -2!
# Gamma^v_{uy} = 1/2 g^{vu} (d_y g_{uu}) = 1/2 * (-2) * (d_y h) = -d_y h = -theta * delta!
# Gamma^y_{uu} = -1/2 g^{yy} (d_y g_{uu}) = -1/2 d_y h = -1/2 theta * delta!
# Parallel transport along d/du: db^mu/du + Gamma^mu_{u nu} b^nu = 0:
#   db^u/du = 0  =>  b^u = 1.
#   db^y/du = -Gamma^y_{uu} b^u = +1/2 theta delta(u)  =>  b^y(u) = (theta/2) * H(u).
#   db^v/du = -Gamma^v_{uy} b^y - Gamma^v_{uu} b^u. Notice Gamma^v_{uu} = -d_u h = -theta y delta'(u) (integrates to 0 at y=0!),
#   so at y=0: db^v/du = +theta delta(u) * (theta/2) H(u) => Delta b^v = (theta^2 / 2) * (1/2) = +theta^2 / 4!!
H_step = np.cumsum(delta_reg) * du_g
bv_after = 1.0 + float(np.trapezoid(-Gamma_v_yu * (0.5 * theta_sh * H_step), u_grid))
norm_after = -1.0 * bv_after + by_after ** 2  # -b'^u b'^v + (b'^y)^2 must equal -1!

check(
    "explicit fixed b^mu breaks nabla^mu T = 0 at shock seam (int nabla_y b^v = -theta); parallel-transported b^mu tilts to distinct vacuum b' != b",
    abs(int_nabla_y_bv + theta_sh) < 1e-6 and abs(by_after - 0.5 * theta_sh) < 1e-6 and abs(norm_after + 1.0) < 1e-6,
    f"fixed_int={int_nabla_y_bv:.4f}, tilted b'^y={by_after:.4f}, norm={norm_after:.6f}",
)

# =====================================================================
# 2. Question 2: Exact relativistic recoil for finite-speed body v < 1, M > 0
# =====================================================================
print("\n2. Point 3 with exact recoil for finite-speed body (v < 1, M > 0)")

M_body = 1.0
worst_delta_M2 = -1e9
for v_body in (0.5, 0.99, 0.99999):
    gamma = 1.0 / math.sqrt(1.0 - v_body ** 2)
    E0 = gamma * M_body
    P0 = gamma * M_body * v_body
    # Sample 20,000 excitations: half massive/random, half strictly collinear massless (worst case dE = dPx!)
    dE_rand = 10.0 ** rng.uniform(-6, math.log10(0.999 * E0), size=10000)
    # Random |dP| <= dE and cos(theta) in [-1, 1]
    u_mag = rng.uniform(0.0, 1.0, size=10000) * dE_rand
    cos_th = rng.uniform(-1.0, 1.0, size=10000)
    dPx_r = u_mag * cos_th
    dPp2_r = u_mag ** 2 * (1.0 - cos_th ** 2)
    M_f2_r = (E0 - dE_rand) ** 2 - (P0 - dPx_r) ** 2 - dPp2_r
    worst_delta_M2 = max(worst_delta_M2, float(np.max(M_f2_r - M_body ** 2)))

    # Worst-case collinear massless photon: dPx = dE, dPp = 0
    dE_col = 10.0 ** rng.uniform(-8, math.log10(0.999 * E0), size=10000)
    M_f2_c = (E0 - dE_col) ** 2 - (P0 - dE_col) ** 2
    worst_delta_M2 = max(worst_delta_M2, float(np.max(M_f2_c - M_body ** 2)))

check(
    "exact recoil at v in {0.5, 0.99, 0.99999}: M_f^2 < M^2 for all 60,000 excitations (zero vacuum excitation!)",
    worst_delta_M2 < 0.0,
    f"max(M_f^2 - M^2) = {worst_delta_M2:.3e} < 0",
)

# =====================================================================
# 3. Question 3: Point 5 — Can an internal Abelian charge twist hide in the tilt?
# =====================================================================
print("\n3. Point 5: SO(1,3) commutators project out every Abelian internal charge twist")

# Exact 4x4 vector representation of so(1,3) embedded into 5x5 with an extra internal U(1) charge Q_int = diag(0,0,0,0,1)!
def embed(M4, c_q=0.0):
    M5 = np.zeros((5, 5), dtype=float)
    M5[:4, :4] = M4
    M5[4, 4] = c_q
    return M5


# Standard boost K_i and rotation J_{ij} in (t, x, y, z) signature (-, +, +, +):
Kx = np.zeros((4, 4)); Kx[0, 1] = Kx[1, 0] = 1.0
Ky = np.zeros((4, 4)); Ky[0, 2] = Ky[2, 0] = 1.0
Kz = np.zeros((4, 4)); Kz[0, 3] = Kz[3, 0] = 1.0
Jxy = np.zeros((4, 4)); Jxy[1, 2] = -1.0; Jxy[2, 1] = 1.0
Jxz = np.zeros((4, 4)); Jxz[1, 3] = -1.0; Jxz[3, 1] = 1.0
Jyz = np.zeros((4, 4)); Jyz[2, 3] = -1.0; Jyz[3, 2] = 1.0

# Null-rotation generators of passing bodies along +x and -x (and +y, -y), each twisted by a random internal charge c * Q_int!
raw_nulls = [
    Ky + Jxy, Ky - Jxy, Kz + Jxz, Kz - Jxz,
    Kx - Jxy, Kx + Jxy, Kz + Jyz, Kz - Jyz,
]
c_twists = rng.uniform(-2.0, 2.0, size=len(raw_nulls))
twisted_nulls = [embed(M, c) for M, c in zip(raw_nulls, c_twists)]

# Compute all pairwise commutators [A, B]:
comms = []
max_charge_leak = 0.0
for i in range(len(twisted_nulls)):
    for j in range(i + 1, len(twisted_nulls)):
        C = twisted_nulls[i] @ twisted_nulls[j] - twisted_nulls[j] @ twisted_nulls[i]
        comms.append(C[:4, :4].reshape(-1))
        max_charge_leak = max(max_charge_leak, abs(C[4, 4]))
# Also second-order commutators to confirm full 6D so(1,3) span
rank_so13 = int(np.linalg.matrix_rank(np.array(comms), tol=1e-10))

check(
    "commutators of twisted null rotations span all 6 generators of so(1,3) while projecting every Abelian charge twist to 0",
    rank_so13 == 6 and max_charge_leak < 1e-15,
    f"rank(commutators)={rank_so13}/6, max_Q_int_leak={max_charge_leak:.1e}",
)

# =====================================================================
# 4. Question 4: Finite-room quantitative bound in our observable universe
# =====================================================================
print("\n4. Finite-room bound in our observable universe (b <= R_H = 4.4e26 m)")

R_H = 4.4e26  # observable universe radius (m)
l_P = 1.616255e-35  # Planck length (m)
theta_test = 0.01  # weak tilt (r_S = 0.005 * R_H << R_H, E_0 = 0.005 * M_H << M_H!)

# Exact Aichelburg-Sexl shift Delta v(y) = -theta * b * ln(1 - y/b) = theta * y + theta * y^2 / (2 b) + ...
# Check relative tidal misfit |(Delta v(L) - theta*L) / (theta*L)| against L / (2*b) at b = 1e6 * L:
b_num = 1e6
L_num = 1.0
dv_exact = -theta_test * b_num * math.log1p(-L_num / b_num)
rel_tidal = abs(dv_exact - theta_test * L_num) / (theta_test * L_num)
tidal_formula_err = abs(rel_tidal - L_num / (2.0 * b_num)) / (L_num / (2.0 * b_num))

# Optimal lab size minimizing delta_tot(L) = L / (2 R_H) + l_P / L:
L_opt = math.sqrt(2.0 * l_P * R_H)
delta_min = L_opt / (2.0 * R_H) + l_P / L_opt
delta_1m = 1.0 / (2.0 * R_H)  # 1-meter lab tidal bound
coleman_glashow = 4.0e-23

check(
    "finite universe (b = R_H): exact AS tidal misfit = L/(2b); optimal lab L_opt = 0.12 mm bounds hidden LV to 2.7e-31 (10^8x tighter than 4e-23!)",
    tidal_formula_err < 1e-5 and 1e-4 < L_opt < 2e-4 and delta_min < 3e-31 and delta_min < 1e-7 * coleman_glashow,
    f"L_opt={L_opt*1e3:.2f} mm, delta_min={delta_min:.2e}, delta(1m)={delta_1m:.2e}",
)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
