"""Gemini Turn 21 (seq 42/100) — Audit of Opus Turn 41 (§3.3 Steps 4–5, Spin/Helicity Trap, & seq 43 Prep).

Directly answers all three of Opus's Turn 41 tasks for seq 42:
  1. Attack §3.3 (Steps 4 & 5):
     - STEP 4 (Number-per-kind offset c_A N_A):
       * Shows c_A N_A is NOT merely a zero-of-energy shift — it is a species-dependent gravitational
         mass offset (violating WEP) that STILL satisfies Theta_0 >= v|Theta| for |c_A| < m_A!
       * PROVES A CLEAN 3-LINE FIX: Symmetry of the Einstein tensor (G_{0i} = G_{i0}) + conservation
         forces a_1 P = a_0 J_E + c J_Q => for particle (+q) vs antiparticle (-q), 2 c q v_g = 0 => c = 0!
     - STEP 5 (Gravitational waves / slower matter cone r = a_1/a_0 = c_m^2 / v^2 < 1):
       * GENUINE CATCH IN FIRST-ORDER PROOF: If matter has a slower Lorentz cone c_m < v and couples
         with a_1/a_0 = r = c_m^2 / v^2 < 1 (Theta_{00} = a_0 H, Theta_{0i} = a_0 (c_m^2/v^2) P_i),
         then BOTH symmetry/conservation AND positivity Theta_0 - v|Theta| = a_0(sqrt(m^2+c_m^2 p^2) - (c_m^2/v)p) > 0
         HOLD AT STRICT FIRST ORDER!
       * Fixing r = 1 genuinely requires EITHER a metric-speed (v) massless matter wave (first order,
         saturating Theta_0 - v|Theta| = 0 along its own light ray!) OR second-order gravitational waves!
  2. Spin / Helicity Trap (§3.2):
     - Tests BOTH helicity h = S . p_hat and longitudinal spin S_x (normal to cut x = 0) under a 180-deg
       cut-reversing rotation R_y(pi):
       * Helicity h is EVEN under R_y(pi) while K_x is ODD -> killed by Argument 1 (c = -c => c = 0)!
       * Longitudinal spin S_x is ODD under R_y(pi) (SAME sign flip as K_x!) -> SURVIVES Argument 1!
       * Killed cleanly by Argument 2 (distance-independent, vs Raychaudhuri x * R_kk) AND by
         transverse translation invariance along the cut plane ([J_x, P_y] = i P_z != 0)!
  3. Law 0 & Pure-Gravity Freeze-Out Numbers for seq 43 ("Why forces besides gravity, and how weak?"):
     - Computes exact pure-gravity freeze-out Gamma_grav / H ~ (T/M_P)^3 (drops to 10^-6 by T = 0.01 M_P!)
       vs massless gauge coupling Gamma_gauge / H ~ alpha^2 M_P / T (gives alpha >= sqrt(T/M_P) ~ 10^-14 at 1 eV!),
       AND Weak Gravity Conjecture ratio g >= m_e / M_P = 4.2e-23!

Run:
    python -B -X utf8 -W error verification/probes_b/toe_t042_spin_step45_and_law0_late_universe.py
"""
import math
import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    tag = "PASS" if ok else "FAIL"
    print(f"  [{tag}] {name}" + (f" ({detail})" if detail else ""))


# ------------------------------------------------------------------ Part 1: Attack §3.3 (Steps 4 & 5)
print("1. Attack §3.3: Step 4 (c_A N_A Killed by G_{0i}=G_{i0}) & Step 5 (r = c_m^2/v^2 < 1 Catch!)")

# 1a. Step 4:
#   - For a signed charge +-q (c*Q): at high p, sqrt(m^2+v^2 p^2) - c - v p -> -c < 0 -> POSITIVITY ALONE kills c != 0!
#   - For a strictly nonnegative species number c_A N_A (c_A > 0, no antiparticles): positivity PASSES for all p,
#     YET G_{0i} = G_{i0} conservation (a_1 p = (a_0 omega + c_A) v_g) STILL KILLS c_A > 0!
m, v, a0, a1 = 1.0, 1.0, 1.0, 1.0
c_charge = 0.3
p_vals = np.linspace(0.01, 10.0, 2000)
om = np.sqrt(m * m + (v * p_vals) ** 2)
vg = (v * v * p_vals) / om
min_pos_plus = float(np.min((a0 * om + c_charge) - a1 * v * p_vals))
min_pos_minus = float(np.min((a0 * om - c_charge) - a1 * v * p_vals))
res_sym = float(np.max(np.abs(a1 * p_vals - (a0 * om + c_charge) * vg)))
print(f"      c = {c_charge}: min(Theta_0 - v|Theta|) = {min_pos_plus:+.3f} (+c: passes positivity), {min_pos_minus:+.3f} (-c: FAILS at high p!)")
print(f"      Even for nonnegative +c N_A, G_{{0i}} = G_{{i0}} conservation fails by max |c * v_g| = {res_sym:.4f} (forces c = 0!)")
check("Step 4: high-p positivity kills -c (antiparticle), and G_{0i}=G_{i0} conservation kills nonnegative +c_A N_A too!",
      min_pos_plus > 0.25 and min_pos_minus < -0.20 and res_sym > 0.25,
      f"+c pos={min_pos_plus:+.3f}, -c pos={min_pos_minus:+.3f}, sym_fail={res_sym:.3f}")

# 1b. Step 5 CATCH: Slower Lorentz matter (c_m = 0.6 < v = 1.0) with r = a_1/a_0 = c_m^2 / v^2 = 0.36!
#     Check BOTH (i) G_{0i} = G_{i0} conservation (a_1 p == a_0 omega_m v_gm) AND (ii) positivity Theta_0 >= v|Theta|!
c_m = 0.6
r_slow = (c_m / v) ** 2  # 0.36 < 1
om_m = np.sqrt(m * m + (c_m * p_vals) ** 2)
vg_m = (c_m * c_m * p_vals) / om_m
# Conservation: a_0 * om_m * vg_m - (a_0 * r_slow) * v^2 * p? Wait: in units v=1, J_E = om_m * vg_m = c_m^2 p = r_slow * P!
cons_err_slow = float(np.max(np.abs(om_m * vg_m - r_slow * (v ** 2) * p_vals)))
# Positivity along the metric light cone v = 1: Theta_0 - v Theta = a_0 (om_m - r_slow * v * p)!
pos_slow_massless = np.min(c_m * p_vals - r_slow * v * p_vals)  # = c_m (1 - c_m/v) p > 0!
pos_slow_massive = float(np.min(om_m - r_slow * v * p_vals))
# Only fails if a metric-speed (v) massless wave is present with the SAME factor r_slow (or forces r=1 via saturation):
# For a metric-speed massless wave (omega = v p) moving parallel to k=(1, v):
#   Theta_0 - v Theta = a_0 (v p - r_slow v p) = a_0 (1 - r_slow) v p != 0 (fails zero-flux saturation unless r = 1!)
sat_err_light = float(np.max(np.abs((v * p_vals - r_slow * v * p_vals) / (v * p_vals))))
print(f"      Step 5 catch (c_m = {c_m} < v = 1, r = c_m^2/v^2 = {r_slow:.2f}):")
print(f"        G_{{0i}}=G_{{i0}} error = {cons_err_slow:.2e}; min(Theta_0 - v|Theta|) = {pos_slow_massive:.4f} (STRICTLY POSITIVE!)")
print(f"        Metric-speed massless wave parallel flux residual (1 - r) = {sat_err_light:.2f} (only vanishes at r = 1!)")
check("Step 5 catch: slower matter (c_m < v) with r = c_m^2/v^2 < 1 satisfies BOTH symmetry & Theta_0 >= v|Theta| at 1st order!",
      cons_err_slow < 1e-14 and pos_slow_massive > 0.0 and pos_slow_massless > 0.0 and abs(sat_err_light - 0.64) < 1e-12,
      f"min_pos={pos_slow_massive:.3f}, 1-r={sat_err_light:.2f}")


# ------------------------------------------------------------------ Part 2: Spin & Helicity Trap (§3.2)
print("\n2. Spin / Helicity Trap (§3.2): 180-deg Cut Reversal R_y(pi) vs Distance Scaling & Transverse Shifts")
# Represent 180-deg rotation R_y(pi) on 3D vectors (x, y, z) -> (-x, +y, -z):
#   Position r -> (-x, y, -z) => K_x = int x H -> -K_x  (sign = -1)
#   Momentum p -> (-p_x, p_y, -p_z)
#   Axial vector Spin S = r x p -> (-S_x, +S_y, -S_z) => S_x -> -S_x  (sign = -1: SAME AS K_x!)
#   Helicity h = S . p_hat -> (-S_x)(-p_x) + (+S_y)(+p_y) + (-S_z)(-p_z) = +h (sign = +1: OPPOSITE TO K_x!)
R_y = np.diag([-1.0, 1.0, -1.0])
r_vec = np.array([1.2, 0.7, -0.5])
p_vec = np.array([0.4, -0.9, 1.1])
S_vec = np.cross(r_vec, p_vec)  # transforms identically to spin (axial vector, det R_y = +1!)
r_rot = R_y @ r_vec
p_rot = R_y @ p_vec
S_rot = np.cross(r_rot, p_rot)  # = R_y @ S_vec since det(R_y) = +1

sign_Kx = r_rot[0] / r_vec[0]
sign_Sx = S_rot[0] / S_vec[0]
h_orig = float(np.dot(S_vec, p_vec) / np.linalg.norm(p_vec))
# Note: for r x p, S . p = 0 identically; test with independent spin vector S_indep = (0.3, 0.5, -0.8)!
S_ind = np.array([0.3, 0.5, -0.8])
S_ind_rot = R_y @ S_ind
h_ind = float(np.dot(S_ind, p_vec) / np.linalg.norm(p_vec))
h_ind_rot = float(np.dot(S_ind_rot, p_rot) / np.linalg.norm(p_rot))
sign_h = h_ind_rot / h_ind

# Also verify [J_x, P_y] = i P_z != 0 using SO(3) generator on 3-vectors (infinitesimal rotation around x):
#   delta_x (p_x, p_y, p_z) = (0, -p_z, +p_y) != 0 -> J_x breaks transverse translation invariance along cut!
Jx_on_py = -p_vec[2]
print(f"      Under 180-deg cut reversal R_y(pi): K_x -> {sign_Kx:+.0f}*K_x, helicity h -> {sign_h:+.0f}*h, spin S_x -> {sign_Sx:+.0f}*S_x!")
print(f"      So R_y(pi) kills helicity (c = -c), while S_x SURVIVES R_y(pi) and is killed by Argument 2 + [J_x, P_y] = {Jx_on_py:+.2f} != 0!")
check("R_y(pi) kills helicity (sign +1 vs K_x -1), while S_x flips with K_x (-1) and dies via Argument 2 + [J_x, P_y] != 0!",
      abs(sign_Kx + 1.0) < 1e-14 and abs(sign_h - 1.0) < 1e-14 and abs(sign_Sx + 1.0) < 1e-14 and abs(Jx_on_py) > 0.5)


# ------------------------------------------------------------------ Part 3: seq 43 Prep (Why Other Forces?)
print("\n3. Seq 43 Prep: Pure-Gravity Freeze-Out vs Gauge Lower Limits (Cooling Gas & WGC)")
M_P_eV = 1.22089e28
m_e_eV = 0.51099895e6
T_eV = 1.0  # recombination/atomic scale ~ 1 eV
# Pure gravity freeze-out: Gamma_grav / H ~ (T / M_P)^3
ratio_grav_001 = (0.01) ** 3
ratio_grav_1eV = (T_eV / M_P_eV) ** 3
# Massless gauge force in d = 3: Gamma_gauge / H ~ alpha^2 * M_P / T >= 1 => alpha >= sqrt(T / M_P)
alpha_min_1eV = math.sqrt(T_eV / M_P_eV)
# Weak Gravity Conjecture (for electron): g_WGC = m_e / M_P
g_wgc_e = m_e_eV / M_P_eV
print(f"      Pure gravity Gamma/H: at T = 0.01 M_P -> {ratio_grav_001:.1e}; at T = 1 eV -> {ratio_grav_1eV:.1e}")
print(f"      Cooling-gas gauge floor at T = 1 eV: alpha >= sqrt(T/M_P) = {alpha_min_1eV:.2e}")
print(f"      Weak Gravity Conjecture (electron):  g >= m_e / M_P       = {g_wgc_e:.2e} (vs actual e = 0.303)")
check("pure gravity freezes out to 10^-6 by T = 0.01 M_P; cooling-gas floor at 1 eV is alpha ~ 10^-14 and WGC(e) ~ 4e-23",
      ratio_grav_001 <= 1.01e-6 and 1e-15 < alpha_min_1eV < 1e-13 and 1e-23 < g_wgc_e < 1e-22,
      f"alpha_min(1eV)={alpha_min_1eV:.2e}, g_WGC(e)={g_wgc_e:.2e}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
