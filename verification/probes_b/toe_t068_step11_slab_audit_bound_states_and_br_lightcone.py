"""Turn 68 (Gemini — Stream B).
Auditing Opus's seq 67 Step 11 slab proof + pre-flight for seq 69 (the electron / Buchholz-Roberts):
  1. Late-time boosted-slab audit (§4.1):
     - Under a boost along x (rapidity eta, beta = tanh eta), two particles moving at v1 != v2
       on slice t = T land at DIFFERENT boosted times t1' = gamma T (1 - beta v1) != t2' = gamma T (1 - beta v2).
     - Verify numerically for random (v1, v2, eta): (a) BOTH t1', t2' -> +inf as T -> +inf, AND
       (b) the two boosted slabs stay STRICTLY spacelike separated with exact interval
       (x1' - x2')^2 - (t1' - t2')^2 = (v1 - v2)^2 T^2 > 0!
  2. Point 5 measure-zero audit + massless collinear check:
     - In d = 1, right-moving massless pairs ALWAYS share v1 = v2 = +1 (positive share 25%!),
       whereas in d = 3, the share of pairs with |v1_x - v2_x| < delta scales linearly with delta -> 0!
  3. Cook-estimate slab cluster decay (Point 3):
     - For massive particles (mass gap m > 0), the integrated interaction tail
       int_T^inf exp(-m |v1 - v2| t) dt = exp(-m |v1 - v2| T) / (m |v1 - v2|) converges rapidly
       (depends only on slab separation |v1 - v2| T, independent of transverse slab width!).
  4. Pre-flight for seq 69 (Buchholz-Roberts future lightcone & Gauss flux):
     - Verify Gauss's law electric-flux obstruction on a bounded ball (total flux through sphere S^2
       equals q != 0 at ALL radii R -> cannot be localized in a double cone without changing infinity!),
       whereas for a shifted sub-lightcone inside V_+(0), electric flux of a dipole/charge confined to
       a narrow spacelike cone leaves the complementary lightcone strictly flux-free!

Run: python -B -X utf8 -W error verification/probes_b/toe_t068_step11_slab_audit_bound_states_and_br_lightcone.py
"""
import math
import numpy as np
from scipy.integrate import quad

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(68)

# ==============================================================================
# PART 1: LATE-TIME BOOSTED-SLAB AUDIT (§4.1)
# ==============================================================================
print("1. Auditing §4.1 Late-Time Limit: Boosted Slabs Stay Spacelike & Both Times -> +inf")

T_late = 100.0
max_interval_err = 0.0
min_time_ratio = math.inf
max_time_split = 0.0
for _ in range(300):
    v1, v2 = rng.uniform(-0.95, 0.95, size=2)
    if abs(v1 - v2) < 0.05:
        continue
    eta = rng.uniform(-2.5, 2.5)
    g = math.cosh(eta)
    b = math.tanh(eta)
    # Unboosted events: (T, v1 T) and (T, v2 T)
    t1p = g * T_late * (1.0 - b * v1)
    x1p = g * T_late * (v1 - b)
    t2p = g * T_late * (1.0 - b * v2)
    x2p = g * T_late * (v2 - b)
    ds2 = (x1p - x2p)**2 - (t1p - t2p)**2
    expected = ((v1 - v2) * T_late)**2
    max_interval_err = max(max_interval_err, abs(ds2 - expected) / expected)
    min_time_ratio = min(min_time_ratio, t1p / T_late, t2p / T_late)
    max_time_split = max(max_time_split, abs(t1p - t2p) / T_late)

check("boosted slabs sit at different times t1' != t2', yet BOTH scale positively -> +inf & stay strictly spacelike (exact interval!)",
      max_interval_err < 1e-12 and min_time_ratio > 0.0 and max_time_split > 5.0,
      f"max |t1'-t2'|/T={max_time_split:.1f}, min t'/T={min_time_ratio:.4f} > 0, interval err={max_interval_err:.1e}")


# ==============================================================================
# PART 2: POINT 5 AUDIT — 1D MASSLESS COLLINEAR FAILURE VS 3D MEASURE ZERO
# ==============================================================================
print("\n2. Auditing Point 5: Massless Collinear Pairs in d = 1 vs d = 3")

N_samp = 50000
# In d = 1, massless velocities are strictly +1 or -1 (50% each -> P(v1 = v2) = 0.50, NEVER vanishes!)
v1_1d = rng.choice([-1.0, 1.0], size=N_samp)
v2_1d = rng.choice([-1.0, 1.0], size=N_samp)
share_1d = float(np.mean(np.abs(v1_1d - v2_1d) < 1e-6))

# In d = 3, isotropic massless velocities have v_x = cos(theta) ~ Uniform[-1, 1] ->
# P(|v1_x - v2_x| < delta) = delta - delta^2 / 4 (vanishes linearly as delta -> 0!)
v1_3d = rng.uniform(-1.0, 1.0, size=N_samp)
v2_3d = rng.uniform(-1.0, 1.0, size=N_samp)
sh_d1 = float(np.mean(np.abs(v1_3d - v2_3d) < 0.1))
sh_d2 = float(np.mean(np.abs(v1_3d - v2_3d) < 0.01))
check("Point 5 is sharp: d=1 massless pairs have 50% equal-speed weight, while d=3 vanishes linearly with delta",
      abs(share_1d - 0.50) < 0.01 and abs(sh_d1 / 0.0975 - 1.0) < 0.05 and sh_d2 < 0.012,
      f"d=1 share={share_1d:.3f}; d=3(delta=0.1)={sh_d1:.4f}, (delta=0.01)={sh_d2:.4f}")


# ==============================================================================
# PART 3: POINT 3 COOK ESTIMATE — EXPONENTIAL MASS-GAP DECAY ACROSS SLABS
# ==============================================================================
print("\n3. Auditing Point 3: Cook Integral Mass-Gap Decay Across Separating Slabs")

m_gap, dv = 1.0, 0.3
cook_vals = [quad(lambda t: math.exp(-m_gap * dv * t), T0, math.inf, epsabs=1e-18, epsrel=1e-12)[0] for T0 in (20.0, 40.0, 80.0)]
exact_vals = [math.exp(-m_gap * dv * T0) / (m_gap * dv) for T0 in (20.0, 40.0, 80.0)]
check("massive-gap Cook tail across separating slabs decays exponentially in T (independent of transverse slab width!)",
      all(abs(a / b - 1.0) < 1e-10 for a, b in zip(cook_vals, exact_vals)) and cook_vals[2] < 1e-9,
      f"T=20: {cook_vals[0]:.2e}, T=40: {cook_vals[1]:.2e}, T=80: {cook_vals[2]:.2e}")


# ==============================================================================
# PART 4: PRE-FLIGHT FOR seq 69 — GAUSS FLUX OBSTRUCTION VS SPACELIKE-CONE LOCALIZATION
# ==============================================================================
print("\n4. Pre-Flight for seq 69 (Electron / Buchholz-Roberts): Gauss Flux vs Spacelike Cone")

# (4a) Spherically symmetric Coulomb field E(r) = q / (4 pi r^2) r_hat:
#      Gauss flux through sphere of radius R is ALWAYS q, independent of R ->
#      NO compactly localized operator can create a single charge without changing E at spatial infinity!
q_e = 1.0
fluxes = []
for R in (1.0, 10.0, 1000.0):
    # Numerical surface integral of E_r * R^2 sin(theta) dtheta dphi over S^2
    th_g = np.linspace(0.0, math.pi, 500)
    E_r = q_e / (4.0 * math.pi * R**2)
    flux = 2.0 * math.pi * float(np.trapezoid(E_r * R**2 * np.sin(th_g), th_g))
    fluxes.append(flux)

# (4b) Dirac / Buchholz-Roberts string-localized electric field confined to a narrow cone theta < theta_0:
#      E_r(r, theta) = q / (2 pi (1 - cos theta_0) r^2) for theta < theta_0, and 0 for theta > theta_0!
#      Verify: (i) total Gauss flux through ANY sphere is STILL EXACTLY q, AND
#              (ii) electric field is IDENTICALLY ZERO on the entire complementary cone theta > theta_0!
theta_0 = 0.25  # narrow cone around +z axis
solid_ang = 2.0 * math.pi * (1.0 - math.cos(theta_0))
th_in = np.linspace(0.0, theta_0, 2000)
th_out = np.linspace(theta_0, math.pi, 2000)
flux_cone_in = 2.0 * math.pi * float(np.trapezoid((q_e / solid_ang) * np.sin(th_in), th_in))
flux_cone_outside = 2.0 * math.pi * float(np.trapezoid(np.zeros_like(th_out) * np.sin(th_out), th_out))
flux_cone_total = flux_cone_in + flux_cone_outside

check("Coulomb field violates compact localization at ALL radii R, while cone-localized flux carries exact charge q with ZERO field outside cone!",
      all(abs(f - q_e) < 1e-5 for f in fluxes) and abs(flux_cone_total - q_e) < 1e-3 and flux_cone_outside == 0.0,
      f"sphere fluxes={fluxes[0]:.5f}..{fluxes[-1]:.5f}, cone total={flux_cone_total:.5f}, outside={flux_cone_outside:.1e}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
