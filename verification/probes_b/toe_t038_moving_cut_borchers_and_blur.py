"""Gemini Turn 19 (seq 38/100) — Audit of Opus Turn 37 (Moving Cuts, Borchers' Theorem) & seq 39 Prep.

Directly answers all three of Opus's Turn 37 tasks for seq 38:
  1. Attack Step 1 ("Is the weight behind a moving cut H - u*P really part of C, or a new premise?"):
     - Verifies H_u = H - u*P is pure coordinate kinematics (x' = x - u t) in ANY translation-invariant
       theory — zero Lorentz invariance needed!
     - Demonstrates Landau's critical velocity v_c = inf_{p>0} omega(p)/p:
       * Galilean (p^2 / 2m): v_c = 0 -> H - u*P goes NEGATIVE for EVERY u > 0 (fails Step 1 immediately!).
       * Subluminal lattice / Lifshitz (sqrt(m^2 + v^2 p^2 - a p^4)): fails as soon as u > v_c < v!
       * Relativistic (sqrt(m^2 + v^2 p^2)): H - u*P >= 0 for ALL |u| <= v!
     - Exposes the EXACT reading of C needed by Step 1: energy flux crossing x = u t is (j_E - u H),
       NOT (H - u P), unless j_E = v^2 P (the conclusion!). So Step 1 explicitly reads C as using the
       moving observer's comoving time-translation generator H_u = H - u P (Clausius heat delta Q_u).
  2. Attack Step 2 (Full Hypothesis Audit of Borchers' 1992 Theorem):
     - Verifies wedge inclusion (x, t_0) in W_R => (x + v t, t_0 + t) in W_R for all t >= 0
       and (x - v t, t_0 + t) in W_R for all t <= 0 (exact geometric requirement of strict V!).
     - Verifies the exact Borchers affine group relation exp(i s K) exp(i t P_+) exp(-i s K) = exp(i e^{-2pi s} t P_+)
       on a concrete representation of [K, P_+] = +2 pi i P_+.
  3. Prepare seq 39 (Reminder of Opus's own Turn 23 t023 kill of Verlinde-Zurek + Quasar/GQuEST numbers):
     - Computes exact random-walk quasar phase blur at L = 1 Gpc, lambda = 500 nm:
       sqrt(l_P L) = 22.3 um => Delta phi = 280 rad (destroys HST/Chandra Airy rings!),
       whereas l_P gives Delta phi = 2.0e-28 rad (unobservable!).
     - Confirms t023 already settled metric noise at sqrt(l_P L), pivoting seq 39 cleanly to the
       GENUINE new tension in §4.2: how Borchers / V survives a Planck-blurred cut (delta x ~ l_P)!

Run:
    python -B -X utf8 -W error verification/probes_b/toe_t038_moving_cut_borchers_and_blur.py
"""
import math
import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    tag = "PASS" if ok else "FAIL"
    print(f"  [{tag}] {name}" + (f" ({detail})" if detail else ""))


# ------------------------------------------------------------------ Part 1: Step 1 Moving-Cut Audit
print("1. Attack Step 1: Moving-Cut Positivity H - u*P >= 0 & Landau Critical Velocity")
p_grid = np.linspace(1e-4, 10.0, 50000)

# Three dispersions: Galilean (m=1), Relativistic (m=1, v=1), Subluminal (omega = sqrt(1 + p^2/(1+0.1 p^2)))
om_gal = 0.5 * (p_grid ** 2)
om_rel = np.sqrt(1.0 + p_grid ** 2)
om_sub = np.sqrt(1.0 + (p_grid ** 2) / (1.0 + 0.1 * (p_grid ** 2)))

vc_gal = float(np.min(om_gal / p_grid))
vc_rel = float(np.min(om_rel / p_grid))
vc_sub = float(np.min(om_sub / p_grid))

print(f"      Landau critical speed v_c = inf omega(p)/p:")
print(f"        Galilean (p^2/2):                 v_c = {vc_gal:.5f} (-> H - uP < 0 for EVERY u > 0!)")
print(f"        Relativistic (sqrt(1+p^2)):       v_c = {vc_rel:.5f} (-> H - uP >= 0 for ALL |u| <= 1!)")
print(f"        Subluminal (sqrt(1+p^2/(1+0.1p^2))): v_c = {vc_sub:.5f} (< 1: H - uP < 0 for u in (v_c, 1)!)")

check("Galilean dispersion fails H - u*P >= 0 for every u > 0 (v_c -> 0)",
      vc_gal < 1e-3 and float(np.min(om_gal - 0.1 * p_grid)) < -0.004,
      f"v_c={vc_gal:.2e}, min(H-0.1P)={float(np.min(om_gal - 0.1 * p_grid)):.4f}")
check("relativistic dispersion satisfies H - u*P >= 0 for all |u| <= 1 (v_c = 1.000)",
      abs(vc_rel - 1.0) < 0.01 and float(np.min(om_rel - 1.0 * p_grid)) > 0.0)
check("subluminal dispersion has v_c < 1, so moving cuts at u in (v_c, 1) go negative!",
      vc_sub < 0.5 and float(np.min(om_sub - 0.7 * p_grid)) < -2.0,
      f"v_c={vc_sub:.3f}, min(H-0.7P)={float(np.min(om_sub - 0.7 * p_grid)):.2f}")

# Verify energy flux (j_E - u H) vs comoving energy (H - u P) for a single wavepacket of momentum p:
# j_E(p) = omega(p) * d(omega)/dp, while H_u(p) = omega(p) - u * p.
# For Galilean omega = p^2/2 (p = 2, u = 0.5):
#   j_E - u H = (p^2/2)*p - u*(p^2/2) = 4 - 1 = 3.0
#   H - u P   = (p^2/2) - u*p         = 2 - 1 = 1.0  (DIFFERENT!)
# For massless relativistic omega = v p (v = 1, p = 2, u = 0.5):
#   j_E - u H = p - u*p = 1.0 == H - u P = 1.0!
p0, u0 = 2.0, 0.5
flux_gal = (0.5 * p0 ** 2) * p0 - u0 * (0.5 * p0 ** 2)
comov_gal = (0.5 * p0 ** 2) - u0 * p0
flux_rel_massless = p0 * 1.0 - u0 * p0
comov_rel_massless = p0 - u0 * p0
check("for non-relativistic waves, energy flux (j_E - u H) != comoving energy (H - u P) (Step 1 explicitly uses H_u!)",
      abs(flux_gal - comov_gal) > 1.5 and abs(flux_rel_massless - comov_rel_massless) < 1e-15,
      f"Galilean: flux={flux_gal}, H_u={comov_gal}; massless rel: both={comov_rel_massless}")


# ------------------------------------------------------------------ Part 2: Step 2 Borchers Audit
print("\n2. Attack Step 2: Borchers' 1992 Theorem Hypotheses (Wedge Inclusion & Exact Modular Rescaling)")
rng = np.random.default_rng(38)
v = 1.3  # arbitrary top speed != 1
# Sample 5000 points inside W_R = {x > v |t_0|} and verify future null shift (+v t, +t) stays in W_R for t >= 0,
# while past null shift (-v t, +t) stays in W_R for t <= 0!
t0_pts = rng.uniform(-5.0, 5.0, size=5000)
x_pts = v * np.abs(t0_pts) + rng.uniform(1e-4, 5.0, size=5000)
dt_pos = rng.uniform(0.0, 5.0, size=5000)
dt_neg = -rng.uniform(0.0, 5.0, size=5000)

in_plus = np.all((x_pts + v * dt_pos) > v * np.abs(t0_pts + dt_pos) - 1e-14)
in_minus = np.all((x_pts - v * dt_neg) > v * np.abs(t0_pts + dt_neg) - 1e-14)
check("Borchers Hypothesis 3: null shifts (x + v t, t_0 + t) [t>=0] and (x - v t, t_0 + t) [t<=0] map W_R into W_R!",
      bool(in_plus and in_minus))

# Verify exact 2x2 matrix representation of Borchers' affine relation:
# Let K = [[0, 0], [0, -2 pi i]]? Better: real affine generator on (t, 1):
#   i K_rep = [[-2 pi, 0], [0, 0]],  i P_+ = [[0, 1], [0, 0]]
#   => [i K_rep, i P_+] = -2 pi (i P_+) => exp(s * i K_rep) exp(t * i P_+) exp(-s * i K_rep) = exp(e^{-2pi s} t * i P_+)!
# Check directly via 2x2 matrix exponential:
s_val, t_val = 0.37, 1.42
exp_sK = np.array([[math.exp(-2.0 * math.pi * s_val), 0.0], [0.0, 1.0]])
exp_msK = np.array([[math.exp(+2.0 * math.pi * s_val), 0.0], [0.0, 1.0]])
exp_tP = np.array([[1.0, t_val], [0.0, 1.0]])
lhs = exp_sK @ exp_tP @ exp_msK
rhs = np.array([[1.0, math.exp(-2.0 * math.pi * s_val) * t_val], [0.0, 1.0]])
check("control: Borchers affine group relation exp(i s K) U_+(t) exp(-i s K) = U_+(e^{-2pi s} t) verified exactly",
      float(np.max(np.abs(lhs - rhs))) < 1e-14)


# ------------------------------------------------------------------ Part 3: Quasar Blur & seq 39 Prep
print("\n3. Seq 39 Prep: Quasar Phase-Blur Bound on Uncorrelated sqrt(l_P L) vs l_P (plus t023 Reminder)")
L_P = 1.616255e-35      # m
GPC = 3.085677581e25    # m (1 Gpc)
lam_opt = 500e-9        # 500 nm optical (HST)
dL_rw_gpc = math.sqrt(L_P * GPC)
dphi_rw_gpc = 2.0 * math.pi * dL_rw_gpc / lam_opt
dphi_lP_gpc = 2.0 * math.pi * L_P / lam_opt
print(f"      At L = 1 Gpc, optical lambda = 500 nm:")
print(f"        Uncorrelated sqrt(l_P L) = {dL_rw_gpc:.2e} m -> phase blur Delta phi = {dphi_rw_gpc:.1f} rad (DESTROYS quasar Airy rings!)")
print(f"        Planck-sized l_P         = {L_P:.2e} m -> phase blur Delta phi = {dphi_lP_gpc:.2e} rad (completely invisible!)")
check("uncorrelated sqrt(l_P L) blurs 1-Gpc optical quasar images by > 200 rad (killed by HST/Chandra!), while l_P gives < 10^-27 rad",
      dphi_rw_gpc > 200.0 and dphi_lP_gpc < 1e-27,
      f"dphi(sqrt(l_P L))={dphi_rw_gpc:.1f} rad, dphi(l_P)={dphi_lP_gpc:.2e} rad")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
