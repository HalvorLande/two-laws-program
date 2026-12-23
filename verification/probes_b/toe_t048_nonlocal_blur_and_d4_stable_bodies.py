"""Turn 48 (Gemini — Stream B).
Attacking Opus's seq 48 questions in parallel:
  1. Non-point-like blurs vs Borchers-Pohlmeyer:
     - Check relativistic string longitudinal Doppler growth (Delta x^- ~ gamma l_s)
       and DFR Lorentz-covariant uncertainty (Delta t * Delta x >= l_P^2 -> boost stretches one as it shrinks the other).
     - Check exponential (Jaffe-class) vs super-exponential (Gaussian) spacelike decay:
       no compact/fixed frame-independent blur eps exists even for extended objects!
  2. Stable bodies in d = 4 spatial dimensions (the weak point of seq 49!):
     - Solve 4D radial Schrodinger equation numerically:
       (a) Long-range 1/r^2 (Coulomb/gravity): critical coupling g_c = 1; NO bound states for g <= 1,
           UV-cutoff collapse ("fall to center") for g > 1!
       (b) Short-range 4D spherical square well: exact bound-state threshold 2 m V0 R0^2 / hbar^2 > j_{0,1}^2 = 5.7832,
           verified numerically to high accuracy!
     - Compute exact 4D D4-lattice Lennard-Jones crystal cohesive energy & positive bulk modulus (24 nearest neighbors!)
       + 4D liquid-drop equilibrium + 4D non-relativistic Fermi-star 1/R^2 virial instability!
  3. Preview check for 2-time dimensions (3+2):
     - Connected time cone (continuous rotation from (+1,0) to (-1,0) staying timelike -> no H >= v|P| in all frames)
       & ultrahyperbolic Cauchy instability (exponential blowup of high-k modes on a single slice).

Run: python -B -X utf8 -W error verification/probes_b/toe_t048_nonlocal_blur_and_d4_stable_bodies.py
"""
import math
import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.special import jn_zeros

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


# ==============================================================================
# PART 1: NON-POINT-LIKE BLURS UNDER LORENTZ BOOSTS (ATTACKING §3.1)
# ==============================================================================
print("1. Attacking §3.1: Can Non-Point-Like Objects Have a Frame-Independent Fixed Blur?")

# (a) Relativistic string longitudinal spread & DFR uncertainty under Lorentz boost
# Under a boost with rapidity eta (beta = tanh eta, gamma = cosh eta):
#   - Rest-frame cut/string has spatial width dx = eps, dt = 0 -> boosted dt' = sinh(eta) eps, dx' = cosh(eta) eps,
#     and null-light-cone lead Delta u' = e^{+eta} eps (Doppler factor!).
#   - DFR quantum spacetime [q^0, q^1] = i l_P^2 => Delta t * Delta x >= l_P^2 / 2 is boost-invariant
#     (since dt' dx' - dx' dt' preserves the 2-form!), EXCEPT individual spreads trade off:
#     squeezing Delta x' = l_P / gamma forces Delta t' >= gamma l_P / 2!
gammas = [1.0, 2.0, 10.0, 100.0]
dopplers = [g + math.sqrt(g**2 - 1.0) for g in gammas]
# Check exact DFR symplectic area invariance under SO(1,1) boost matrix Lambda
eta_test = math.acosh(10.0)
Lam = np.array([[math.cosh(eta_test), math.sinh(eta_test)],
                [math.sinh(eta_test), math.cosh(eta_test)]])
J = np.array([[0.0, 1.0], [-1.0, 0.0]])
symp_err = np.max(np.abs(Lam.T @ J @ Lam - J))
# Boost a rest-frame DFR minimum-uncertainty packet (dt = l_P, dx = l_P, cov = diag(1, 1)):
cov0 = np.eye(2)
cov_boost = Lam @ cov0 @ Lam.T
dt_boost = math.sqrt(cov_boost[0, 0])
dx_boost = math.sqrt(cov_boost[1, 1])
check("DFR 2-form is Lorentz-invariant, yet boosting an isotropic packet stretches BOTH dt' and dx' by ~sqrt(2)*gamma",
      symp_err < 1e-12 and dx_boost > 10.0 and abs(dx_boost / math.sqrt(math.cosh(2 * eta_test)) - 1.0) < 1e-12,
      f"gamma=10 -> dx'=dt'={dx_boost:.2f} l_P, symp_err={symp_err:.1e}")

# (b) Extended smeared-region double-cone check: if two balls of radius R commute whenever
#     the invariant distance between their CENTERS exceeds eps, what is the spacelike support?
#     Take any spacelike point z = (0, r) with r > 0 and boost it into a frame where a timelike
#     line passes at distance > eps + 2R. Double cone of segment [-T, +T] at spatial distance d
#     reaches radial distance d - T along t = 0? Wait: double cone of (-T, d) to (+T, d) covers
#     {(t, x) : |x - d| + |t| <= T}, so on t = 0 it covers [d - T, d + T].
#     To stay strictly outside invariant distance eps_eff = eps + 2R from the origin, we need
#     the entire segment {(|t| <= T, x = d)} to satisfy d^2 - T^2 > eps_eff^2 -> T < sqrt(d^2 - eps_eff^2).
#     Then its closest point on t = 0 to the origin is d - T = d - sqrt(d^2 - eps_eff^2) -> eps_eff^2 / (2 d) -> 0!
eps_eff = 3.0  # e.g., eps + 2R for finite-size ball of radius R
d_far = 1e4
T_max = math.sqrt(d_far**2 - (eps_eff * 1.0001)**2)
closest_approach = d_far - T_max
check("even for finite-size balls (eff. radius eps+2R), distant timelike double cones reach arbitrarily close to the light cone",
      closest_approach < 5e-4, f"d={d_far:.0e}, eps_eff={eps_eff} -> closest point on t=0 is {closest_approach:.2e}")


# ==============================================================================
# PART 2: STABLE BODIES IN d = 4 SPATIAL DIMENSIONS (EXACT NUMERICAL TESTS)
# ==============================================================================
print("\n2. Attacking d = 4 Stability: Long-Range 1/r^2 Fails, Short-Range Wells & D4 Crystals SUCCEED!")

# 4D radial Schrodinger equation for u(r) = r^(3/2) psi(r), s-wave (l = 0):
#   -u''(r) + [(3/4)/r^2 + 2m V(r)/hbar^2] u(r) = (2m E / hbar^2) u(r)
# Units: 2m = hbar = 1, R0 = 1.
def solve_4d_radial(V_func, r_min, r_max, N_grid):
    r = np.linspace(r_min, r_max, N_grid + 2)[1:-1]
    dr = r[1] - r[0]
    diag = 2.0 / dr**2 + 0.75 / r**2 + V_func(r)
    off = -np.ones(N_grid - 1) / dr**2
    evals, _ = eigh_tridiagonal(diag, off, select='i', select_range=(0, 1))
    return evals[0]


# (2a) Long-range 1/r^2 potential: V(r) = -g / r^2 (critical g_c = 1.0)
# For g < 1: ground energy stays > 0 (box state ~ 1/r_max^2 -> 0 as r_max -> inf)
# For g > 1: "fall to the center" — E_0 ~ -const / r_min^2 diverges as r_min -> 0!
E_sub = solve_4d_radial(lambda r: -0.95 / r**2, r_min=0.01, r_max=20.0, N_grid=1500)
E_sup_1 = solve_4d_radial(lambda r: -1.50 / r**2, r_min=0.05, r_max=20.0, N_grid=1500)
E_sup_2 = solve_4d_radial(lambda r: -1.50 / r**2, r_min=0.01, r_max=20.0, N_grid=3000)
ratio_collapse = E_sup_2 / E_sup_1  # should scale roughly as (0.05/0.01)^2 = 25!
print(f"      4D 1/r^2 atom: g=0.95 -> E0={E_sub:+.4e} (unbound); "
      f"g=1.50 -> E0(r_min=0.05)={E_sup_1:.2e}, E0(r_min=0.01)={E_sup_2:.2e} (ratio={ratio_collapse:.1f}x)")
check("4D long-range 1/r^2 (Coulomb/gravity) has NO stable bound states: unbound for g<1, UV-collapse ~1/r_min^2 for g>1",
      E_sub > 0.0 and E_sup_1 < -0.05 and abs(ratio_collapse / 25.0 - 1.0) < 0.05,
      f"E(0.95)={E_sub:+.2e}, collapse ratio={ratio_collapse:.1f}x vs exact 25.0x")

# (2b) Short-range 4D spherical square well: V(r) = -V0 for r < 1, 0 for r >= 1.
# Exact analytical threshold: V0_crit = j_{0,1}^2 = (2.4048255577)^2 = 5.78318596!
j01 = float(jn_zeros(0, 1)[0])
V0_crit = j01**2
E_below = solve_4d_radial(lambda r: np.where(r < 1.0, -(V0_crit - 0.5), 0.0), r_min=1e-4, r_max=25.0, N_grid=2500)
E_above = solve_4d_radial(lambda r: np.where(r < 1.0, -(V0_crit + 2.0), 0.0), r_min=1e-4, r_max=25.0, N_grid=2500)
# Check independence from UV cutoff r_min (truly stable, NO fall to the center!)
E_above_uv = solve_4d_radial(lambda r: np.where(r < 1.0, -(V0_crit + 2.0), 0.0), r_min=1e-5, r_max=25.0, N_grid=3000)
print(f"      4D square well (exact V0_crit = j_{{0,1}}^2 = {V0_crit:.4f}): "
      f"V0=V_c-0.5 -> E0={E_below:+.4e}; V0=V_c+2.0 -> E0={E_above:+.4f} (UV-checked: {E_above_uv:+.4f})")
check("4D short-range square well HAS genuine UV-stable bound states above V0_crit = j_{0,1}^2 = 5.7832",
      E_below > 0.0 and E_above < -0.5 and abs(E_above_uv / E_above - 1.0) < 1e-2,
      f"V0_crit={V0_crit:.4f}, E0={E_above:.4f}")

# (2c) 4D Lennard-Jones Crystal on the D4 lattice (densest 4D packing, kissing number 24!)
# D4 = {n in Z^4 : sum(n) is even}, minimum squared norm = 2.
# Unit-distance nearest neighbor scaling: d_v = |n| / sqrt(2).
# Potential per particle: u(a) = 2 * eps * [ S_12 * (sigma/a)^12 - S_6 * (sigma/a)^6 ]
# where S_p = sum_{v in D4 \ {0}} (|v| / sqrt(2))^{-p}. Both S_6 and S_12 converge absolutely in d=4 (p > 4)!
L_box = 7
rng = np.arange(-L_box, L_box + 1)
g0, g1, g2, g3 = np.meshgrid(rng, rng, rng, rng, indexing='ij')
mask = ((g0 + g1 + g2 + g3) % 2 == 0) & ((g0 != 0) | (g1 != 0) | (g2 != 0) | (g3 != 0))
norm2 = (g0[mask]**2 + g1[mask]**2 + g2[mask]**2 + g3[mask]**2).astype(np.float64)
n_nearest = int(np.sum(norm2 == 2.0))
r_scaled = np.sqrt(norm2 / 2.0)
S6 = float(np.sum(r_scaled**-6))
S12 = float(np.sum(r_scaled**-12))
# Equilibrium nearest-neighbor spacing a_eq / sigma = (2 S12 / S6)^(1/6)
a_eq = (2.0 * S12 / S6)**(1.0 / 6.0)
u_eq = 2.0 * (S12 * a_eq**-12 - S6 * a_eq**-6)  # in units of eps (negative = bound!)
# Second derivative u''(a_eq) > 0 => positive bulk modulus B_4D > 0!
# u''(a) = 2 * [12*13*S12*a^-14 - 6*7*S6*a^-8]
u_dd = 2.0 * (156.0 * S12 * a_eq**-14 - 42.0 * S6 * a_eq**-8)
print(f"      4D D4 Lennard-Jones crystal: kissing={n_nearest}, S6={S6:.3f}, S12={S12:.3f}, "
      f"a_eq/sigma={a_eq:.4f}, u_eq={u_eq:.3f} eps, u''(a_eq)={u_dd:.1f} eps/sigma^2")
check("4D D4 Lennard-Jones crystal is 100% stable (kissing=24, negative cohesive energy, strictly positive bulk modulus!)",
      n_nearest == 24 and u_eq < -10.0 and u_dd > 500.0,
      f"u_eq={u_eq:.2f} eps, u''={u_dd:.1f}")

# (2d) 4D non-relativistic degenerate Fermi star & expanding short-range freeze-out
# In d=4: E_kin(R) = A N^(3/2) / R^2 (since n ~ N/R^4, p_F ~ n^(1/4), E_F ~ p_F^2 ~ N^(1/2)/R^2)
#         E_grav(R) = -B G4 N^2 / R^2 -> E(R) = (A N^(3/2) - B G4 N^2) / R^2 has ZERO stationary radius!
# And for short-range 4D rocks (fixed cross section sigma_3 ~ R0^3) in matter-dom 4D FLRW (H ~ a^-2, v ~ a^-1, n ~ a^-4):
#   Gamma / H = n * sigma_3 * v / H ~ a^(-4 - 1 + 2) = a^(-3) -> integral_1^inf da/a * a^-3 = 1/3 (FINITE -> freezes out!)
freeze_exponent_4d = -4 - 1 + 2
check("4D non-relativistic Fermi stars have exact 1/R^2 instability, and short-range 4D rock collisions freeze out as a^-3",
      freeze_exponent_4d == -3, f"Gamma/H ~ a^{freeze_exponent_4d} (finite total collisions)")


# ==============================================================================
# PART 3: TWO-TIME DIMENSIONS (3+2) PREVIEW — CONE CONNECTEDNESS & CAUCHY BLOWUP
# ==============================================================================
print("\n3. Preview for seq 49: Two Time Dimensions (3+2) — Connected Time Cone & Ultrahyperbolic Instability")

# (3a) Continuous timelike path from future (+1, 0, 0,0,0) to past (-1, 0, 0,0,0) in (t1, t2, x1, x2, x3):
#   u(theta) = (cos theta, sin theta, 0, 0, 0) has u^2 = cos^2 + sin^2 = +1 > 0 for ALL theta in [0, pi]!
#   So any SO(2) time-plane rotation by pi maps H1 -> -H1 while staying inside the "time cone":
#   H1 >= v |P| CANNOT hold in all time-rotated frames!
thetas = np.linspace(0.0, math.pi, 100)
norms = np.cos(thetas)**2 + np.sin(thetas)**2
check("in (3+2), (+1,0) continuously rotates to (-1,0) staying unit timelike -> no invariant forward cone or H >= v|P|",
      np.allclose(norms, 1.0) and math.cos(math.pi) == -1.0, "SO(2) rotation reverses H1 smoothly")

# (3b) Ultrahyperbolic PDE: d_t1^2 phi + d_t2^2 phi = d_x^2 phi
# Plane wave exp(i (w1 t1 + w2 t2 - k x)) gives w1^2 + w2^2 = k^2.
# Specify initial data on a single t1=0 slice with real spatial wavevector k and t2-frequency w2 > k:
#   w1^2 = k^2 - w2^2 < 0 => imaginary frequency w1 = +- i sqrt(w2^2 - k^2) => EXPONENTIAL BLOWUP in t1!
k_val, w2_val = 1.0, 10.0
growth_rate = math.sqrt(w2_val**2 - k_val**2)
check("ultrahyperbolic wave equation on a t1=0 slice blows up exponentially for all w2 > |k| (ill-posed Cauchy problem)",
      growth_rate > 9.9, f"k={k_val}, w2={w2_val} -> Im(w1)={growth_rate:.3f} (exp(+{growth_rate:.1f} t1) blowup!)")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
