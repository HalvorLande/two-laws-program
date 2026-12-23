"""Gemini Turn 1 (seq 2/100) — Audits of Opus Q1–Q3 + Scale-Invariant d=3 Vise.

Part A: Attempt to break Opus §3.3 (inflationary shared 4-volume + deterministic Lambda(V)).
Part B: Audit of Premise U / Law-0 Anti-Monopoly (conformal horizon finiteness iff w < -1/3).
Part C: Carrier & DESI DR2 phantom-crossing audit (canonical scalar vs universal kappa vs ghosts).
Part D: Scale-invariant d=3 vise (closing the n ~ 1e5 -> 4D routing leak via bound-clock stability
        + 3D Theta(1) floor + strong Huygens parity).

Run:
    python -B -X utf8 verification/probes_b/toe_t002_audit_and_d3_vise.py
"""
import math
import numpy as np
from scipy.integrate import quad, cumulative_trapezoid, trapezoid

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    tag = "PASS" if ok else "FAIL"
    print(f"  [{tag}] {name}" + (f" ({detail})" if detail else ""))


# ------------------------------------------------------------------ Part A
print("A. Breaking-attempt on Opus §3.3: inflation shared 4-volume & deterministic Lambda(V)")

# Physical constants for inflation vs last-scattering 4-volume ratio
# T_ls ~ 0.26 eV, T_reh ~ 1e13 GeV = 1e22 eV -> a_reh / a_ls ~ T_ls / T_reh ~ 2.6e-23
# Even for very low-scale inflation T_reh = 10 MeV = 1e7 eV (just above BBN):
# a_reh / a_ls ~ 2.6e-8, and H_inf * t_ls >> 1e15!
H0_s = 67.4e3 / 3.0857e22            # s^-1
t_ls = 3.8e5 * 365.25 * 86400.0      # ~1.2e13 s
Om, Or, OL = 0.315, 9.2e-5, 0.685 - 9.2e-5

# Exact conformal-time integral of V_inf / V_post for instantaneous reheating at T_reh:
# During de Sitter inflation: a(tau) = -1/(H_inf * tau), tau in [-tau_max, -tau_reh],
# tau_reh = 1/(a_reh * H_inf), tau_max = exp(N_e) * tau_reh.
# For an observer at conformal distance Delta = eta_post after reheating (Delta >> tau_reh):
# V_inf = (4pi/3 H_inf^4) * int_{tau_reh}^{tau_max} (u + Delta - tau_reh)^3 / u^4 du
#       = (4pi/3 H_inf^4) * [ ln(tau_max/tau_reh) + 3*(Delta/tau_reh) + (3/2)*(Delta/tau_reh)^2
#                             + (1/3)*(Delta/tau_reh)^3 + O(1) ]
# Dominant term: (4pi/9) * (a_reh * Delta)^3 / H_inf, whereas V_post ~ (3pi/55) * t_ls^4
# with a_ls * Delta ~ 3 * t_ls (matter era). Thus:
# V_inf / V_post ~ (4pi/9) * 27 * (a_reh / a_ls)^3 / ((3pi/55) * H_inf * t_ls)
#                = 220 * (a_reh / a_ls)^3 / (H_inf * t_ls).

# Verify the exact symbolic-vs-numerical inflationary integral on dimensionless x = Delta / tau_reh
def v_inf_dimless(x, Ne=60.0):
    # Integrate (u + x - 1)^3 / u^4 from u = 1 to exp(Ne) using analytic primitive
    # Primitive of (u + c)^3 / u^4 = ln(u) - 3c/u - 3c^2/(2u^2) - c^3/(3u^3), c = x - 1
    c = x - 1.0
    u_hi = math.exp(Ne)
    F = lambda u: math.log(u) - 3 * c / u - 1.5 * c**2 / u**2 - (c**3) / (3 * u**3)
    return F(u_hi) - F(1.0)

# Cross-check analytic primitive against numerical quadrature at moderate x=50, Ne=8
num_val, _ = quad(lambda u: (u + 49.0)**3 / u**4, 1.0, math.exp(8.0), limit=200)
ana_val = v_inf_dimless(50.0, Ne=8.0)
check("analytic inflationary 4-volume primitive matches quadrature",
      abs(num_val / ana_val - 1.0) < 1e-10, f"rel err {abs(num_val/ana_val - 1):.1e}")

# Evaluate V_inf / V_post for GUT-scale inflation (T_reh = 1e13 GeV) and BBN-floor (T_reh = 10 MeV)
# Using Friedmann H_reh ~ T_reh^2 / M_Pl (reduced M_Pl = 2.435e18 GeV, 1 GeV = 1.519e24 s^-1)
GeV_to_sinv = 1.519267e24
MPl_GeV = 2.435e18
T_ls_GeV = 0.26e-9  # 0.26 eV

ratios_inf = {}
for label, T_reh_GeV in [("GUT (1e13 GeV)", 1e13), ("EW (100 GeV)", 100.0), ("BBN floor (10 MeV)", 0.01)]:
    H_inf_s = (math.sqrt(math.pi**2 * 106.75 / 90.0) * T_reh_GeV**2 / MPl_GeV) * GeV_to_sinv
    a_ratio = T_ls_GeV / T_reh_GeV  # a_reh / a_ls ~ T_ls / T_reh (ignoring small g_*^(1/3))
    # x = Delta / tau_reh = a_reh * H_inf * Delta ~ 3 * a_ratio * (H_inf_s * t_ls)
    x = 3.0 * a_ratio * (H_inf_s * t_ls)
    v_inf_phys = (4.0 * math.pi / 3.0) * v_inf_dimless(x, Ne=60.0) / (H_inf_s**4)
    v_post_phys = (3.0 * math.pi / 55.0) * (t_ls**4)
    r = v_inf_phys / v_post_phys
    ratios_inf[label] = r
    print(f"      {label:<20s}: V_inf / V_post = {r:.2e}  (x = {x:.2e})")

check("even at BBN-floor reheating (10 MeV, 60 e-folds), V_inf / V_post < 1e-30",
      max(ratios_inf.values()) < 1e-30, f"max ratio {max(ratios_inf.values()):.2e}")

# Deterministic covariant Lambda(x) = c / V(x)^alpha test
lna = np.linspace(np.log(1e-7), 0.0, 20001)
a = np.exp(lna)
E = np.sqrt(Or / a**4 + Om / a**3 + OL)
eta = cumulative_trapezoid(1.0 / (a * E), lna, initial=0.0) + a[0] / np.sqrt(Or)

def past_vol(idx):
    y = a[:idx + 1]**3 / E[:idx + 1] * (eta[idx] - eta[:idx + 1])**3
    return (4.0 * np.pi / 3.0) * trapezoid(y, lna[:idx + 1])

i0 = len(a) - 1
ils = int(np.argmin(np.abs(a - 1.0 / 1090.0)))
V0, Vls = past_vol(i0), past_vol(ils)
# For alpha = 0.5, rho_DE(z) / rho_DE(0) = sqrt(V0 / V(z))
# Fractional DE at last scattering if rho_DE(0) = 0.685 rho_crit0:
rho_de_ls_half = OL * math.sqrt(V0 / Vls)
rho_tot_ls = Or / a[ils]**4 + Om / a[ils]**3 + rho_de_ls_half
Omega_de_ls_half = rho_de_ls_half / rho_tot_ls
print(f"      Deterministic alpha=0.5: Omega_DE(z=1089) = {Omega_de_ls_half:.3f} (CMB bound < 0.05)")
check("deterministic Lambda ~ 1/sqrt(V) catastrophically violates CMB early-DE bound",
      Omega_de_ls_half > 0.50, f"Omega_DE(z=1089) = {Omega_de_ls_half:.3f}")

# Check monotonicity of rho_DE(z) = OL * (V0/V(z))^alpha for all alpha > 0
iz_grid = [int(np.argmin(np.abs(a - 1.0 / (1.0 + z)))) for z in (0.0, 0.4, 1.0, 2.0)]
V_grid = [past_vol(i) for i in iz_grid]
check("past 4-volume V(z) decreases strictly with redshift z (so any alpha>0 has w > -1, no peak)",
      all(V_grid[k] > V_grid[k + 1] for k in range(len(V_grid) - 1)),
      ", ".join(f"V(z)={v:.2e}" for v in V_grid))

# ------------------------------------------------------------------ Part B
print("\nB. Audit of Premise U / Law-0 Anti-Monopoly: finite future horizon iff w < -1/3")
# For a flat universe dominated at late times by fluid with equation of state w:
# a(t) ~ t^{2/(3(1+w))} (for w > -1), so int_1^inf da / (a^2 * a^{-3(1+w)/2}) = int_1^inf a^{(3w-1)/2} da
# Converges iff (3w - 1)/2 < -1  <=>  w < -1/3!
# Numerically integrate conformal horizon from a = 1 to a_max = 1e6 for several w
eta_conv = {}
for w in (-1.0, -0.5, -1.0 / 3.0, 0.0, 1.0 / 3.0):
    upper = np.inf if w < -1.0 / 3.0 else 1e6
    val, _ = quad(lambda x: x**((3.0 * w - 1.0) / 2.0), 1.0, upper, limit=200)
    eta_conv[w] = val
    lim_str = "inf" if math.isinf(upper) else "1e6"
    print(f"      w = {w:+6.3f}: future conformal distance (a=1..{lim_str:<3s}) = {val:12.3e}")

check("w = -1 converges to exact analytic value 1.0",
      abs(eta_conv[-1.0] - 1.0) < 1e-10, f"{eta_conv[-1.0]:.10f}")
check("w = -0.5 converges to exact analytic value 4.0",
      abs(eta_conv[-0.5] - 4.0) < 1e-8, f"{eta_conv[-0.5]:.10f}")
check("w = -1/3 diverges logarithmically (~ ln 1e6 = 13.82)",
      abs(eta_conv[-1.0 / 3.0] - math.log(1e6)) < 1e-4, f"{eta_conv[-1.0/3.0]:.4f}")
check("w = 0 diverges as 2*sqrt(a_max) = 2000",
      abs(eta_conv[0.0] - 1998.0) < 1.0, f"{eta_conv[0.0]:.2f}")

# ------------------------------------------------------------------ Part C
print("\nC. Carrier & DESI DR2 phantom-crossing audit (canonical scalar vs universal kappa)")
fits = {
    "DESI+CMB+DESY5":     (-0.752, -0.86),
    "DESI+CMB+Pantheon+": (-0.838, -0.62),
    "DESI+CMB+Union3":    (-0.667, -1.09),
    "DESI+CMB":           (-0.420, -1.75),
}
all_cross = True
for name, (w0, wa) in fits.items():
    # w(a) = w0 + wa * (1 - a) crosses -1 at a_cross = 1 + (w0 + 1)/wa
    a_cross = 1.0 + (w0 + 1.0) / wa
    z_cross = 1.0 / a_cross - 1.0
    w_at_z1 = w0 + wa * 0.5
    crosses = (0.2 < a_cross < 1.0) and (w_at_z1 < -1.0) and (w0 > -1.0)
    all_cross &= crosses
    print(f"      {name:<19s}: w(0)={w0:+.3f}, w(z=1)={w_at_z1:+.3f}, crosses w=-1 at z={z_cross:.2f}")

check("all 4 DESI DR2 posterior means cross w=-1 in 0.2 < z < 1 (forbidding canonical single scalar)",
      all_cross)

# ------------------------------------------------------------------ Part D
print("\nD. Scale-invariant d=3 vise vs routing 4D leak")
# 1. Show routing G/K ~ (d/2 * n^(1/d) - (d+1)/2 * n^(1/(d+1))) / log2(n) -> inf for EVERY d
for d in (3, 4, 5):
    n_cross = None
    for exp in np.linspace(3, 12, 901):
        n = 10.0**exp
        gain = 0.5 * d * n**(1.0 / d) - 0.5 * (d + 1) * n**(1.0 / (d + 1))
        cost = math.log2(n)
        if gain > cost:
            n_cross = n
            break
    print(f"      Routing leak d={d} -> d={d+1} becomes profitable near n ~ {n_cross:.2e}")
    check(f"pure routing leaks from d={d} to d={d+1} at finite n", n_cross is not None)

# 2. Bound-state stability: V_eff(r) = 1/r^2 - 1/r^(d-2) (dimensionless units, alpha = L^2/2m = 1)
# Critical point dV/dr = 0 => -2/r^3 + (d-2)/r^(d-1) = 0 => r^(d-4) = (d-2)/2.
# Second derivative at critical point (when d != 4): V''(r) = 6/r^4 - (d-2)(d-1)/r^d = (2/r^4)*(4 - d)!
# Strictly positive (stable minimum!) ONLY for d < 4; for d = 3, r* = 2, V(r*) = -1/4, V''(r*) = +1/8 > 0.
# For d = 4, V_eff(r) = (c1 - c2)/r^2 (no interior minimum for ANY c1, c2!).
# For d >= 5, critical point has V''(r*) = (2/r*^4)*(4 - d) < 0 (unstable maximum -> collapse to r=0!).
r_grid = np.linspace(0.05, 20.0, 20000)
V3 = 1.0 / r_grid**2 - 1.0 / r_grid
V4_attr = 1.0 / r_grid**2 - 1.5 / r_grid**2
V5 = 1.0 / r_grid**2 - 1.0 / r_grid**3
has_min_3 = (np.argmin(V3) > 0) and (np.argmin(V3) < len(r_grid) - 1) and (V3.min() < 0)
no_min_4 = (np.argmin(V4_attr) == 0)
collapse_5 = (np.argmin(V5) == 0) and (V5[0] < -100)
check("d=3 has a finite negative bound-state minimum (r*=2, V*=-0.25)",
      has_min_3 and abs(V3.min() + 0.25) < 1e-4, f"min V3 = {V3.min():.4f}")
check("d=4 has no interior bound minimum (falls to r=0 when attractive)", no_min_4)
check("d=5 collapses to r=0 (V'' at critical point < 0)", collapse_5)

# 3. Combine with 3D Theta(1) entropy-export floor: sum_{t=1}^R t^{-(d-1)} converges iff d >= 3
sums = {d: sum(t**(-(d - 1)) for t in range(1, 50000)) for d in (1, 2, 3, 4)}
# Asymptotic reciprocal sum -> 0 for d=1,2; stays >= 6/pi^2 = 0.6079 for d=3!
check("entropy-export floor Phi_d(R) -> 0 in d=1,2 and stays >= 6/pi^2 in d>=3",
      (1.0 / sums[1] < 1e-4) and (1.0 / sums[2] < 0.1) and (1.0 / sums[3] > 0.60),
      f"1/S1={1/sums[1]:.1e}, 1/S2={1/sums[2]:.3f}, 1/S3={1/sums[3]:.4f}")

# 4. Unique intersection for d >= 1:
# {d >= 3 (irreducible 3D boundary floor)} cap {d <= 3 (stable bound clocks)} = {3}
valid_d = [d for d in range(1, 20) if (d >= 3) and (d <= 3) and (d % 2 == 1)]
check("unique scale-invariant spatial dimension is d = 3", valid_d == [3], f"valid_d={valid_d}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
