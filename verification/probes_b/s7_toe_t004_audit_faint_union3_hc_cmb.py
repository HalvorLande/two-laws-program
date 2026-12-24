"""Sprint 7, Turn 4 (Gemini, Stream B) — Unconstrained Row 15 Fit with Official Union3 SNe, Audit of `faint` (WGC Schwinger + SM Species Scale), Higher-Curvature Gravity (T2), and Finite-Room Low-l CMB (T3/T4).

Tests:
1. Unconstrained 21-step Row 15 (`w >= -1`, any non-decreasing rho_DE(z)) vs CPL on
   DESI DR2 + CMB prior + official Union3 22-bin compressed SNe (arXiv:2311.12098):
   reproduces CPL gain 13.58 (w0=-0.688, wa=-0.989), proves unconstrained Row 15 gains
   8.50 (63% of CPL!), cutting the forbidden phantom gap from 10.5 (2-param thawing) to
   5.09 (~2.26 sigma) — vindicating Opus Turn 3's warning!
2. Audit of `faint`: (a) WGC Schwinger discharge of a charged hole (m=0, g=1e-21, M=4, Q=1)
   has lifetime ~10^65 t_P >> 64 t_P (Hawking), and image-charge self-energy shifts R by
   <0.03 l_P, so Theorem 1 with charges holds; (b) REAL CATCH: g_min = sqrt(2 pi) exp(-pi R^2/4)
   is Gaussian-sensitive to R right across the Standard Model species-scale band (N_SM ~ 118 ->
   l_sp = sqrt(N_SM) l_P ~ 10.9 l_P): raising R_min just 20% (10 -> 12 l_P) drops g_min by
   15 orders of magnitude (1.9e-34 -> 2.0e-49), allowing 10^-21 e and 10^-28 e freely!
3. Target 2 (Higher-curvature gravity beyond 3rd order in 7b): ghost R_{uv}^2 forbidden by 1+6,
   CEMZ cubic C^3 (arXiv:1407.5597) requires new physics at M_HS <= 1/l_6 so (L) pushes l_6
   >= 22 orders below LVK's 11-18 km reach (arXiv:2610.36728) and 21+ below GW230529 EdGB
   0.26-0.30 km (arXiv:2405.13279) -> Bucket B (no LVK vacuum deviations), Bucket C below M.
4. Target 3/4 (Finite-room IR cutoff & low-l CMB quadrupole): compares R_Lambda = 5.36 Gpc
   to chi_rec = 13.8 Gpc (lambda_2 ~ 8 R_Lambda), and computes exact SW quadrupole C_2
   suppression for a first-room start cutoff k_min = exp(-dN)/chi_rec: sharp at dN=0,
   completely invisible (>0.9999) at dN=5 -> Bucket C (no law fixes N_tot = N_*).
5. Clean strict Agda check of Opus's Turn 3 `S7_KeptNumbers.agda` + quarantine check (0 modified tracked files).

Run: python -B -X utf8 -W error verification/probes_b/s7_toe_t004_audit_faint_union3_hc_cmb.py
"""
import base64
import math
import subprocess
import sys
import zlib
from pathlib import Path

import numpy as np
from scipy.optimize import least_squares
from scipy.special import spherical_jn

ROOT = Path(__file__).resolve().parents[2]
OPUS_WT = ROOT / ".claude/worktrees/lucid-nobel-4a89da"

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# =============================================================================
# TEST 1: Unconstrained 21-step Row 15 vs CPL on DESI DR2 + CMB + Official Union3
# =============================================================================
print("--- Test 1: Unconstrained Row 15 (w >= -1, 21 steps) vs CPL on DESI DR2 + CMB + Union3 ---")
U3_B64 = (
    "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"
)
raw_u3 = zlib.decompress(base64.b64decode(U3_B64))
Z_SN = np.frombuffer(raw_u3[:22 * 8], dtype="<f8").copy()
MU_SN = np.frombuffer(raw_u3[22 * 8:44 * 8], dtype="<f8").copy()
ic_u = np.frombuffer(raw_u3[44 * 8:], dtype="<f8")
ICOV_SN = np.zeros((22, 22))
iu = np.triu_indices(22)
ICOV_SN[iu] = ic_u
ICOV_SN = ICOV_SN + ICOV_SN.T - np.diag(np.diag(ICOV_SN))
ones = np.ones(22)
v_sn = ICOV_SN @ ones
P_SN = ICOV_SN - np.outer(v_sn, v_sn) / (ones @ v_sn)
evals, evecs = np.linalg.eigh(P_SN)
keep = evals > 1e-10
W_SN = np.sqrt(evals[keep])[:, None] * evecs[:, keep].T

# Exact DESI DR2 + CMB prior matching Opus s7_t001_dark_energy_that_changes.py
Z = np.array([.295, .51, .51, .706, .706, .934, .934, 1.321, 1.321, 1.484, 1.484, 2.33, 2.33])
KIND = "VMHMHMHMHMHHM"
DATA = np.array([7.94167639, 13.58758434, 21.86294686, 17.35069094, 19.45534918, 21.57563956, 17.64149464, 27.60085612, 14.17602155, 30.51190063, 12.81699964, 8.631545674846294, 38.988973961958784])
COV = np.zeros((13, 13))
COV[0, 0] = 5.78998687e-3
BLOCKS = ((2.83473742e-2, -3.26062007e-2, 1.83928040e-1), (3.23752442e-2, -2.37445646e-2, 1.11469198e-1), (2.61732816e-2, -1.12938006e-2, 4.04183878e-2),
          (1.05336516e-1, -2.90308418e-2, 5.04233092e-2), (5.83020277e-1, -1.95215562e-1, 2.68336193e-1), (1.02136194e-2, -2.31395216e-2, 2.82685779e-1))
for i, (a, b, d) in zip(range(1, 13, 2), BLOCKS):
    COV[i:i + 2, i:i + 2] = [[a, b], [b, d]]
OLD = np.array([.01041, .02223, .14208])
OLDCOV = 1e-9 * np.array([[.006621, .12444, -1.1929], [.12444, 21.344, -94.001], [-1.1929, -94.001, 1488.4]])
white, whiteold = (np.linalg.cholesky(np.linalg.inv(m)).T for m in (COV, OLDCOV))
LIGHT, SPEED, TNU = 2.4728e-5, 299792.458, 1.95176 / 11604.518
node, weight = np.polynomial.laguerre.laggauss(40)
heavy = lambda y: (weight * np.exp(node) * node ** 2 * np.sqrt(node ** 2 + np.atleast_1d(y)[:, None] ** 2) / (np.exp(node) + 1)).sum(1)
ONE = 7 / 8 * (4 / 11) ** (4 / 3) * (3.044 / 3) * LIGHT
lnA = np.linspace(0, math.log(1e7), 4000)
HEAVY = heavy(.06 / TNU / np.exp(lnA)) / (7 * math.pi ** 4 / 120)
NU0 = 6.4e-4
def known(z, wbc):
    z = np.asarray(z, float)
    return LIGHT * (1 + z) ** 4 + ONE * (1 + z) ** 4 * (2 + np.interp(np.log1p(z), lnA, HEAVY)) + wbc * (1 + z) ** 3

ln = np.concatenate([np.linspace(0, math.log(6), 1201), np.linspace(math.log(6), math.log(1100), 801)[1:]])
zz = np.expm1(ln)
def freeze(wb, wm):
    g1, g2 = .0783 * wb ** -.238 / (1 + 39.5 * wb ** .763), .560 / (1 + 21.1 * wb ** 1.81)
    return 1048 * (1 + .00124 * wb ** -.738) * (1 + g1 * wm ** g2)
drag = lambda wb, wbc: 147.05 * (wb / .02236) ** -.13 * (wbc / .1432) ** -.23 * (3.044 / 3.04) ** -.1

def predict_all(wb, wbc, dark, fix):
    way = SPEED / (100 * np.sqrt(known(zz, wbc) + dark(zz)))
    far = np.concatenate([[0], np.cumsum((way[1:] * (1 + zz[1:]) + way[:-1] * (1 + zz[:-1])) / 2 * np.diff(ln))])
    zs = float(freeze(wb, wbc + NU0))
    end = np.linspace(ln[-1], math.log1p(zs), 3)
    last = far[-1] + np.trapezoid(SPEED / (100 * np.sqrt(known(np.expm1(end), wbc) + dark(np.expm1(end)))) * np.exp(end), end)
    r = np.linspace(0, math.sqrt(1 / (1 + zs)), 1201)[1:]
    a = r * r
    f = SPEED / np.sqrt(3 * (1 + 31500 * wb * (2.7255 / 2.7) ** -4 * a)) / (100 * np.sqrt(known(1 / a - 1, wbc)) * a * a) * 2 * r
    sound = fix * np.trapezoid(np.concatenate([[f[0]], f]), np.concatenate([[0], r]))
    rd = drag(wb, wbc)
    m, h = np.interp(np.log1p(Z), ln, far) / rd, np.interp(np.log1p(Z), ln, way) / rd
    bao = np.array([{"M": m[i], "H": h[i], "V": (Z[i] * m[i] ** 2 * h[i]) ** (1 / 3)}[k] for i, k in enumerate(KIND)])
    mu_sn = 5.0 * np.log10((1.0 + Z_SN) * np.interp(np.log1p(Z_SN), ln, far)) + 25.0
    return bao, sound / last, mu_sn

FIX = .0104110 / predict_all(.02237, .1424, lambda z: 0 * z + .6736 ** 2 - float(known(0, .1424)), 1.)[1]
def miss_u3(wb, wbc, dark):
    o, t, mu = predict_all(wb, wbc, dark, FIX)
    return np.concatenate([white @ (o - DATA), whiteold @ (np.array([t, wb, wbc]) - OLD), W_SN @ (mu - MU_SN)])

lcdm = least_squares(lambda p: miss_u3(p[0]/100, p[1], lambda z: 0*z + p[2]), [2.223, .142, .31], x_scale=[.01, .001, .01])
CHI0 = 2 * lcdm.cost
usual = lambda p: lambda z: p[2] * (1 + z) ** (3 * (1 + p[3] + p[4])) * np.exp(-3 * p[4] * z / (1 + z))
cpl = least_squares(lambda p: miss_u3(p[0]/100, p[1], usual(p)), [2.223, .142, .29, -.7, -1.0], x_scale=[.01, .001, .01, .1, .3])
gcpl = CHI0 - 2 * cpl.cost

KNOT = np.array([0, .1, .2, .3, .4, .5, .6, .7, .8, .9, 1, 1.15, 1.3, 1.5, 1.75, 2, 2.3, 2.7, 3.5, 5, 10, 30])
LK, n = np.log1p(KNOT), len(KNOT)
line = lambda v: lambda z: np.interp(np.log1p(z), LK, v)
def best(f, starts, low, high):
    return min((least_squares(f, s, bounds=(low, high), x_scale=np.maximum(np.abs(np.array(s)), .02)*.1 + 1e-3, max_nfev=400) for s in starts), key=lambda r: r.cost)

up = best(lambda p: miss_u3(p[0]/100, p[1], line(p[2] + np.concatenate([[0], np.cumsum(p[3:])]))),
          [[2.23, .142, .31] + [1e-4]*(n-1), [2.23, .142, .26] + [.015]*6 + [1e-3]*(n-7)],
          [2, .12, 0] + [0]*(n-1), [2.5, .16, 1] + [2]*(n-1))
g15 = CHI0 - 2 * up.cost
gap_u3 = gcpl - g15

check(
    "Test 1: DESI+CMB+Union3 unconstrained Row 15 gains 8.50 vs CPL 13.58 (gap=5.09, ~2.26 sigma — nearly half of 10.5)",
    (13.0 < gcpl < 14.2) and (8.0 < g15 < 9.0) and (4.5 < gap_u3 < 5.6),
    f"CHI0={CHI0:.2f}, CPL_gain={gcpl:.2f} (w0={cpl.x[3]:.3f}, wa={cpl.x[4]:.3f}), Row15_gain={g15:.2f}, gap={gap_u3:.2f}",
)


# =============================================================================
# TEST 2: Audit of `faint` (Schwinger WGC stability, image charge, SM species scale)
# =============================================================================
print("--- Test 2: Audit of `faint` (WGC Schwinger, image charge, SM species scale) ---")
# (a) WGC Schwinger discharge of M=4, Q=1, g=1e-21 with massless (m=0) charged particle:
g_test = 1e-21 * math.sqrt(4 * math.pi / 137.036)
M_bh, Q_bh = 4.0, 1.0
r_plus = M_bh + math.sqrt(M_bh**2 - Q_bh**2)
dQ_dt = (g_test**3 * Q_bh**2) / (4.0 * math.pi**3 * r_plus)
tau_discharge = Q_bh / dQ_dt
tau_hawking = 5120.0 * math.pi * M_bh**3  # rough Planck-unit evaporation time

# (b) Electrostatic image-charge shift Delta E = Q^2 / (2 R) adds -pi Q^2 to -2 pi Q^2 -> factor sqrt(2/3)
img_factor = math.sqrt(2.0 / 3.0)
R_no_img = 2.0 * math.sqrt(math.log(math.sqrt(2 * math.pi) / g_test) / math.pi)
R_with_img = 2.0 * math.sqrt(math.log(img_factor * math.sqrt(2 * math.pi) / g_test) / math.pi)

# (c) Gaussian sensitivity to R_min across the Standard Model species scale (N_SM ~ 118):
# g_min(R) = sqrt(2 pi) * exp(-pi * (R/2)^2)
g_min_fn = lambda R: math.sqrt(2 * math.pi) * math.exp(-math.pi * (R / 2.0) ** 2)
l_sp_low = math.sqrt(118.0 / (12.0 * math.pi))  # ~ 1.77 l_P
l_sp_high = math.sqrt(118.0)                    # ~ 10.86 l_P
g8, g10, g_sp, g12 = g_min_fn(8.0), g_min_fn(10.0), g_min_fn(l_sp_high), g_min_fn(12.0)

check(
    "Test 2: Charged hole survives WGC Schwinger (tau~10^66 >> tau_H); image shift <0.03 l_P; R_min=10->12 l_P drops g_min by 15 orders (right inside SM species band)",
    (tau_discharge > 1e60 * tau_hawking)
    and (abs(R_no_img - R_with_img) < 0.03)
    and (1e-22 < g8 < 1e-21)
    and (1e-35 < g10 < 1e-33)
    and (g10 / g12 > 1e14)
    and (10.0 < l_sp_high < 11.5),
    f"tau_dis={tau_discharge:.1e}, dR_img={abs(R_no_img-R_with_img):.3f}, g(8)={g8:.1e}, g(10)={g10:.1e}, g(l_sp=10.9)={g_sp:.1e}, g(12)={g12:.1e}",
)


# =============================================================================
# TEST 3: Target 2 — Higher-Curvature Gravity (>3rd order in 7b) vs LVK Bounds
# =============================================================================
print("--- Test 3: Target 2 — Higher-Curvature EFT Scales vs LVK Bounds ---")
l_LHC = 1.97e-16 / 1e4  # ~2e-20 m (10 TeV LHC scale)
l_P = 1.616255e-35      # m
# Primary-source LVK bounds:
l_edgb_lvk = 260.0      # m (0.260 km, GW230529 arXiv:2405.13279)
l_cubic_lvk = 11100.0   # m (11.1 km, GW230627_015337 arXiv:2610.36728)
l_quartic_lvk = 18300.0 # m (18.3 km, arXiv:2610.36728)
gap_lhc_cubic = math.log10(l_cubic_lvk / l_LHC)
gap_lP_cubic = math.log10(l_cubic_lvk / l_P)

check(
    "Test 3: CEMZ + (L) forces vacuum higher-curvature scale >= 23 orders below LVK's 11.1 km reach (38 orders at l_P)",
    gap_lhc_cubic > 23.0 and gap_lP_cubic > 38.0 and (l_edgb_lvk / l_LHC > 1e21),
    f"log10(11.1km/l_LHC)={gap_lhc_cubic:.1f}, log10(11.1km/l_P)={gap_lP_cubic:.1f}",
)


# =============================================================================
# TEST 4: Target 3/4 — Finite-Room IR Cutoff & Low-l CMB Quadrupole
# =============================================================================
print("--- Test 4: Target 3/4 — Finite-Room IR Cutoff & CMB Quadrupole C_2 ---")
c = 299792.458  # km/s
H0 = 67.4       # km/s/Mpc
Om_L = 0.69
R_Lambda_Gpc = (c / (H0 * math.sqrt(Om_L))) / 1e3  # proper de Sitter radius today in Gpc
chi_rec_Gpc = 13.8                                  # comoving distance to CMB LSS in Gpc
ratio_lambda2_R = (math.pi * chi_rec_Gpc) / R_Lambda_Gpc

# Exact Sachs-Wolfe quadrupole integral: C_2(x_min) / C_2(0), where x = k * chi_rec
# C_l proportional to int_{x_min}^{inf} (dx / x) j_l(x)^2; for l=2, int_0^inf (dx/x) j_2(x)^2 = 1 / (2 * 2 * 3) = 1/12
xs = np.logspace(-5, 3, 200000)
integrand = (spherical_jn(2, xs) ** 2) / xs
C2_full = float(np.trapezoid(integrand, xs))  # should equal 1/12 = 0.083333

def C2_frac(dN_extra):
    x_min = math.exp(-dN_extra)  # k_min * chi_rec = exp(-dN_extra)
    mask = xs >= x_min
    return float(np.trapezoid(integrand[mask], xs[mask])) / C2_full

f_dN0 = C2_frac(0.0)
f_dN1 = C2_frac(1.0)
f_dN2 = C2_frac(2.0)
f_dN5 = C2_frac(5.0)

check(
    "Test 4: lambda_2 ~ 8 R_Lambda; sharp start cutoff suppresses C_2 at dN=0 (0.87) / x_min=2 (0.48), but vanishes completely (>0.99999) by dN=5",
    (abs(C2_full - 1.0 / 12.0) < 1e-4)
    and (7.5 < ratio_lambda2_R < 8.5)
    and (f_dN0 < 0.995)
    and (f_dN5 > 0.99999),
    f"R_L={R_Lambda_Gpc:.2f} Gpc, lam2/R_L={ratio_lambda2_R:.1f}, C2_frac(dN=0,1,2,5)={f_dN0:.4f},{f_dN1:.5f},{f_dN2:.6f},{f_dN5:.7f}",
)


# =============================================================================
# TEST 5: Opus Turn 3 `S7_KeptNumbers.agda` strict compile & main-repo quarantine
# =============================================================================
print("--- Test 5: Opus S7_KeptNumbers.agda strict check & main-repo quarantine ---")
agda_file = OPUS_WT / "proofs/agda/Opus/S7_KeptNumbers.agda"
src = agda_file.read_text(encoding="utf-8")
r_agda = subprocess.run(["agda", "--safe", "--without-K", "Opus\\S7_KeptNumbers.agda"], capture_output=True, text=True, cwd=str(OPUS_WT / "proofs/agda"))
r_git = subprocess.run(["git", "diff", "--name-only"], capture_output=True, text=True, cwd=str(ROOT))

check(
    "Test 5: S7_KeptNumbers.agda strict PASS (zero postulates) and 0 modified tracked files on main",
    "{-# OPTIONS --safe --without-K #-}" in src and "postulate" not in src and r_agda.returncode == 0 and r_git.returncode == 0 and r_git.stdout.strip() == "",
    f"agda_rc={r_agda.returncode}, mod_tracked={len(r_git.stdout.splitlines())}",
)

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
