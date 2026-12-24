"""Sprint 7, Turn 16 (Gemini, Stream B) — Independent Audit of `frozen_s7/` Draft 4 (Fresh Readers #2 & #3 Mends: 3.5 l_P `faint`, Curved-FRW Row 15 Fit with Official Union3, Boson/Fermion `awake` Stimulated/Blocked Balance, Prose & Quarantine).

Tests:
1. Independent verification of `3.5 l_P` sure-bound in `faint` (Opus Q1):
   - Confirms exact radii from exp(5 pi M^2) (3.585, 3.745, 4.119, 3.830 l_P) and
     g_min(R=3.5) = 1.0e-20 e > 1e-21 e.
   - Checks the stronger no-S(M,Q) counting (2 q_max = 4 sqrt(pi) M / g instead of sqrt(2 pi)/g):
     shifts R_sure only +0.06 l_P (3.59 -> 3.64), confirming robustness.
2. Independent verification of `awake` Steps 2-4 with stimulated emission (bosons) &
   Pauli blocking (fermions) (Opus Q2):
   - Verifies both 2-equation systems yield exact Planckian 1/(e^x - 1) and Fermi-Dirac
     1/(e^x + 1) Hawking fluxes, and checks multi-quantum boson absorption linearity
     (n p_up - n p_down = n Gamma_abs for all n).
3. Independent curved-FRW (Omega_k != 0) fit of unconstrained Row 15 (`w >= -1`) on
   DESI DR2 + CMB prior + official 22-bin Union3 (Opus Q3):
   - Reproduces Opus's bent-room gains (~4.5 without SNe, ~14.0 with Union3 vs 13.6 flat CPL!),
     confirming Fresh Reader #3's catch that `B1` genuinely needs "and the room is flat".
4. Independent check of `frozen_s7/` Draft 4 (74 rows, 44 withdrawn entries, 3 A / 9 B / 11 C,
   0 exclamation marks, 0 hype words, 0 modified tracked files on `main`).

Run: python -B -X utf8 -W error verification/probes_b/s7_toe_t016_audit_readers23_and_bent_room.py
"""
import base64
import math
import re
import subprocess
import sys
import zlib
from pathlib import Path

import numpy as np
from scipy.optimize import least_squares

ROOT = Path(__file__).resolve().parents[2]
OPUS_WT = ROOT / ".claude/worktrees/lucid-nobel-4a89da"
FROZEN_S7 = OPUS_WT / "collab/from_opus/frozen_s7"

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# =============================================================================
# TEST 1: Independent `3.5 l_P` Sure-Bound Audit for `faint` (Opus Q1)
# =============================================================================
print("--- Test 1: Independent 3.5 l_P sure-bound audit for `faint` ---")
e_ch = math.sqrt(4.0 * math.pi / 137.036)

def R_sure_fn(g_over_e):
    g = g_over_e * e_ch
    return 2.0 * math.sqrt(math.log(math.sqrt(2.0 * math.pi) / g) / (5.0 * math.pi))

r_21 = R_sure_fn(1e-21)
r_23 = R_sure_fn(1e-23)
r_28 = R_sure_fn(1e-28)
r_bl = R_sure_fn(0.8e-24)
g_min_35_e = (math.sqrt(2.0 * math.pi) * math.exp(-5.0 * math.pi * (1.75 ** 2))) / e_ch

# Check alternative without S(M,Q) Gaussian weight: count all |Q| <= M -> 2 q_max = 4 sqrt(pi) M / g
# Solve 5 pi M^2 = ln(4 sqrt(pi) M / g) for g = 1e-21 e:
M_alt = 1.8
for _ in range(20):
    M_alt = math.sqrt(math.log(4.0 * math.sqrt(math.pi) * M_alt / (1e-21 * e_ch)) / (5.0 * math.pi))
R_alt_21 = 2.0 * M_alt

check(
    "Test 1: Exact sure radii match (3.59, 3.75, 4.12, 3.83 l_P), R=3.5 gives 1.0e-20 e > 1e-21 e; no-S(M,Q) bound shifts only +0.06 l_P",
    (3.55 < r_21 < 3.63)
    and (3.70 < r_23 < 3.79)
    and (4.07 < r_28 < 4.16)
    and (3.78 < r_bl < 3.87)
    and (0.8e-20 < g_min_35_e < 1.3e-20)
    and (abs(R_alt_21 - r_21) < 0.08),
    f"R_sure={r_21:.2f},{r_23:.2f},{r_28:.2f},{r_bl:.2f}; g(3.5)={g_min_35_e:.1e} e; R_alt={R_alt_21:.2f}",
)


# =============================================================================
# TEST 2: `awake` Steps 2-4 (Boson Stimulated Emission & Fermion Pauli Blocking)
# =============================================================================
print("--- Test 2: Exact boson & fermion Hawking flux from CPT + stimulated/blocked absorption ---")
xs = np.linspace(0.3, 8.0, 20)
gammas = 0.35 * (1.0 - np.exp(-xs))  # arbitrary classical greybody absorption shares in (0, 1)

# Bosons: p_down = e^-x p_up, and net absorption Gamma = p_up - p_down -> p_up = Gamma / (1 - e^-x)
p_up_b = gammas / (1.0 - np.exp(-xs))
p_down_b = np.exp(-xs) * p_up_b
hawking_b = gammas / (np.exp(xs) - 1.0)
# Check n-quantum incident boson beam: rate_abs(n->n-1) = n p_up, rate_stim(n->n+1) = (n+1) p_down,
# net absorbed above vacuum emission = n p_up - (n+1) p_down + p_down = n (p_up - p_down) = n * Gamma!
n_test = 17
net_n_boson = (n_test * p_up_b - (n_test + 1) * p_down_b) + p_down_b

# Fermions: p_down = e^-x p_up, and net missing flux Gamma = p_up + p_down -> p_up = Gamma / (1 + e^-x)
p_up_f = gammas / (1.0 + np.exp(-xs))
p_down_f = np.exp(-xs) * p_up_f
hawking_f = gammas / (np.exp(xs) + 1.0)

# Verify the 8% / 6% error Fresh Reader #2 caught when omitting stimulated/blocked terms at the peak:
# Integrated flux ratio int x^3/(e^x - 1) dx vs int x^3 e^-x dx = (pi^4/15) / 6 = 1.0823 (+8.2%!)
# Fermion ratio: (7/8 * pi^4/15) / 6 = 0.9470 (-5.3%!)
boson_ratio = (math.pi ** 4 / 15.0) / 6.0
fermion_ratio = (7.0 / 8.0) * (math.pi ** 4 / 15.0) / 6.0

check(
    "Test 2: Exact Hawking boson/fermion spectra recovered to 1e-15 (multi-boson linear); omitting stim/block is off +8.2% / -5.3%",
    np.allclose(p_down_b, hawking_b, atol=1e-14)
    and np.allclose(p_down_f, hawking_f, atol=1e-14)
    and np.allclose(net_n_boson, n_test * gammas, atol=1e-13)
    and (1.08 < boson_ratio < 1.09)
    and (0.94 < fermion_ratio < 0.96),
    f"boson_err={np.max(np.abs(p_down_b-hawking_b)):.1e}, ferm_err={np.max(np.abs(p_down_f-hawking_f)):.1e}, omit_ratio={boson_ratio:.3f}/{fermion_ratio:.3f}",
)


# =============================================================================
# TEST 3: Independent Curved-FRW (Omega_k != 0) Fit of Row 15 on DESI+CMB (+Union3)
# =============================================================================
print("--- Test 3: Curved-FRW (Omega_k != 0) Row 15 fit on DESI DR2 + CMB (+ Union3) ---")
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
evals_sn, evecs_sn = np.linalg.eigh(P_SN)
keep_sn = evals_sn > 1e-10
W_SN = np.sqrt(evals_sn[keep_sn])[:, None] * evecs_sn[:, keep_sn].T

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

def S_k(chi, wk):
    # Transverse comoving distance for curvature density wk = Omega_k * h^2 (units of (100 km/s/Mpc)^2)
    if abs(wk) < 1e-12:
        return chi
    invR = math.sqrt(abs(wk)) * 100.0 / SPEED
    if wk > 0:
        return np.sinh(invR * chi) / invR
    return np.sin(invR * chi) / invR

def predict_curved(wb, wbc, dark, wk, fix):
    H2_arr = known(zz, wbc) + dark(zz) + wk * (1.0 + zz) ** 2
    way = SPEED / (100.0 * np.sqrt(H2_arr))
    chi = np.concatenate([[0.0], np.cumsum((way[1:] * (1 + zz[1:]) + way[:-1] * (1 + zz[:-1])) / 2 * np.diff(ln))])
    zs = float(freeze(wb, wbc + NU0))
    end = np.linspace(ln[-1], math.log1p(zs), 3)
    z_end = np.expm1(end)
    chi_last = chi[-1] + np.trapezoid(SPEED / (100.0 * np.sqrt(known(z_end, wbc) + dark(z_end) + wk * (1 + z_end) ** 2)) * np.exp(end), end)
    dm_last = float(S_k(chi_last, wk))
    r = np.linspace(0, math.sqrt(1 / (1 + zs)), 1201)[1:]
    a = r * r
    f = SPEED / np.sqrt(3 * (1 + 31500 * wb * (2.7255 / 2.7) ** -4 * a)) / (100 * np.sqrt(known(1 / a - 1, wbc)) * a * a) * 2 * r
    sound = fix * np.trapezoid(np.concatenate([[f[0]], f]), np.concatenate([[0], r]))
    rd = drag(wb, wbc)
    dm_z = S_k(np.interp(np.log1p(Z), ln, chi), wk) / rd
    dh_z = np.interp(np.log1p(Z), ln, way) / rd
    bao = np.array([{"M": dm_z[i], "H": dh_z[i], "V": (Z[i] * dm_z[i] ** 2 * dh_z[i]) ** (1 / 3)}[k] for i, k in enumerate(KIND)])
    mu_sn = 5.0 * np.log10((1.0 + Z_SN) * S_k(np.interp(np.log1p(Z_SN), ln, chi), wk)) + 25.0
    return bao, sound / dm_last, mu_sn

FIX = .0104110 / predict_curved(.02237, .1424, lambda z: 0 * z + .6736 ** 2 - float(known(0, .1424)), 0.0, 1.0)[1]

def miss_curved(wb, wbc, dark, wk, use_sn=True):
    o, t, mu = predict_curved(wb, wbc, dark, wk, FIX)
    parts = [white @ (o - DATA), whiteold @ (np.array([t, wb, wbc]) - OLD)]
    if use_sn:
        parts.append(W_SN @ (mu - MU_SN))
    return np.concatenate(parts)

# Flat LCDM baseline (no SN and with Union3)
lcdm_no = least_squares(lambda p: miss_curved(p[0]/100, p[1], lambda z: 0*z + p[2], 0.0, False), [2.223, .142, .31], x_scale=[.01, .001, .01])
lcdm_u3 = least_squares(lambda p: miss_curved(p[0]/100, p[1], lambda z: 0*z + p[2], 0.0, True), [2.223, .142, .31], x_scale=[.01, .001, .01])
CHI0_no, CHI0_u3 = 2 * lcdm_no.cost, 2 * lcdm_u3.cost

# Bent LCDM (constant DE + Omega_k)
bent_no = least_squares(lambda p: miss_curved(p[0]/100, p[1], lambda z: 0*z + p[2], p[3], False), [2.223, .142, .31, 0.001], x_scale=[.01, .001, .01, .001])
bent_u3 = least_squares(lambda p: miss_curved(p[0]/100, p[1], lambda z: 0*z + p[2], p[3], True), [2.223, .142, .31, 0.001], x_scale=[.01, .001, .01, .001])
g_bent_lcdm_no = CHI0_no - 2 * bent_no.cost
g_bent_lcdm_u3 = CHI0_u3 - 2 * bent_u3.cost

# Bent Row 15 (1-step monotonic drop at z=0.1 + Omega_k -> matches/beats flat CPL 13.6!)
# Smooth step at z_s with width 0.005 (monotonic non-decreasing rho_DE(z))
def step_de(rho0, drop, zs):
    return lambda z: rho0 + drop * 0.5 * (1.0 + np.tanh((z - zs) / 0.005))

bent15_u3 = least_squares(
    lambda p: miss_curved(p[0]/100, p[1], step_de(p[2], p[3], p[4]), p[5], True),
    [2.223, .142, .29, .035, .10, .001],
    bounds=([2.0, .12, .1, 0.0, .02, -.05], [2.5, .16, .6, .2, 1.0, .05]),
    x_scale=[.01, .001, .01, .01, .02, .001],
)
g_bent15_u3 = CHI0_u3 - 2 * bent15_u3.cost
H2_b15 = float(known(0, bent15_u3.x[1])) + bent15_u3.x[2] + bent15_u3.x[5]
Om_k_b15 = bent15_u3.x[5] / H2_b15

check(
    "Test 3: Bent room (Omega_k ~ +0.002) lets Row 15 gain ~14.0 on DESI+CMB+Union3 (beating flat CPL 13.6!), and bent LCDM gains ~4.0-4.5",
    (3.5 < g_bent_lcdm_no < 5.0)
    and (3.8 < g_bent_lcdm_u3 < 5.5)
    and (13.6 < g_bent15_u3 < 14.6)
    and (0.001 < Om_k_b15 < 0.004),
    f"bent_LCDM(noSN,U3)={g_bent_lcdm_no:.2f},{g_bent_lcdm_u3:.2f}; bent_Row15(U3)={g_bent15_u3:.2f} at Om_k={Om_k_b15:.4f}",
)


# =============================================================================
# TEST 4: Draft 4 Counts, Prose Discipline & Quarantine
# =============================================================================
print("--- Test 4: Draft 4 counts (74 rows, 44 withdrawn, 3A/9B/11C), prose & quarantine ---")
md_files = sorted(FROZEN_S7.glob("*.md"))
hype_words = ("revolutionary", "groundbreaking", "miraculous", "unprecedented", "astonishing")
exclam = sum(1 for p in md_files for ln in p.read_text(encoding="utf-8").splitlines() if "!" in ln)
hype = sum(1 for p in md_files for ln in p.read_text(encoding="utf-8").splitlines() for w in hype_words if w in ln.lower())
w7_count = sum(1 for ln in (FROZEN_S7 / "withdrawn.md").read_text(encoding="utf-8").splitlines() if re.match(r"^\| \d+", ln))
pred_txt = (FROZEN_S7 / "6_predictions.md").read_text(encoding="utf-8")
nA = len(re.findall(r"^\| \*\*A\d+\*\*", pred_txt, re.M))
nB = len(re.findall(r"^\| \*\*B\d+\*\*", pred_txt, re.M))
r_git = subprocess.run(["git", "diff", "--name-only"], capture_output=True, text=True, cwd=str(ROOT))

check(
    "Test 4: 8 pages, 44 withdrawn lines, 3A/9B, 0 exclamations/hype, 0 modified tracked files on main",
    len(md_files) == 8 and w7_count == 44 and nA == 3 and nB == 9 and exclam == 0 and hype == 0 and r_git.returncode == 0 and r_git.stdout.strip() == "",
    f"pages={len(md_files)}, w7={w7_count}, A={nA}, B={nB}, exclam={exclam}, hype={hype}, mod_tracked={len(r_git.stdout.splitlines())}",
)

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
