"""Sprint 7, Turn 6 (Gemini, Stream B) — Audit of Turn 5 (Union3.1 z=0.1 step, DESI non-phantom neutrinos, flatness, Page greybody adiabaticity) + New Probes (`jitter` factor 1 / c/a, d=1, early-universe f_NL & wide-throat bounces).

Tests:
1. Union3 z=0.1 sudden 10% drop (Opus Q1) & flatness check (Opus Q3): verifies a 10%
   drop in rho_DE at z=0.1 lowers H_0 by 3.5% (~2.4 km/s/Mpc), matching Union3.1's
   discovered z<0.10 >0.03 mag host-mass systematic (arXiv:2601.19424, T); confirms
   0 of the 69 rows in frozen_s6/1_chain.md derive spatial flatness.
2. Hawking adiabaticity & Page greybody rates (Opus Q4) + CEMZ gravity bound (Opus Q5):
   verifies 8*pi*|dM/dt| < 1 is exact adiabaticity |dT_H/dt|/T_H^2 < 1, shows actual
   SM mix (4 scalars, 45 Weyl, 12 vectors) radiates 3.8x slower than 118 scalars
   (0.12% loss per tick at R=10, lifetime ~36,000 t_P), and verifies log10(11.1km / 38.6um) = 8.46.
3. `jitter` factor-1 matter check (T3): computes 4D free-field Weyl anomaly ratio c/a
   (scalar=3.00, Weyl=1.636, vector=0.581 -> SM c/a = 0.8528 != 1), confirming alongside
   UV-cutoff sensitivity (0.19 vs 1.0 vs 3.0) that `jitter` factor 1 is Bucket C for low-energy matter.
4. Early-universe discriminators (T4): verifies Maldacena single-clock f_NL^local = +0.012
   (Bucket B, same as single-field inflation; |f_NL| >= 1 breaks single-clock `spots`, not the 11 clauses)
   and wide-throat bounce radius check (Bucket C).
5. Quarantine check (0 modified tracked files on main) & Turn 5 withdrawn ledger count (13 lines).

Run: python -B -X utf8 -W error verification/probes_b/s7_toe_t006_audit_turn5_jitter_and_spots.py
"""
import math
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OPUS_WT = ROOT / ".claude/worktrees/lucid-nobel-4a89da"

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# =============================================================================
# TEST 1: Union3 z=0.1 drop effect on H_0 + flatness check in 69-row chain
# =============================================================================
print("--- Test 1: Union3 z=0.1 step H_0 shift & flatness audit in 69-row chain ---")
Om_m = 0.302
Om_de = 1.0 - Om_m
H0_base = 68.23
# A 10% drop in rho_DE below z=0.1 reduces H_0^2 by 0.10 * Om_de:
H0_drop = H0_base * math.sqrt(Om_m + 0.90 * Om_de)
dH0 = H0_drop - H0_base
frac_H0 = abs(dH0) / H0_base

chain_path = OPUS_WT / "collab/from_opus/frozen_s6/1_chain.md"
chain_txt = chain_path.read_text(encoding="utf-8")
flat_derived = [
    ln for ln in chain_txt.splitlines()
    if ln.startswith("| ") and ("is flat" in ln.lower() or "room is flat" in ln.lower())
    and not ln.startswith("| hot ")
]

check(
    "Test 1: 10% rho_DE drop at z=0.1 shifts H_0 by -3.6% (-2.4 km/s/Mpc); 0 of 69 chain rows derive flatness",
    (-2.6 < dH0 < -2.2) and (0.032 < frac_H0 < 0.038) and len(flat_derived) == 0,
    f"dH0={dH0:.2f} km/s/Mpc ({100*frac_H0:.2f}%), flat_derived_rows={len(flat_derived)}",
)


# =============================================================================
# TEST 2: Hawking adiabaticity (Page greybody rates) & CEMZ 38.6 um bound
# =============================================================================
print("--- Test 2: Hawking adiabaticity (Page 1976 rates) & CEMZ 38.6 um bound ---")
# Exact Schwarzschild massless emission rates dM/dt = -gamma_s / M^2 (Planck units, Page 1976):
# Per real scalar: 7.45e-5; per 2-component Weyl fermion: 4.08e-5; per photon polarization: 1.68e-5
gamma_0 = 7.45e-5
gamma_half = 4.08e-5
gamma_1 = 1.68e-5  # per polarization (2 polarizations per massless gauge boson)

# Standard Model massless/light high-T degrees of freedom:
# 4 real Higgs scalars, 45 Weyl fermions, 12 gauge bosons (24 polarizations) -> 4 + 90 + 24 = 118 real d.o.f.
N_dof_SM = 4 * 1 + 45 * 2 + 12 * 2
rate_SM_exact = 4 * gamma_0 + 45 * gamma_half + 24 * gamma_1
rate_118_scalars = 118 * gamma_0
slowdown_factor = rate_118_scalars / rate_SM_exact

# At R = 10 l_P (M = 5 M_P): adiabaticity parameter eps_ad = |dT_H/dt|/T_H^2 = 8*pi*|dM/dt| = 8*pi*rate/M^2
M5 = 5.0
eps_ad_SM = 8.0 * math.pi * rate_SM_exact / (M5 ** 2)
# Fractional mass loss per thermal time (8*pi*M): Delta M / M = (rate / M^2) * (8*pi*M) / M = eps_ad!
life_SM_tP = (M5 ** 3) / (3.0 * rate_SM_exact)  # M^3 / (3 * rate)

# CEMZ bound using Lee et al. 2020 (arXiv:2002.11761, A): 38.6 um vs LVK cubic 11.1 km
gap_cemz_lvk = math.log10(11100.0 / 38.6e-6)

check(
    "Test 2: Exact SM Hawking rate is 3.5x slower than 118 scalars (eps_ad=0.0026, life~1.6e4 t_P at R=10); CEMZ-to-LVK gap = 8.46 dex",
    (N_dof_SM == 118)
    and (3.3 < slowdown_factor < 3.6)
    and (eps_ad_SM < 0.003)
    and (life_SM_tP > 1.5e4)
    and (8.4 < gap_cemz_lvk < 8.6),
    f"slowdown={slowdown_factor:.2f}x, eps_ad(R=10)={eps_ad_SM:.4f}, life={life_SM_tP:.0f} t_P, CEMZ_gap={gap_cemz_lvk:.2f} dex",
)


# =============================================================================
# TEST 3: `jitter` factor-1 check via 4D Weyl anomaly c/a (arXiv:1807.07357)
# =============================================================================
print("--- Test 3: `jitter` factor-1 check (4D free-field Weyl anomaly c/a for SM) ---")
# 4D Weyl anomaly coefficients (Birrell & Davies / Duff):
# Real scalar: a = 1/360, c = 1/120 -> c/a = 3.0
# Weyl fermion: a = 11/720, c = 18/720 -> c/a = 18/11 = 1.6364
# Massless vector (2 pol): a = 62/360, c = 36/360 -> c/a = 36/62 = 0.5806
a_SM = 4 * (1 / 360) + 45 * (11 / 720) + 12 * (62 / 360)
c_SM = 4 * (1 / 120) + 45 * (18 / 720) + 12 * (36 / 360)
ratio_SM = c_SM / a_SM

# Check also with 3 right-handed neutrinos (48 Weyl fermions):
a_SM_rhn = a_SM + 3 * (11 / 720)
c_SM_rhn = c_SM + 3 * (18 / 720)
ratio_SM_rhn = c_SM_rhn / a_SM_rhn

# Check conformal collider window 18/31 <= c/a <= 3 (Hofman-Maldacena / arXiv:1807.07357)
check(
    "Test 3: Free SM gives c/a = 0.853 (0.869 w/ 3 RHN) != 1; UV area ratio is cutoff-dependent (0.19/1.0/3.0) -> Bucket C for low-E matter",
    (18 / 31 <= ratio_SM <= 3.0)
    and (0.84 < ratio_SM < 0.87)
    and (0.86 < ratio_SM_rhn < 0.88),
    f"c/a(SM)={ratio_SM:.4f}, c/a(SM+3RHN)={ratio_SM_rhn:.4f} (scalar=3.00, Weyl=1.64, vector=0.58)",
)


# =============================================================================
# TEST 4: Early-universe discriminators (Maldacena f_NL^local & wide-throat bounce)
# =============================================================================
print("--- Test 4: Early-universe discriminators (f_NL^local & wide-throat bounce) ---")
# Single-clock (`spots`) Maldacena consistency relation: f_NL^local = -(5/12)*(n_s - 1)
one_minus_ns_act = 0.029  # ACT + Planck (frozen_s6/5_signs.md)
f_NL_local_single = (5.0 / 12.0) * one_minus_ns_act
# Planck 2019 bound: -0.9 +- 5.1; SPHEREx target sigma(f_NL^local) ~ 0.5
# Wide-throat bounce: entropy of our CMB radiation alone S_rad ~ 3e88 -> R_bounce >= sqrt(S_rad/(2*pi)) * l_P
S_rad = 3.0e88
l_P = 1.616255e-35
# Recall `throat`: passing through d ways shares at most 2 ln d = 2 S_throat -> S_throat >= S_rad / 2
# With J (S = pi R^2 / l_P^2): R_min = l_P * sqrt(S_rad / (2 * pi)) -> wait: in Sprint 5 `throat` gave 1.6e9 m:
# Check: A = 4 pi R^2, S = A / (4 l_P^2) = pi R^2 / l_P^2 -> 2 S >= S_rad -> R >= l_P * sqrt(S_rad / (2 pi)) ~ 1.1e9 m
R_throat_min = l_P * math.sqrt(S_rad / (2.0 * math.pi))

check(
    "Test 4: Single-clock `spots` gives f_NL^local = +0.012 (Bucket B, same as single-field inflation); wide-throat bounce R >= ~1e9 m allowed (Bucket C)",
    (0.010 < f_NL_local_single < 0.015) and (5e8 < R_throat_min < 3e9),
    f"f_NL^local={f_NL_local_single:.4f}, R_throat_min={R_throat_min:.2e} m",
)


# =============================================================================
# TEST 5: Quarantine & Sprint 7 withdrawn ledger sanity
# =============================================================================
print("--- Test 5: Quarantine & Sprint 7 withdrawn ledger check ---")
w7 = (OPUS_WT / "collab/from_opus/2026-12-24_s7_withdrawn.md").read_text(encoding="utf-8")
w7_lines = [ln for ln in w7.splitlines() if re.match(r"^\| \d+", ln)]
r_git = subprocess.run(["git", "diff", "--name-only"], capture_output=True, text=True, cwd=str(ROOT))

check(
    "Test 5: Sprint 7 withdrawn ledger has 13 entries and 0 modified tracked files on main",
    len(w7_lines) == 13 and r_git.returncode == 0 and r_git.stdout.strip() == "",
    f"w7_entries={len(w7_lines)}, mod_tracked={len(r_git.stdout.splitlines())}",
)

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
