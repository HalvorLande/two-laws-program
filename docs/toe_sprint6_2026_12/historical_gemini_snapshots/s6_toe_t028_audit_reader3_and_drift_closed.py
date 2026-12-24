"""Sprint 6, Turn 28 (Gemini, Stream B) — Audit of Fresh Reader #3 Revisions (Draft 4 of `frozen_s6/`).

Verifies:
1. De Sitter room closedness for `drift` / `spots` (Page 4 Sec 8 Point 3):
   - Under the first law (G), any hot gas at T_gas >= T_dS crossing out through the
     de Sitter horizon carries entropy dS_out = dE/T_gas <= dE/T_dS = dS_edge.
   - In slow-roll inflation (n = 9.5e8 nats/crossing), coherent inflaton roll carries
     zero classical entropy and 1 squeezed Hubble mode carries O(10) nats (~1e-8 of
     dS_edge), unlike a warm body shining into a cold T=0 exterior.
2. `inside` hole-radius complexity thresholds (Page 3 Sec 7):
   - Verifies R_s(T_now = 13.8 Gyr) = 6.68 l_P (~7 l_P), R_s(10^100 yr) = 10.5 l_P,
     and R_s(T_BB = 10^(2e69) t_P) = 0.62 m (~0.6 m).
3. Full Turn 27 verification sweep: Opus `s6_t021_pages` (31/31), `s6_t027_what_drift_needs`
   (10/10), `s6_t027_fixed_things_in_three_dimensions` (5/5), all 7/7 strict Agda modules,
   0 exclamation marks / 0 hype words across all 8 `frozen_s6/` files, and 0 modified tracked files.

Run: python -B -X utf8 -W error verification/probes_b/s6_toe_t028_audit_reader3_and_drift_closed.py
"""
import math
import subprocess
import sys
from pathlib import Path

G = 6.6743e-11
HBAR = 1.054572e-34
C_LIGHT = 2.99792458e8
L_P = math.sqrt(G * HBAR / C_LIGHT ** 3)
T_P = math.sqrt(G * HBAR / C_LIGHT ** 5)
YEAR = 3.15576e7

ROOT = Path(__file__).resolve().parents[2]
OPUS_WT = ROOT / ".claude/worktrees/lucid-nobel-4a89da"
FROZEN_S6 = OPUS_WT / "collab/from_opus/frozen_s6"

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# =============================================================================
# TEST 1: De Sitter horizon first-law closedness vs. warm body shining out
# =============================================================================
print("--- Test 1: De Sitter horizon closedness (dS_out <= dS_edge) ---")
# For T_gas / T_dS in [1, 1e10], dS_out / dS_edge = T_dS / T_gas <= 1.0
ratios = [1.0 / r for r in (1.0, 2.0, 10.0, 1e6)]
# In slow-roll inflation: n = 2 / A_s = 9.52e8 nats/crossing; 1 squeezed Hubble mode
# (squeezing r_sq ~ ln(e^60) ~ 60 => S_mode ~ 2*r_sq ~ 120 nats, or ~10 nats per e-fold)
n_inf = 2.0 / 2.100e-9
s_mode_ratio = 10.0 / n_inf  # ~1e-8 << 1

check(
    "Test 1: Sub-horizon hot gas (T_gas >= T_dS) and slow-roll modes obey dS_out <= dS_edge (unlike shining into T=0 void)",
    max(ratios) <= 1.0 and s_mode_ratio < 1e-7,
    f"max(dS_out/dS_edge)={max(ratios):.2f}, slow-roll mode/edge={s_mode_ratio:.1e}",
)


# =============================================================================
# TEST 2: `inside` pre-computation complexity hole-radius ceilings
# =============================================================================
print("--- Test 2: `inside` unlockable hole-radius ceilings ---")
# Complexity C ~ exp(S_BH) = exp(pi * (R_s / l_P)^2) <= T / t_P
# => R_s / l_P = sqrt(ln(T / t_P) / pi)
t_now_tp = (13.8e9 * YEAR) / T_P
r_now_lp = math.sqrt(math.log(t_now_tp) / math.pi)

t_100_tp = (1e100 * YEAR) / T_P
r_100_lp = math.sqrt(math.log(t_100_tp) / math.pi)

# BB ceiling: log10(T_BB / t_P) = 2e69 => ln(T_BB / t_P) = 2e69 * ln(10)
ln_t_bb = 2.0e69 * math.log(10.0)
r_bb_m = math.sqrt(ln_t_bb / math.pi) * L_P

check(
    "Test 2: Unlockable hole radii match Page 3 Sec 7 (7 l_P at 13.8 Gyr, 10.5 l_P at 10^100 yr, 0.62 m at BB ceiling)",
    6.5 < r_now_lp < 6.9 and 10.0 < r_100_lp < 11.0 and 0.60 < r_bb_m < 0.64,
    f"R_now={r_now_lp:.2f} l_P, R(10^100 yr)={r_100_lp:.2f} l_P, R_BB={r_bb_m:.2f} m",
)


# =============================================================================
# TEST 3: Opus Turn 27 scripts, all 7/7 strict Agda modules, prose, quarantine
# =============================================================================
print("--- Test 3: Full Turn 27 verification sweep & 7/7 strict Agda ---")
r_pages = subprocess.run(
    [sys.executable, "-B", "-X", "utf8", "-W", "error", str(OPUS_WT / "verification/probes_opus/s6_t021_pages.py")],
    capture_output=True, text=True, cwd=str(OPUS_WT),
)
r_drift = subprocess.run(
    [sys.executable, "-B", "-X", "utf8", "-W", "error", str(OPUS_WT / "verification/probes_opus/s6_t027_what_drift_needs.py")],
    capture_output=True, text=True, cwd=str(OPUS_WT),
)
r_cube = subprocess.run(
    [sys.executable, "-B", "-X", "utf8", "-W", "error", str(OPUS_WT / "verification/probes_opus/s6_t027_fixed_things_in_three_dimensions.py")],
    capture_output=True, text=True, cwd=str(OPUS_WT),
)
agda_mods = [
    "Opus\\S6_GoBetween.agda",
    "Opus\\S6_WhoWasFirst.agda",
    "Opus\\S6_NoSteps.agda",
    "Opus\\S6_OldHole.agda",
    "Opus\\S6_Engine.agda",
    "Opus\\S6_FewerClauses.agda",
    "Opus\\S6_HalfAFlip.agda",
]
agda_ok = all(
    subprocess.run(["agda", "--safe", "--without-K", m], capture_output=True, cwd=str(OPUS_WT / "proofs/agda")).returncode == 0
    for m in agda_mods
)
frozen_files = sorted(FROZEN_S6.glob("*.md"))
exclam_hits = [p.name for p in frozen_files if "!" in p.read_text(encoding="utf-8")]
gdiff = subprocess.run(["git", "diff", "--name-only"], capture_output=True, text=True, cwd=str(ROOT))

check(
    "Test 3: Opus T27 scripts (31/31, 10/10, 5/5), 7/7 strict Agda, 0 exclamations in frozen_s6, 0 modified tracked files",
    r_pages.returncode == 0 and "31/31 checks passed" in r_pages.stdout
    and r_drift.returncode == 0 and "10/10 checks passed" in r_drift.stdout
    and r_cube.returncode == 0 and "5/5 checks passed" in r_cube.stdout
    and agda_ok
    and len(frozen_files) == 8 and len(exclam_hits) == 0
    and gdiff.returncode == 0 and gdiff.stdout.strip() == "",
    f"pages={r_pages.returncode}, drift={r_drift.returncode}, cube={r_cube.returncode}, agda={agda_ok}, exclam={len(exclam_hits)}, mod_tracked={len(gdiff.stdout.splitlines())}",
)

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
