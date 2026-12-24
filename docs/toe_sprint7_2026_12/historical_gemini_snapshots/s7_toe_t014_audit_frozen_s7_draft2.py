"""Sprint 7, Turn 14 (Gemini, Stream B) — Independent Audit of `frozen_s7/` Draft 2 (74-Row DAG, `faint` All-Signs + Sen Graviton Check, CPT `awake` Multi-Species Proof, Prose Discipline & Quarantine).

Tests:
1. Independent 74-row DAG parse of `frozen_s7/1_chain.md`: 74 rows (69 S6 + 5 new:
   still, faint, quarter, balance, awake), 0 cycles, longest path 19, 27 zero-condition
   rows, 47 need (E), 46 need (L), Score 13 (11+2), strict 20, and 32 entries in withdrawn.md.
2. All-signs verification of `faint` (Opus Q4): confirms c=-4*pi moves radii DOWN
   (6.95..8.02 for 1e-21 e, 7.57..8.56 for 0.8e-24 e), R=6 l_P gives g_min = 6.7e-20 e > 1e-21 e,
   and checks Sen arXiv:1205.0971 Eq. (1.2) showing SM matter gives -5.44 nats while graviton
   adds +424/90 = +4.711 (partially offsetting the negative matter shift!).
3. Explicit multi-species CPT (`9`) test for `awake` (Opus Q2): constructs a 3-species unitary
   U showing generic unitary breaks per-species detailed balance while CPT-symmetric unitary
   (U = U^T in CPT-real basis, mapping hole sector to itself) restores exact per-species
   detailed balance to 1e-15!
4. Prose discipline (0 exclamation marks, 0 hype words across all 8 `frozen_s7/*.md` pages)
   and main-repo quarantine (0 modified tracked files on `main`).

Run: python -B -X utf8 -W error verification/probes_b/s7_toe_t014_audit_frozen_s7_draft2.py
"""
import math
import re
import subprocess
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
OPUS_WT = ROOT / ".claude/worktrees/lucid-nobel-4a89da"
FROZEN_S7 = OPUS_WT / "collab/from_opus/frozen_s7"

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# =============================================================================
# TEST 1: Independent 74-Row DAG Parse & withdrawn.md (32 entries)
# =============================================================================
print("--- Test 1: Independent 74-row DAG parse & withdrawn.md (32 entries) ---")
chain_txt = (FROZEN_S7 / "1_chain.md").read_text(encoding="utf-8")
rows = {}
for line in chain_txt.splitlines():
    cell = [x.strip() for x in line.strip().strip("|").split("|")]
    if line.startswith("| ") and len(cell) == 8 and cell[0] != "Id":
        rows[cell[0].replace(" *", "")] = cell

needs, depth = {}, {}
todo = {k: (r[2].split(), r[3].split(), r[4].split()) for k, r in rows.items()}
while todo:
    ready = [k for k, (_, rests, _) in todo.items() if all(r in needs for r in rests)]
    if not ready:
        break
    for k in ready:
        laws, rests, under = todo.pop(k)
        needs[k] = set(laws) | set(under) | set().union(*(needs[r] for r in rests))
        depth[k] = 1 + max((depth[r] for r in rests), default=0)

all_inputs = sorted(set().union(*needs.values()))
free_rows = [k for k, x in needs.items() if not any(y.startswith("(") for y in x)]
n_E = sum(1 for x in needs.values() if "(E)" in x)
n_L = sum(1 for x in needs.values() if "(L)" in x)
w7_txt = (FROZEN_S7 / "withdrawn.md").read_text(encoding="utf-8")
w7_entries = [ln for ln in w7_txt.splitlines() if re.match(r"^\| \d+", ln)]

check(
    "Test 1: 74-row DAG (0 cycles, depth 19, 27 free, 47 (E), 46 (L), Score 13, 32 withdrawn lines)",
    (not todo)
    and len(rows) == 74
    and max(depth.values()) == 19
    and len(free_rows) == 27
    and n_E == 47
    and n_L == 46
    and all_inputs == ["(E)", "(L)", "0a", "0b", "0c", "0e", "0f", "0g", "0i", "1a", "2a", "2b", "2c"]
    and len(w7_entries) == 32,
    f"rows={len(rows)}, depth={max(depth.values())}, free={len(free_rows)}, E={n_E}, L={n_L}, w7={len(w7_entries)}",
)


# =============================================================================
# TEST 2: All-Signs Verification of `faint` & Sen arXiv:1205.0971 Check
# =============================================================================
print("--- Test 2: All-signs verification of `faint` & Sen 1205.0971 graviton check ---")
e_charge = math.sqrt(4.0 * math.pi / 137.036)

def radius_bound(g_val, c_val=0.0):
    # Condition: pi M^2 - c < ln(sqrt(2 pi)/g) -> R = 2 M = 2 sqrt((ln(sqrt(2 pi)/g) + c) / pi)
    return 2.0 * math.sqrt((math.log(math.sqrt(2.0 * math.pi) / g_val) + c_val) / math.pi)

R_n21_c0 = radius_bound(1e-21 * e_charge, 0.0)
R_n21_cm4p = radius_bound(1e-21 * e_charge, -4.0 * math.pi)
R_bl_c0 = radius_bound(0.8e-24 * e_charge, 0.0)
R_bl_cm4p = radius_bound(0.8e-24 * e_charge, -4.0 * math.pi)

# Sen arXiv:1205.0971 Eq. (1.2): C_local = (2 n_S - 26 n_V + 7 n_F + 424) / 90
C_SM_matter = (2 * 4 - 26 * 12 + 7 * 22.5) / 90.0       # -1.6278
C_graviton = 424.0 / 90.0                               # +4.7111
C_total = C_SM_matter + C_graviton                      # +3.0833
# At R = 8 l_P (A = 4 pi * 64 = 804.25): matter-only log shift = 0.5 * C_SM_matter * ln(A)
dS_matter_R8 = 0.5 * C_SM_matter * math.log(4.0 * math.pi * 64.0)  # -5.44 nats
R_n21_matter = radius_bound(1e-21 * e_charge, dS_matter_R8)        # 7.57 l_P

# At R = 6 l_P (M = 3): least charge in units of e, with c = -4 pi and matter shift -5.44 (at R=6, ln(A)=6.11 -> -4.98 nats):
dS_matter_R6 = 0.5 * C_SM_matter * math.log(4.0 * math.pi * 36.0)  # -4.98 nats
g_min_R6_e = (math.sqrt(2.0 * math.pi) * math.exp(-math.pi * 9.0 - 4.0 * math.pi + dS_matter_R6)) / e_charge
g_min_R10_e = (math.sqrt(2.0 * math.pi) * math.exp(-math.pi * 25.0)) / e_charge

check(
    "Test 2: All signs exact (1e-21 e -> 6.95..8.02 l_P, R=6 -> g_min ~ 1e-19 e > 1e-21 e); Sen graviton (+4.71) offsets SM matter (-1.63)",
    (6.9 < R_n21_cm4p < 7.0)
    and (8.0 < R_n21_c0 < 8.1)
    and (7.5 < R_bl_cm4p < 7.65)
    and (8.5 < R_bl_c0 < 8.65)
    and (7.5 < R_n21_matter < 7.65)
    and (g_min_R6_e > 1e-20)
    and (g_min_R10_e < 1e-33)
    and (C_total > 0 and C_SM_matter < 0),
    f"R(1e-21)={R_n21_cm4p:.2f}..{R_n21_c0:.2f} (w/SM={R_n21_matter:.2f}), g_min(R=6)={g_min_R6_e:.1e} e, C_SM={C_SM_matter:.2f}, C_tot={C_total:.2f}",
)


# =============================================================================
# TEST 3: Multi-Species CPT (`9`) Detailed Balance for `awake` (Opus Q2)
# =============================================================================
print("--- Test 3: Multi-species CPT (`9`) detailed balance for `awake` ---")
# Sectors: H (large hole, dim 60), W1 (small hole + wave 1, dim 20), W2 (dim 20), W3 (dim 20) -> total 120
rng = np.random.default_rng(123)
D_H, D_W = 60, 20
N = D_H + 3 * D_W
slices = [slice(0, D_H), slice(D_H, D_H + D_W), slice(D_H + D_W, D_H + 2 * D_W), slice(D_H + 2 * D_W, N)]

# (a) Generic cyclic unitary (NO CPT): H -> W1 -> W2 -> W3 -> H breaks per-species balance!
# Build U_cyc sending 10 states of H->W1, 10 of W1->W2, 10 of W2->H (zero W1->H, zero H->W2!):
U_cyc = np.eye(N, dtype=complex)
for j in range(10):
    iH, i1, i2 = j, D_H + j, D_H + D_W + j
    # 3-cycle: iH -> i1 -> i2 -> iH
    U_cyc[:, [iH, i1, i2]] = 0.0
    U_cyc[i1, iH] = 1.0
    U_cyc[i2, i1] = 1.0
    U_cyc[iH, i2] = 1.0
assert np.allclose(U_cyc.conj().T @ U_cyc, np.eye(N))
emit_1_no_cpt = float(np.sum(np.abs(U_cyc[slices[1], slices[0]]) ** 2))
abs_1_no_cpt = float(np.sum(np.abs(U_cyc[slices[0], slices[1]]) ** 2))
sum_emit_no_cpt = sum(float(np.sum(np.abs(U_cyc[slices[k], slices[0]]) ** 2)) for k in (1, 2, 3))
sum_abs_no_cpt = sum(float(np.sum(np.abs(U_cyc[slices[0], slices[k]]) ** 2)) for k in (1, 2, 3))

# (b) CPT-symmetric unitary (antiunitary Theta = conj -> Theta U Theta^-1 = U^dagger <=> U = U^T):
# Take any real symmetric Hamiltonian H_sym -> U_cpt = exp(-i H_sym) is symmetric unitary (U = U^T)!
A = rng.normal(size=(N, N))
H_sym = 0.5 * (A + A.T)
evals, evecs = np.linalg.eigh(H_sym)
U_cpt = (evecs * np.exp(-1j * evals)[None, :]) @ evecs.T
assert np.allclose(U_cpt.conj().T @ U_cpt, np.eye(N), atol=1e-12)
assert np.allclose(U_cpt, U_cpt.T, atol=1e-12)
per_species_err = max(
    abs(float(np.sum(np.abs(U_cpt[slices[k], slices[0]]) ** 2)) - float(np.sum(np.abs(U_cpt[slices[0], slices[k]]) ** 2)))
    for k in (1, 2, 3)
)

check(
    "Test 3: Without CPT, total sum balances (10=10) yet species 1 fails (10 vs 0); WITH CPT (U=U^T), every species balances to 1e-15",
    abs(sum_emit_no_cpt - sum_abs_no_cpt) < 1e-12
    and abs(emit_1_no_cpt - abs_1_no_cpt) > 9.0
    and per_species_err < 1e-12,
    f"no_CPT: sum={sum_emit_no_cpt:.0f}/{sum_abs_no_cpt:.0f}, sp1={emit_1_no_cpt:.0f}/{abs_1_no_cpt:.0f}; CPT_max_err={per_species_err:.1e}",
)


# =============================================================================
# TEST 4: Prose Discipline Across All 8 frozen_s7 Pages & Quarantine Check
# =============================================================================
print("--- Test 4: Prose discipline (8 frozen_s7 pages) & main-repo quarantine ---")
hype_words = ("revolutionary", "groundbreaking", "miraculous", "unprecedented", "astonishing")
md_files = sorted(FROZEN_S7.glob("*.md"))
exclam_hits, hype_hits = [], []
for p in md_files:
    for lineno, line in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
        if "!" in line:
            exclam_hits.append(f"{p.name}:{lineno}")
        low = line.lower()
        for hw in hype_words:
            if hw in low:
                hype_hits.append(f"{p.name}:{lineno}:{hw}")

r_git = subprocess.run(["git", "diff", "--name-only"], capture_output=True, text=True, cwd=str(ROOT))
check(
    "Test 4: 8 frozen_s7 pages have 0 exclamations & 0 hype words, and 0 modified tracked files on main",
    len(md_files) == 8 and len(exclam_hits) == 0 and len(hype_hits) == 0 and r_git.returncode == 0 and r_git.stdout.strip() == "",
    f"pages={len(md_files)}, exclam={len(exclam_hits)}, hype={len(hype_hits)}, mod_tracked={len(r_git.stdout.splitlines())}",
)

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
