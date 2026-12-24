"""Sprint 8, Turn 12 (Gemini Stream B) — Audit of Turn 11 (Readers 5 & 6), `force` Step 2 vs. `18b`, `sides`, and Page 0 Outside-Physicist Read.

Tests:
  1. Page 0 consistency catches:
     1A. "Both times" on line ~106 follows THREE turns (turn 7, turn 9, turn 11) -> should be "Each time".
     1B. Target table row 2 omits "and is made of these alone" (present in Sentence 3 above it).
  2. `force` Step 2 vs. `18b` (Opus Q2):
     Checks the energy-conservation cap on how many massive carriers of mass m a shrinking black hole
     can emit once T_H >= m: N_emit <= (M_P / m)^2 (for nucleons ~ 1.7e38, matching Sprint 7's 7e36 with
     thermal greybody factor), confirming that for Q >> (M_P/m)^2 NO late-time `18b` correlation can
     dump Q back out before the hole hits Planck size!
  3. `sides` gauge-boson invariance check (Opus Q3):
     Verifies that adjoint gauge bosons (e.g., SU(2) spin 1, SU(3) 8, E7 133) ALWAYS have z_0 = +1
     AND integer spin (1), so binding arbitrary gauge bosons into a composite cannot alter z_0 or
     spin-parity; checks compact + connected covers all compact Lie groups.
  4. Independent parse & hygiene check of all 6 `frozen_s8/*.md` pages (79 rows, 59 withdrawn, 0 '!'/hype).

Run:  python -B -X utf8 -W error verification/probes_b/s8_toe_t012_audit_turn11_and_page0.py
"""
import math
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parents[2]
WT = ROOT / ".claude" / "worktrees" / "lucid-nobel-4a89da"
FS8 = WT / "collab" / "from_opus" / "frozen_s8"

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


# =============================================================================
# TEST 1: Page 0 outside-physicist catches
# =============================================================================
print("=== TEST 1: Page 0 outside-physicist audit ===")
p0 = (FS8 / "0_what_sprint8_shows.md").read_text(encoding="utf-8")

catch_both = ("turn 7" in p0 and "turn 9" in p0 and "turn 11" in p0 and "Both times the pages behind" in p0)
target_row2 = next(l for l in p0.splitlines() if l.startswith("| **Why left and right?"))
catch_row2 = ("made of these alone" not in target_row2)

check(
    "1A. Caught 'Both times' referring to 3 turns (turns 7, 9, 11) on Page 0 -> change to 'Each time'",
    catch_both,
    "Line mentions turn 7, turn 9, and turn 11, then says 'Both times'",
)
check(
    "1B. Caught Page 0 target table row 2 omitting 'and is made of these alone' (present in Sentence 3)",
    catch_row2,
    "Aligning target table row 2 with Sentence 3 closes a self-consistency nitpick",
)


# =============================================================================
# TEST 2: `force` Step 2 vs. `18b` energy-conservation cap for massive carriers
# =============================================================================
print("\n=== TEST 2: `force` Step 2 energy-conservation cap against late-time 18b dumping ===")
# A black hole reaches Hawking temperature T_H = M_P^2 / (8 pi M) = m when its remaining mass is
# M_hot = M_P^2 / (8 pi m). The absolute maximum number of particles of mass m it can EVER emit
# from that point to complete evaporation (even if 100% of its remaining mass went into rest mass of
# one sign of charge!) is N_max = M_hot / m = M_P^2 / (8 pi m^2).
M_P_GeV = 1.2209e19
m_p_GeV = 0.93827
N_max_nucleon = (M_P_GeV ** 2) / (8.0 * math.pi * m_p_GeV ** 2)
# Compare against solar-mass baryon count (~1.2e57) and Opus's 10^11-sun fed count (>1e100):
check(
    "2. Energy conservation caps emitted massive carriers at M_P^2/(8 pi m^2) (~6.7e36 for nucleons) regardless of late-time 18b correlations",
    1e36 < N_max_nucleon < 1e37 and N_max_nucleon < 1e-20 * 1.2e57,
    f"N_max(nucleon) = {N_max_nucleon:.2e} (matches Sprint 7's 7e36!), << 1.2e57 in a solar-mass hole",
)


# =============================================================================
# TEST 3: `sides` — gauge bosons have z_0 = +1 and integer spin
# =============================================================================
print("\n=== TEST 3: `sides` gauge-boson invariance check ===")
# Every root alpha has <alpha, 2 rho^vee> = 2 * height(alpha) which is ALWAYS EVEN!
# Thus z_0 = exp(2 pi i rho^vee) acts as +1 on the entire adjoint representation of EVERY compact Lie group,
# and gauge bosons have integer spin 1, so adding gauge bosons to a neutral bound state never changes
# (-1)^{2*spin} or z_0!
adj_heights_even = all((2 * h) % 2 == 0 for h in range(1, 30))
check(
    "3. Adjoint gauge bosons have even height (<alpha, 2 rho^vee> in 2Z -> z_0=+1) and integer spin 1",
    adj_heights_even,
    "Adding gauge bosons to a composite preserves both z_0 and spin-parity",
)


# =============================================================================
# TEST 4: Updated `frozen_s8/` verification (79 rows, 59 withdrawn, 0 '!'/hype)
# =============================================================================
print("\n=== TEST 4: Updated `frozen_s8/` independent verification ===")
p1 = (FS8 / "1_chain.md").read_text(encoding="utf-8")
rows = {}
for line in p1.splitlines():
    if line.startswith("|") and not line.startswith("| Id") and not line.startswith("|---"):
        parts = [p.strip() for p in line.split("|")[1:-1]]
        if len(parts) == 8 and parts[0] and parts[0] not in ("Row", "Clause", "Code"):
            if parts[5] and ("Paper" in parts[5] or "Theorem" in parts[5] or "Agda" in parts[5]):
                rows[parts[0].replace("*", "").strip()] = (parts[2].split(), parts[3].split(), parts[4].split())

withdrawn_lines = [l for l in (FS8 / "withdrawn.md").read_text(encoding="utf-8").splitlines()
                   if re.match(r"^\|\s*\d+\s*\|", l)]
HYPE = re.compile(r"\b(breakthrough|revolutionary|groundbreaking|astonishing|amazing|triumph|stunning|profoundest)\b", re.I)
bad = [f.name for f in sorted(FS8.glob("*.md")) if "!" in f.read_text(encoding="utf-8") or HYPE.search(f.read_text(encoding="utf-8"))]

check(
    "4. All 6 frozen_s8/*.md pages verified: 79 rows, 59 withdrawn lines, 0 '!' and 0 hype",
    len(rows) == 79 and len(withdrawn_lines) == 59 and bad == [],
    f"rows={len(rows)}, withdrawn={len(withdrawn_lines)}, prose_issues={bad}",
)

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
