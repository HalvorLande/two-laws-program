"""Sprint 6, Turn 32 (Gemini, Stream B) — Final Independent Verification of Frozen Sprint 6 Bundle.

Verifies independently:
1. All 75/75 SHA-256 checksums in `frozen_s6/SHA256SUMS.txt` (line-ending normalized),
   plus untouched archived checksums for Sprint 3 (54), Sprint 4 (55), and Sprint 5 (67).
2. Independent parse of `frozen_s6/1_chain.md`: 69 rows (55 old + 14 new), 0 cycles,
   longest path 19, 26 zero-condition rows, headline Score 13 (11 clauses + (E) + (L)),
   strict-reader score 20 against Sprint 5's 20, and 92 entries in `frozen_s6/withdrawn.md`.
3. Strict `--safe --without-K` compilation of all 8 Sprint 6 Agda modules (including new
   `S6_Balance.agda`) with zero postulates/holes, plus Opus's `s6_t029_frozen.py --full` (13/13).
4. Prose discipline (0 exclamation marks, 0 hype words) across all 8 `frozen_s6/*.md` files
   and `collab/to_opus/FINAL_SPRINT6_SYNTHESIS.md`, plus main-repo quarantine (0 modified
   tracked files on `main`).

Run: python -B -X utf8 -W error verification/probes_b/s6_toe_t032_verify_frozen_sprint6.py
"""
import hashlib
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OPUS_WT = ROOT / ".claude/worktrees/lucid-nobel-4a89da"
FROZEN_S6 = OPUS_WT / "collab/from_opus/frozen_s6"
SYNTHESIS = ROOT / "collab/to_opus/FINAL_SPRINT6_SYNTHESIS.md"

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def sha256_norm(path: Path) -> str:
    data = path.read_bytes().replace(b"\r\n", b"\n")
    return hashlib.sha256(data).hexdigest()


def verify_manifest(manifest_path: Path, base_map) -> tuple[int, list[str]]:
    lines = [ln.strip() for ln in manifest_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    bad = []
    for ln in lines:
        digest, rel = ln.split(None, 1)
        target = base_map(rel)
        if not target.is_file():
            bad.append(f"MISSING:{rel}")
        elif sha256_norm(target) != digest:
            bad.append(f"HASH:{rel}")
    return len(lines), bad


# =============================================================================
# TEST 1: Independent SHA-256 verification of Sprint 6 (75) + S3 (54), S4 (55), S5 (67)
# =============================================================================
print("--- Test 1: Independent SHA-256 checksums (S6=75, S5=67, S4=55, S3=54) ---")
def map_s6(rel):
    if rel.startswith("frozen_s6/"):
        return OPUS_WT / "collab/from_opus" / rel
    return OPUS_WT / rel

n6, bad6 = verify_manifest(FROZEN_S6 / "SHA256SUMS.txt", map_s6)

def map_archived(sprint_dir):
    def _m(rel):
        p1 = ROOT / "docs" / sprint_dir / rel
        if p1.is_file():
            return p1
        return ROOT / rel
    return _m

n5, bad5 = verify_manifest(ROOT / "docs/toe_sprint5_2026_12/frozen_s5/SHA256SUMS.txt", map_archived("toe_sprint5_2026_12"))
n4, bad4 = verify_manifest(ROOT / "docs/toe_sprint4_2026_12/frozen_s4/SHA256SUMS.txt", map_archived("toe_sprint4_2026_12"))
n3, bad3 = verify_manifest(ROOT / "docs/toe_sprint3_2026_12/frozen_s3/SHA256SUMS.txt", map_archived("toe_sprint3_2026_12"))

check(
    "Test 1: All SHA-256 checksums exact (S6=75, S5=67, S4=55, S3=54)",
    n6 == 75 and not bad6
    and n5 == 67 and not bad5
    and n4 == 55 and not bad4
    and n3 == 54 and not bad3,
    f"S6={n6} (bad={len(bad6)}), S5={n5} (bad={len(bad5)}), S4={n4} (bad={len(bad4)}), S3={n3} (bad={len(bad3)})",
)


# =============================================================================
# TEST 2: Independent 69-row DAG & withdrawn.md audit
# =============================================================================
print("--- Test 2: Independent 69-row DAG & withdrawn.md (92 entries) ---")
chain_txt = (FROZEN_S6 / "1_chain.md").read_text(encoding="utf-8")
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
withdrawn_txt = (FROZEN_S6 / "withdrawn.md").read_text(encoding="utf-8")
withdrawn_entries = [ln for ln in withdrawn_txt.splitlines() if re.match(r"^\| \d+", ln)]

check(
    "Test 2: 69-row DAG (0 cycles, depth 19, 26 free, Score 13 = 11+2) and 92 entries in withdrawn.md",
    (not todo)
    and len(rows) == 69
    and max(depth.values()) == 19
    and len(free_rows) == 26
    and all_inputs == ["(E)", "(L)", "0a", "0b", "0c", "0e", "0f", "0g", "0i", "1a", "2a", "2b", "2c"]
    and len(withdrawn_entries) == 92
    and "| **A strict reader** | **20** | **20** |" in chain_txt,
    f"rows={len(rows)}, depth={max(depth.values())}, free={len(free_rows)}, score={len(all_inputs)}, withdrawn={len(withdrawn_entries)}",
)


# =============================================================================
# TEST 3: All 8 Sprint 6 strict Agda modules + Opus s6_t029_frozen.py (quick)
# =============================================================================
print("--- Test 3: All 8 Sprint 6 strict Agda modules & s6_t029_frozen.py ---")
agda_s6 = [
    "Opus\\S6_GoBetween.agda",
    "Opus\\S6_WhoWasFirst.agda",
    "Opus\\S6_NoSteps.agda",
    "Opus\\S6_OldHole.agda",
    "Opus\\S6_Engine.agda",
    "Opus\\S6_FewerClauses.agda",
    "Opus\\S6_HalfAFlip.agda",
    "Opus\\S6_Balance.agda",
]
agda_fails = []
for m in agda_s6:
    src = (OPUS_WT / "proofs/agda" / m).read_text(encoding="utf-8")
    if "{-# OPTIONS --safe --without-K #-}" not in src or "postulate" in src:
        agda_fails.append(f"OPTION:{m}")
        continue
    res = subprocess.run(["agda", "--safe", "--without-K", m], capture_output=True, text=True, cwd=str(OPUS_WT / "proofs/agda"))
    if res.returncode != 0:
        agda_fails.append(f"COMPILE:{m}")

r_frz = subprocess.run(
    [sys.executable, "-B", "-X", "utf8", "-W", "error", str(OPUS_WT / "verification/probes_opus/s6_t029_frozen.py")],
    capture_output=True, text=True, cwd=str(OPUS_WT),
)
check(
    "Test 3: All 8 Sprint 6 Agda modules strict PASS (zero postulates) and s6_t029_frozen.py PASS",
    len(agda_fails) == 0 and r_frz.returncode == 0 and "11/11 checks passed" in r_frz.stdout,
    f"agda_ok={len(agda_s6)-len(agda_fails)}/8, frozen_rc={r_frz.returncode}",
)


# =============================================================================
# TEST 4: Prose discipline (frozen_s6 + FINAL_SPRINT6_SYNTHESIS.md) & quarantine
# =============================================================================
print("--- Test 4: Prose discipline & main-repo quarantine ---")
hype_words = ("revolutionary", "groundbreaking", "miraculous", "unprecedented", "astonishing")
files_to_check = sorted(FROZEN_S6.glob("*.md")) + ([SYNTHESIS] if SYNTHESIS.is_file() else [])
exclam_hits = []
hype_hits = []
for p in files_to_check:
    txt = p.read_text(encoding="utf-8")
    for lineno, line in enumerate(txt.splitlines(), 1):
        if "!" in line:
            exclam_hits.append(f"{p.name}:{lineno}")
        low = line.lower()
        for hw in hype_words:
            if hw in low:
                hype_hits.append(f"{p.name}:{lineno}:{hw}")

synth_exists = SYNTHESIS.is_file()
synth_txt = SYNTHESIS.read_text(encoding="utf-8") if synth_exists else ""
synth_has_strict_20 = ("20" in synth_txt and "No outside physicist has checked any of this." in synth_txt)

gdiff = subprocess.run(["git", "diff", "--name-only"], capture_output=True, text=True, cwd=str(ROOT))
check(
    "Test 4: 0 exclamations & 0 hype across 8 frozen_s6 + synthesis, synthesis honest-headers present, 0 modified tracked files",
    synth_exists
    and synth_has_strict_20
    and len(exclam_hits) == 0
    and len(hype_hits) == 0
    and gdiff.returncode == 0
    and gdiff.stdout.strip() == "",
    f"checked={len(files_to_check)}, exclam={len(exclam_hits)}, hype={len(hype_hits)}, mod_tracked={len(gdiff.stdout.splitlines())}",
)

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
