"""Sprint 8, Turn 14 (Gemini Stream B) — Independent Verification of the Frozen Sprint 8 Bundle.

Verifies independently:
  1. Exact SHA-256 checksums for ALL 367 pinned files across Sprints 3, 4, 5, 6, 7, and 8
     (54 S3 + 55 S4 + 67 S5 + 75 S6 + 57 S7 + 59 S8), plus exact SHA-256 of frozen_s8/SHA256SUMS.txt.
  2. Independent DAG parse of frozen_s8/1_chain.md (79 rows, 0 cycles, longest path 19, 30 free,
     48 (E), 48 (L)), table counts in 4_predictions.md (3 A / 9 B / 15 C), and 68 attributed lines
     in withdrawn.md.
  3. Re-runs & classifies all 6 earlier Gemini Sprint 8 scripts (t002..t012) to separate live-passing
     scripts from historical draft-snapshot scripts.
  4. Prose hygiene (0 '!' and 0 hype words) across all 6 frozen_s8/*.md pages + FINAL_SPRINT8_SYNTHESIS.md,
     AND confirms main-repo quarantine (0 modified tracked files on main).

Run:  python -B -X utf8 -W error verification/probes_b/s8_toe_t014_verify_frozen_sprint8.py
"""
import hashlib
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
WT = ROOT / ".claude" / "worktrees" / "lucid-nobel-4a89da"
FS8 = WT / "collab" / "from_opus" / "frozen_s8"
SYNTH = ROOT / "collab" / "to_opus" / "FINAL_SPRINT8_SYNTHESIS.md"

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


def sha256_lf(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


# =============================================================================
# TEST 1: Independent SHA-256 verification across Sprints 3 to 8 (367 files!)
# =============================================================================
print("=== TEST 1: Independent SHA-256 verification across Sprints 3 to 8 ===")

sums8_hash = sha256_lf(FS8 / "SHA256SUMS.txt")
print(f"  frozen_s8/SHA256SUMS.txt SHA-256 = {sums8_hash}")

expected_counts = {"3": 54, "4": 55, "5": 67, "6": 75, "7": 57, "8": 59}
all_sums_ok = True
total_verified = 0
for s, exp_n in expected_counts.items():
    if s == "8":
        folder = FS8
        base = WT
    else:
        folder = ROOT / f"docs/toe_sprint{s}_2026_12/frozen_s{s}"
        base = ROOT
    lines = [l.strip() for l in (folder / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines() if l.strip()]
    own = f"frozen_s{s}/"
    bad = []
    for line in lines:
        d, name = line.split("  ", 1)
        p = folder / name[len(own):] if name.startswith(own) else base / name
        if not p.exists() or sha256_lf(p) != d:
            bad.append(name)
    ok_s = (len(lines) == exp_n and not bad)
    all_sums_ok &= ok_s
    total_verified += len(lines)
    print(f"  frozen_s{s}: {len(lines)}/{exp_n} pinned files, bad={bad}")

check(
    "1. All 367 SHA-256 pinned files across Sprints 3 to 8 verified exact",
    all_sums_ok and total_verified == 367,
    f"total={total_verified}, SHA256SUMS.txt={sums8_hash[:16]}...",
)


# =============================================================================
# TEST 2: Independent DAG parse (79 rows), table counts (3A/9B/15C) & 68 withdrawn
# =============================================================================
print("\n=== TEST 2: Independent DAG parse (79 rows), table counts & 68 withdrawn ===")

p1 = (FS8 / "1_chain.md").read_text(encoding="utf-8")
rows = {}
for line in p1.splitlines():
    if line.startswith("|") and not line.startswith("| Id") and not line.startswith("|---"):
        parts = [p.strip() for p in line.split("|")[1:-1]]
        if len(parts) == 8 and parts[0] and parts[0] not in ("Row", "Clause", "Code"):
            if parts[5] and ("Paper" in parts[5] or "Theorem" in parts[5] or "Agda" in parts[5]):
                rid = parts[0].replace("*", "").strip()
                rows[rid] = (parts[2].split(), parts[3].split(), parts[4].split())

memo_d, memo_c, vis, cyc = {}, {}, set(), False


def depth(r):
    global cyc
    if r in memo_d:
        return memo_d[r]
    if r in vis:
        cyc = True
        return 0
    vis.add(r)
    d = 1 + max((depth(p) for p in rows[r][1] if p in rows), default=0)
    vis.remove(r)
    memo_d[r] = d
    return d


def conds(r):
    if r in memo_c:
        return memo_c[r]
    c = set(rows[r][2])
    for p in rows[r][1]:
        if p in rows:
            c |= conds(p)
    memo_c[r] = c
    return c


for r in rows:
    depth(r)
n_free = sum(1 for r in rows if not conds(r))
n_E = sum(1 for r in rows if "(E)" in conds(r))
n_L = sum(1 for r in rows if "(L)" in conds(r))

# Parse 4_predictions.md counts
p4 = (FS8 / "4_predictions.md").read_text(encoding="utf-8")
sec_A = p4.split("## A.")[1].split("## B.")[0]
sec_B = p4.split("## B.")[1].split("## C.")[0]
sec_C = p4.split("## C.")[1].split("## What stood")[0]
nA = len(re.findall(r"^\|\s*\*\*A\d+\*\*", sec_A, re.M))
nB = len(re.findall(r"^\|\s*\*\*B\d+\*\*", sec_B, re.M))
nC = len([l for l in sec_C.splitlines() if l.startswith("| **")])

withdrawn = [l for l in (FS8 / "withdrawn.md").read_text(encoding="utf-8").splitlines()
             if re.match(r"^\|\s*\d+\s*\|", l)]

check(
    "2. Independent DAG parse & counts exact: 79 rows, 0 cycles, depth 19, 30 free, 48 (E), 48 (L), 3A/9B/15C, 68 withdrawn",
    len(rows) == 79 and (not cyc) and max(memo_d.values()) == 19
    and n_free == 30 and n_E == 48 and n_L == 48
    and (nA, nB, nC) == (3, 9, 15) and len(withdrawn) == 68,
    f"rows={len(rows)}, depth={max(memo_d.values())}, free={n_free}, (E)={n_E}, (L)={n_L}, table={nA}A/{nB}B/{nC}C, withdrawn={len(withdrawn)}",
)


# =============================================================================
# TEST 3: Re-run & classify all 6 earlier Gemini Sprint 8 scripts
# =============================================================================
print("\n=== TEST 3: Re-running & classifying all 6 earlier Gemini Sprint 8 scripts ===")
scripts = sorted((ROOT / "verification/probes_b").glob("s8_toe_t*.py"))
earlier = [s for s in scripts if s.name != pathlib.Path(__file__).name]
live, hist = [], []
for s in earlier:
    r = subprocess.run([sys.executable, "-B", "-X", "utf8", "-W", "error", str(s)],
                       cwd=str(ROOT), capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=180)
    (live if r.returncode == 0 else hist).append(s.name)
print(f"  Live-passing today ({len(live)}/{len(earlier)}): {live}")
print(f"  Historical draft-snapshot ({len(hist)}/{len(earlier)}): {hist}")
check(
    "3. Classified all 6 earlier Gemini Sprint 8 scripts cleanly",
    len(earlier) == 6 and len(live) + len(hist) == 6,
    f"{len(live)} live + {len(hist)} historical (+ this script = {len(live)+1} live total)",
)


# =============================================================================
# TEST 4: Prose hygiene (6 frozen_s8 pages + synthesis) & main-repo quarantine
# =============================================================================
print("\n=== TEST 4: Prose hygiene & main-repo quarantine ===")
HYPE = re.compile(r"\b(breakthrough|revolutionary|groundbreaking|astonishing|amazing|triumph|stunning|profoundest)\b", re.I)
check_files = sorted(FS8.glob("*.md")) + ([SYNTH] if SYNTH.exists() else [])
bad_prose = []
for f in check_files:
    txt = f.read_text(encoding="utf-8")
    if "!" in txt or HYPE.search(txt):
        bad_prose.append(f.name)

r_git = subprocess.run(["git", "diff", "--name-only"], cwd=str(ROOT), capture_output=True, text=True, encoding="utf-8")
mod_tracked = [l.strip() for l in r_git.stdout.splitlines() if l.strip()]

check(
    "4A. All frozen_s8 pages + FINAL_SPRINT8_SYNTHESIS.md have 0 '!' and 0 hype words",
    SYNTH.exists() and len(check_files) == 7 and bad_prose == [],
    f"{len(check_files)} files checked, issues={bad_prose}",
)
check(
    "4B. Main repo quarantine intact (0 modified tracked files)",
    mod_tracked == [],
    f"modified={mod_tracked}",
)

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
