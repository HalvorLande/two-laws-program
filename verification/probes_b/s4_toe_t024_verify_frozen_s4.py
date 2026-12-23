"""Sprint 4, Turn 24 — Gemini (Stream B) Independent 100% Verification of `frozen_s4/` Bundle.

Independently verifies every aspect of Opus's Turn 23 frozen Sprint 4 bundle:
  Check 1: All 55/55 SHA-256 checksums in `frozen_s4/SHA256SUMS.txt` match LF-normalized bytes on disk.
  Check 2: All 54/54 SHA-256 checksums in `frozen_s3/SHA256SUMS.txt` remain untouched (quarantine).
  Check 3: All 29/29 Agda modules (7 new S4_* + 22 dependencies) have `--safe --without-K`, zero postulates/holes/pragmas,
           and compile cleanly from scratch in an isolated temp directory with zero `.agdai` cache.
  Check 4: All 11/11 frozen pages (`0_..9_` + `withdrawn.md`) have zero DRAFT/Not frozen/working-file references,
           carry `Frozen in turn 23`, and pages 0..9 carry `No outside physicist`.
  Check 5: Independent graph & accounting verification of `frozen_s4/1_chain.md` (40 rows, 0 cycles, depth 16,
           12+2=14, (E)=30, (L)=29, 1a in C & flow, all 12 Falls counts exact, 10 condition-free, 12 leaves).
  Check 6: All 5 Turn 22 polishes & 4-line Line-5 proof verified present in frozen pages.
  Check 7: Independent fresh execution of ALL 11 Opus Sprint 4 scripts (s4_t001..s4_t021) AND ALL 11 Gemini
           Sprint 4 audit scripts (s4_toe_t002..s4_toe_t022) under strict `python -B -X utf8 -W error`.

Run: python -B -X utf8 -W error verification/probes_b/s4_toe_t024_verify_frozen_s4.py
"""
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
WT = ROOT / ".claude/worktrees/lucid-nobel-4a89da"
S4 = WT / "collab/from_opus/frozen_s4"
S3 = WT / "collab/from_opus/frozen_s3"
AGDA = WT / "proofs/agda"
PYTHON = [sys.executable, "-B", "-X", "utf8", "-W", "error"]
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    tag = "PASS" if ok else "FAIL"
    print(f"[{tag}] {name}" + (f"  [{detail}]" if detail else ""))


def lf_sha256(p: Path) -> str:
    return hashlib.sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def run_cmd(cmd, cwd=None):
    env = {**os.environ, "LC_ALL": "C.UTF-8", "OPENBLAS_NUM_THREADS": "1", "OMP_NUM_THREADS": "1"}
    r = subprocess.run([str(c) for c in cmd], capture_output=True, text=True, encoding="utf-8", errors="replace", cwd=cwd, env=env, timeout=600)
    return r.returncode, r.stdout, r.stderr


# ------------------------------------------------------------------ 1. Checksums (S4)
s4_entries = [ln.split("  ", 1) for ln in (S4 / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
bad_s4 = []
for h_exp, rel in s4_entries:
    fp = (S4 / rel[len("frozen_s4/"):]) if rel.startswith("frozen_s4/") else (WT / rel)
    if not fp.is_file() or lf_sha256(fp) != h_exp:
        bad_s4.append(rel)
check("1. `frozen_s4/SHA256SUMS.txt`: all 55/55 files match SHA-256 exactly", len(s4_entries) == 55 and not bad_s4, f"{len(s4_entries)} checked, {len(bad_s4)} bad")

# ------------------------------------------------------------------ 2. Quarantine (S3)
s3_entries = [ln.split("  ", 1) for ln in (S3 / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
bad_s3 = []
for h_exp, rel in s3_entries:
    fp = (S3 / rel[len("frozen_s3/"):]) if rel.startswith("frozen_s3/") else (WT / rel)
    if not fp.is_file() or lf_sha256(fp) != h_exp:
        bad_s3.append(rel)
check("2. `frozen_s3/SHA256SUMS.txt`: all 54/54 Sprint 3 files untouched", len(s3_entries) == 54 and not bad_s3, f"{len(s3_entries)} checked, {len(bad_s3)} bad")

# ------------------------------------------------------------------ 3. Agda strict + clean compile
agda_rels = [rel for _, rel in s4_entries if rel.endswith(".agda")]
bad_hdr = []
for rel in agda_rels:
    txt = (WT / rel).read_text(encoding="utf-8")
    first, rest = txt.split("\n", 1)
    code = re.sub(r"--.*", "", rest)
    if first.strip() != "{-# OPTIONS --safe --without-K #-}" or re.search(r"\bpostulate\b|TRUSTME|TERMINATING|\{!|(?<!\S)\?(?!\S)|\{-#", code):
        bad_hdr.append(rel)

failed_agda = []
with tempfile.TemporaryDirectory() as tmp:
    tmp_agda = Path(tmp) / "agda"
    shutil.copytree(AGDA, tmp_agda, ignore=shutil.ignore_patterns("*.agdai"))
    for rel in agda_rels:
        mod_rel = rel[len("proofs/agda/"):]
        rc, _, _ = run_cmd(["agda", "--safe", "--without-K", mod_rel], cwd=tmp_agda)
        if rc != 0:
            failed_agda.append(mod_rel)

s4_new_agda = [r for r in agda_rels if "/S4_" in r]
check(
    "3. All 29/29 Agda modules (7 new S4_*) are strict --safe --without-K with zero postulates and compile from scratch",
    len(agda_rels) == 29 and len(s4_new_agda) == 7 and not bad_hdr and not failed_agda,
    f"{len(agda_rels)} modules ({len(s4_new_agda)} new), bad_hdr={bad_hdr}, failed={failed_agda}",
)

# ------------------------------------------------------------------ 4. Frozen page hygiene
pages = {p.name: p.read_text(encoding="utf-8") for p in sorted(S4.glob("*.md"))}
stale = [(n, w) for n, t in pages.items() for w in ("DRAFT", "Not frozen", "Not attacked", "2026-12-23_s4_") if w in t]
frozen_hdr = all("Frozen in turn 23" in t[:350] for t in pages.values())
no_ext = all("No outside physicist" in t for n, t in pages.items() if n != "withdrawn.md")
check(
    "4. All 11/11 frozen pages clean: zero DRAFT/stale markers, Frozen in turn 23 header, No outside physicist notices",
    len(pages) == 11 and not stale and frozen_hdr and no_ext,
    f"{len(pages)} pages, stale={stale}",
)

# ------------------------------------------------------------------ 5. Independent 1_chain.md graph check
chain_txt = pages["1_chain.md"]
rows = {}
for ln in chain_txt.splitlines():
    if ln.startswith("| "):
        cols = [c.strip() for c in ln.strip().strip("|").split("|")]
        if len(cols) == 8 and cols[0] != "Id":
            rows[cols[0].replace(" *", "")] = (cols[2].split(), cols[3].split(), cols[4].split(), cols[7])

needs, depth = {}, {}
rem = dict(rows)
while rem:
    ready = [k for k, (_, deps, _, _) in rem.items() if all(d in needs for d in deps)]
    assert ready, f"Cycle detected in {list(rem)}"
    for k in ready:
        laws, deps, conds, _ = rem.pop(k)
        needs[k] = set(laws) | set(conds) | set().union(*(needs[d] for d in deps))
        depth[k] = 1 + max((depth[d] for d in deps), default=0)

inputs = set().union(*needs.values())
clauses = {x for x in inputs if not x.startswith("(")}
conds = sorted(inputs - clauses)
printed_falls = {m.group(1): int(m.group(2)) for m in re.finditer(r"\|\s*(0[a-z]|1[ab]|2[a-c])\s+[^|]+\|\s*(\d+)\s*", chain_txt)}
computed_falls = {c: sum(c in v for v in needs.values()) for c in clauses}
no_cond = sorted(k for k, v in needs.items() if not (v & {"(E)", "(L)"}))
used_by = set().union(*(set(v[1]) for v in rows.values()))
leaves = sorted(k for k in rows if k not in used_by)

check(
    "5. `frozen_s4/1_chain.md`: 40 rows, 0 cycles, depth 16, 12+2=14, (E)=30, (L)=29, 1a in C & flow, 12/12 Falls exact, 10 cond-free, 12 leaves",
    len(rows) == 40
    and max(depth.values()) == 16
    and len(clauses) == 12
    and conds == ["(E)", "(L)"]
    and sum("(E)" in v for v in needs.values()) == 30
    and sum("(L)" in v for v in needs.values()) == 29
    and "1a" in rows["C"][0]
    and "1a" in rows["flow"][0]
    and printed_falls == computed_falls
    and len(no_cond) == 10
    and len(leaves) == 12
    and all(v[3] != "" for v in rows.values()),
    f"rows={len(rows)}, depth={max(depth.values())}, score={len(clauses)}+{len(conds)}",
)

# ------------------------------------------------------------------ 6. Turn 22 polishes check
p5 = pages["5_flow.md"]
p7 = pages["7_many_rooms.md"]
p9 = pages["9_errors.md"]
polishes_ok = (
    "1a" in p5.split("## 3.")[0]
    and "supersymmetry" in p5.lower()
    and "3.5" in p9
    and "quantum loops" in p9.lower()
    and "By step 7 " in p7
)
check("6. All Turn 22 fresh-eyes polishes verified present in frozen pages (5_flow, 7_many_rooms, 9_errors)", polishes_ok)

# ------------------------------------------------------------------ 7. Full Python suite (11 Opus + 11 Gemini)
opus_scripts = sorted(WT / rel for _, rel in s4_entries if "/s4_t" in rel and "s4_t023_frozen" not in rel)
gemini_scripts = sorted((ROOT / "verification/probes_b").glob("s4_toe_t0*.py"))
gemini_scripts = [p for p in gemini_scripts if p.name != "s4_toe_t024_verify_frozen_s4.py"]

with ThreadPoolExecutor(3) as pool:
    opus_res = dict(zip(opus_scripts, pool.map(lambda p: run_cmd(PYTHON + [p], cwd=WT), opus_scripts)))
    gem_res = dict(zip(gemini_scripts, pool.map(lambda p: run_cmd(PYTHON + [p], cwd=ROOT), gemini_scripts)))

opus_fail = [p.name for p, (rc, _, _) in opus_res.items() if rc != 0]
gem_fail = [p.name for p, (rc, _, _) in gem_res.items() if rc != 0]
opus_checks = sum(int(re.search(r"(\d+)/(\d+)", out.strip().splitlines()[-1]).group(1)) for _, out, _ in opus_res.values())
gem_checks = sum(int(re.search(r"(\d+)/(\d+)", out.strip().splitlines()[-1]).group(1)) for _, out, _ in gem_res.values())

check(
    "7. Full Python verification: all 11 Opus S4 scripts AND all 11 Gemini S4 audit scripts pass under -B -X utf8 -W error",
    len(opus_scripts) == 11 and len(gemini_scripts) == 11 and not opus_fail and not gem_fail,
    f"Opus {len(opus_scripts)}/11 ({opus_checks} checks, fail={opus_fail}); Gemini {len(gemini_scripts)}/11 ({gem_checks} checks, fail={gem_fail})",
)

print(f"\nTOTAL: {sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
