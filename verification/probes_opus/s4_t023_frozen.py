"""Sprint 4, turn 23. Checks the frozen pages of Sprint 4.

Part 1  Every file has the checksum it was frozen with, and the list is complete.
Part 2  Every Agda module is strict, without postulates and holes.
Part 3  The chain and the pages pass their tests (s4_t019), and no page is still a draft.
Part 4  (only with --full) Agda accepts every module, and every script of Sprint 4 passes.

Run:  python -B -X utf8 -W error s4_t023_frozen.py [--full]
      python -B -X utf8 -W error s4_t023_frozen.py --freeze      writes the list of checksums anew
Line endings do not count, since git may change them. It also works after the pages are moved to the archive.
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

from s3_pages import ROOT, SPRINT3, first

PYTHON = [sys.executable, "-B", "-X", "utf8", "-W", "error"]
AGDA, PROBES = ROOT / "proofs/agda", ROOT / "verification/probes_opus"
SPRINT4 = first("collab/from_opus/frozen_s4", "docs/toe_sprint4_2026_12/frozen_s4")
SUMS, HERE = SPRINT4 / "SHA256SUMS.txt", "frozen_s4/"
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def run(*command, cwd=None):
    env = {**os.environ, "LC_ALL": "C.UTF-8", "OPENBLAS_NUM_THREADS": "1", "OMP_NUM_THREADS": "1"}
    r = subprocess.run([str(c) for c in command], capture_output=True, text=True, encoding="utf-8", errors="replace", cwd=cwd, env=env, timeout=900)
    return r.returncode, r.stdout


def digest(path):
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def place(name):
    return SPRINT4 / name[len(HERE):] if name.startswith(HERE) else ROOT / name


def modules_needed():
    """All modules of Sprint 4, all that the pages name, and all of ours that these build on."""
    text = "".join(f.read_text(encoding="utf-8") for f in SPRINT4.glob("*.md"))
    todo = [f.stem for f in (AGDA / "Opus").glob("S4_*.agda")] + re.findall(r"`(\w+): [^`]+`", text) + re.findall(r"`(S\d_\w+)\.agda`", text)
    seen = set()
    while todo:
        m = todo.pop()
        if m not in seen:
            seen.add(m)
            todo += re.findall(r"import Opus\.(\w+)", (AGDA / f"Opus/{m}.agda").read_text(encoding="utf-8"))
    return sorted(seen)


modules = modules_needed()
named = {x for f in SPRINT4.glob("*.md") for x in re.findall(r"`(s[23]_t\d+_\w+\.py)`", f.read_text(encoding="utf-8"))}
there = sorted([HERE + f.relative_to(SPRINT4).as_posix() for f in SPRINT4.rglob("*.md")] + [f"proofs/agda/Opus/{m}.agda" for m in modules]
               + [f"verification/probes_opus/{n}" for n in {f.name for f in PROBES.glob("s4_*.py")} | named | {"s3_pages.py"}])
if "--freeze" in sys.argv:
    SUMS.write_text("".join(f"{digest(place(n))}  {n}\n" for n in there), encoding="utf-8", newline="\n")

print("--- 1. Checksums")
listed = {name: d for d, name in (line.split("  ", 1) for line in SUMS.read_text(encoding="utf-8").splitlines())}
changed = [n for n, d in listed.items() if not place(n).exists() or digest(place(n)) != d]
check("Every frozen file is unchanged", not changed, str(changed) if changed else f"{len(listed)} files")
check("The list is complete", sorted(listed) == there, str(sorted(set(listed) ^ set(there))) if sorted(listed) != there else "")
before = {n: d for d, n in (line.split("  ", 1) for line in (SPRINT3 / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines())}
other = [n for n, d in before.items() if digest(SPRINT3 / n[len("frozen_s3/"):] if n.startswith("frozen_s3/") else ROOT / n) != d]
check("The frozen files of Sprint 3 are unchanged, too", not other, str(other) if other else f"{len(before)} files")

print("--- 2. Agda")
bad = []
for m in modules:
    first_line, body = (AGDA / f"Opus/{m}.agda").read_text(encoding="utf-8").split("\n", 1)
    code = re.sub(r"--.*", "", body)
    if first_line.strip() != "{-# OPTIONS --safe --without-K #-}" or re.search(r"\bpostulate\b|\{!|(?<!\S)\?(?!\S)|\{-#", code):
        bad.append(m)
new = [m for m in modules if m.startswith("S4_")]
check("Every module is strict, without postulates, holes or further options", not bad and len(new) == 7, str(bad) if bad else f"{len(modules)} modules, {len(new)} of them new")

print("--- 3. The pages")
code, out = run(*PYTHON, PROBES / "s4_t019_first_drafts.py")
check("The chain and the pages pass their tests", code == 0, out.strip().splitlines()[-1] if out.strip() else "no answer")
pages = {f.name: f.read_text(encoding="utf-8") for f in SPRINT4.glob("*.md")}
stale = [(n, w) for n, t in pages.items() for w in ("DRAFT", "Not frozen", "ot attacked", "2026-12-23_s4_") if w in t]
check("No page is a draft, is marked as untested or points to a working version", not stale and all("Frozen in turn" in t[:300] for t in pages.values()), str(stale) if stale else f"{len(pages)} pages")
told = set(re.findall(r"`(\w+\.md)`", pages["0_what_sprint4_shows.md"]))
check("The first page names all the others", told >= set(pages) - {"0_what_sprint4_shows.md"})
ledger = [r for r in pages["withdrawn.md"].splitlines() if r.startswith("|") and not r.startswith(("| Turn", "| Where", "|---"))]
check("Every line of the honesty list says who found it", len(ledger) > 30 and all(re.search(r"(Opus|Gemini)[^|]*\|$", r) for r in ledger), f"{len(ledger)} lines")

if "--full" in sys.argv:
    print("--- 4. Everything once more")
    scripts = [n for n in listed if "/s4_t" in n and "s4_t023_frozen" not in n]
    with ThreadPoolExecutor(3) as pool:
        answers = dict(zip(scripts, pool.map(lambda n: run(*PYTHON, ROOT / n), scripts)))
    failed = [n for n, (c, _) in answers.items() if c]
    counts = [re.search(r"(\d+)/(\d+)", out.strip().splitlines()[-1]) for _, out in answers.values() if out.strip()]
    check("Every script of Sprint 4 passes", not failed and all(counts), ", ".join(failed) or f"{len(scripts)} scripts, {sum(int(m[1]) for m in counts)} checks")
    with tempfile.TemporaryDirectory() as tmp:
        shutil.copytree(AGDA, Path(tmp) / "agda", ignore=shutil.ignore_patterns("*.agdai"))     # nothing is taken from an earlier run
        codes = {m: run("agda", "--safe", "--without-K", f"Opus/{m}.agda", cwd=Path(tmp) / "agda")[0] for m in modules}
    check("Agda accepts every module", not any(codes.values()), ", ".join(m for m, c in codes.items() if c) or f"{len(modules)} modules")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
