"""Sprint 8, turn 13. Checks the frozen pages of Sprint 8.

Part 1  Every file has the checksum it was frozen with, and the list is complete.
Part 2  Every Agda module is strict, without postulates and holes.
Part 3  The chain and the pages pass their tests (s8_t005_pages), and no page is still a draft.
Part 4  (only with --full) Agda accepts every module, and every script of Sprint 8 passes.

Run:  python -B -X utf8 -W error s8_t013_frozen.py [--full]
      python -B -X utf8 -W error s8_t013_frozen.py --freeze      writes the list of checksums anew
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

from s3_pages import ROOT, first

PYTHON = [sys.executable, "-B", "-X", "utf8", "-W", "error"]
AGDA, PROBES = ROOT / "proofs/agda", ROOT / "verification/probes_opus"
SPRINT8 = first("collab/from_opus/frozen_s8", "docs/toe_sprint8_2026_12/frozen_s8")
SUMS, HERE = SPRINT8 / "SHA256SUMS.txt", "frozen_s8/"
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
    return SPRINT8 / name[len(HERE):] if name.startswith(HERE) else ROOT / name


def modules_needed():
    """All modules of Sprint 8, all that the pages name, and all of ours that these build on."""
    text = "".join(f.read_text(encoding="utf-8") for f in SPRINT8.glob("*.md"))
    todo = [f.stem for f in (AGDA / "Opus").glob("S8_*.agda")] + re.findall(r"`(\w+): [^`]+`", text) + re.findall(r"`(S\d_\w+)\.agda`", text)
    seen = set()
    while todo:
        m = todo.pop()
        if m not in seen:
            seen.add(m)
            todo += re.findall(r"import Opus\.(\w+)", (AGDA / f"Opus/{m}.agda").read_text(encoding="utf-8"))
    return sorted(seen)


modules = modules_needed()
named = {x for f in SPRINT8.glob("*.md") for x in re.findall(r"`(?:verification/probes_opus/)?(s[234567]_t\d+_\w+\.py)`", f.read_text(encoding="utf-8"))}
there = sorted([HERE + f.relative_to(SPRINT8).as_posix() for f in SPRINT8.rglob("*.md")] + [f"proofs/agda/Opus/{m}.agda" for m in modules]
               + [f"verification/probes_opus/{n}" for n in {f.name for f in PROBES.glob("s8_*.py")} | named | {"s3_pages.py"}])
if "--freeze" in sys.argv:
    SUMS.write_text("".join(f"{digest(place(n))}  {n}\n" for n in there), encoding="utf-8", newline="\n")

print("--- 1. Checksums")
listed = {name: d for d, name in (line.split("  ", 1) for line in SUMS.read_text(encoding="utf-8").splitlines())}
changed = [n for n, d in listed.items() if not place(n).exists() or digest(place(n)) != d]
check("Every frozen file is unchanged", not changed, str(changed) if changed else f"{len(listed)} files")
check("The list is complete", sorted(listed) == there, str(sorted(set(listed) ^ set(there))) if sorted(listed) != there else "")
for number in "34567":
    folder = first(f"collab/from_opus/frozen_s{number}", f"docs/toe_sprint{number}_2026_12/frozen_s{number}")
    before = {n: d for d, n in (line.split("  ", 1) for line in (folder / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines())}
    own = f"frozen_s{number}/"
    other = [n for n, d in before.items() if digest(folder / n[len(own):] if n.startswith(own) else ROOT / n) != d]
    check(f"The frozen files of Sprint {number} are unchanged, too", not other, str(other) if other else f"{len(before)} files")

print("--- 2. Agda")
bad = []
for m in modules:
    first_line, body = (AGDA / f"Opus/{m}.agda").read_text(encoding="utf-8").split("\n", 1)
    code = re.sub(r"--.*", "", body)
    if first_line.strip() != "{-# OPTIONS --safe --without-K #-}" or re.search(r"\bpostulate\b|\{!|(?<!\S)\?(?!\S)|\{-#", code):
        bad.append(m)
new = [m for m in modules if m.startswith("S8_")]
check("Every module is strict, without postulates, holes or further options", not bad and len(new) == 1, str(bad) if bad else f"{len(modules)} modules, {len(new)} of them new")

print("--- 3. The pages")
for name in ("s8_t005_pages.py",):
    code, out = run(*PYTHON, PROBES / name)
    check(f"The chain and the pages pass {name}", code == 0, out.strip().splitlines()[-1] if out.strip() else "no answer")
pages = {f.name: f.read_text(encoding="utf-8") for f in SPRINT8.glob("*.md")}
stale = [(n, w) for n, t in pages.items() for w in ("draft, turn", "Not frozen", "2026-12-24_s8_", "draft_s8") if w in t]
check("No page is a draft, or points to a working version", not stale and all("Frozen in turn" in t[:300] for t in pages.values()), str(stale) if stale else f"{len(pages)} pages")
told = set(re.findall(r"`(\w+\.md)`", pages["0_what_sprint8_shows.md"]))
check("The first page names all the others", told >= set(pages) - {"0_what_sprint8_shows.md"})
ledger = [r for r in pages["withdrawn.md"].splitlines() if r.startswith("|") and re.match(r"\| \d+ \|", r)]
check("Every line of the honesty list says who found it", len(ledger) >= 20 and all(re.search(r"(Opus|Gemini|[Ff]resh reader)[^|]*\|$", r) for r in ledger), f"{len(ledger)} lines")

if "--full" in sys.argv:
    print("--- 4. Everything once more")
    scripts = [n for n in listed if "/s8_t" in n and "s8_t013_frozen" not in n]
    with ThreadPoolExecutor(3) as pool:
        answers = dict(zip(scripts, pool.map(lambda n: run(*PYTHON, ROOT / n), scripts)))
    failed = [n for n, (c, _) in answers.items() if c]
    counts = [re.search(r"(\d+)/(\d+)", out.strip().splitlines()[-1]) if out.strip() else None for _, out in answers.values()]
    check("Every script of Sprint 8 passes", not failed and all(counts) and all(m[1] == m[2] for m in counts if m), ", ".join(failed) or f"{len(scripts)} scripts, {sum(int(m[1]) for m in counts if m)} checks")
    with tempfile.TemporaryDirectory() as tmp:
        shutil.copytree(AGDA, Path(tmp) / "agda", ignore=shutil.ignore_patterns("*.agdai"))     # nothing is taken from an earlier run
        lines = ["{-# OPTIONS --safe --without-K #-}", "module AllOfSprint8 where"] + [f"import Opus.{m}" for m in modules]
        (Path(tmp) / "agda/AllOfSprint8.agda").write_text("\n".join(lines) + "\n", encoding="utf-8")
        code, out = run("agda", "--transliterate", "--safe", "--without-K", "AllOfSprint8.agda", cwd=Path(tmp) / "agda")
        built = {f.stem for f in (Path(tmp) / "agda").rglob("*.agdai")}
    check("Agda accepts every module", code == 0 and set(modules) <= built, out.strip()[-300:] if code else f"{len(modules)} modules, all built anew")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
