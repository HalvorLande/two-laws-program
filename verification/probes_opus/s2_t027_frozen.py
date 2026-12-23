"""Sprint 2, turn 27. Checks the frozen pages of Sprint 2.

Part 1  Every file has the checksum it was frozen with, and no file is missing from the list.
Part 2  Every Agda module is strict, without postulates and holes.
Part 3  The chain passes its own test, and the summary page says what the chain says.
Part 4  Nothing that was withdrawn is still claimed, and all pages that are named exist.
Part 5  (only with --full) Agda accepts every module, and every script of Sprint 2 passes.

Run:  python -B -X utf8 -W error s2_t027_frozen.py [--full]
Line endings do not count, since git may change them.
"""
import hashlib
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FROZEN = ROOT / "collab/from_opus/frozen_s2"
FULL = "--full" in sys.argv
PYTHON = [sys.executable, "-B", "-X", "utf8", "-W", "error"]
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def run(*command, cwd=None):
    r = subprocess.run([str(c) for c in command], capture_output=True, text=True, encoding="utf-8", errors="replace", cwd=cwd, timeout=300)
    return r.returncode, r.stdout


print("--- 1. Checksums")
listed = {name: digest for digest, name in (line.split("  ", 1) for line in (FROZEN / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines())}
changed = [n for n, d in listed.items() if not (ROOT / n).exists() or hashlib.sha256((ROOT / n).read_bytes().replace(b"\r\n", b"\n")).hexdigest() != d]
cited = sorted(set(re.findall(r"`(\w+): [^`]+`", (FROZEN / "1_chain.md").read_text(encoding="utf-8"))))
there = [f.relative_to(ROOT).as_posix() for pattern in ("collab/from_opus/frozen_s2/*.md", "proofs/agda/Opus/S2_*.agda", "verification/probes_opus/s2_t*.py") for f in ROOT.glob(pattern)]
missing = sorted((set(there) | {f"proofs/agda/Opus/{m}.agda" for m in cited}) ^ set(listed))
check("Every frozen file is unchanged", not changed, str(changed) if changed else f"{len(listed)} files")
check("The list is complete", not missing, str(missing) if missing else "")

print("--- 2. Agda")
modules = sorted({*(ROOT / "proofs/agda/Opus").glob("S2_*.agda"), *(ROOT / f"proofs/agda/Opus/{m}.agda" for m in cited)})
older = [f for f in modules if not f.name.startswith("S2_")]
bad = []
for f in modules:
    code = re.sub(r"--.*", "", f.read_text(encoding="utf-8").split("\n", 1)[1])
    first = f.read_text(encoding="utf-8").split("\n", 1)[0].strip()
    if first != "{-# OPTIONS --safe --without-K #-}" or re.search(r"\bpostulate\b|\{!|(?<!\S)\?(?!\S)|\{-#", code):
        bad.append(f.name)
check("Every module is strict, without postulates, holes or further options", not bad and (len(modules), len(older)) == (17, 4), str(bad) if bad else f"{len(modules)} modules, {len(older)} of them from Sprint 1")

print("--- 3. The chain and the summary")
code, out = run(*PYTHON, ROOT / "verification/probes_opus/s2_t023_follow_the_arrows.py", 23, FROZEN / "1_chain.md")
check("The frozen chain passes its own test, against the frozen proofs", code == 0, out.strip().splitlines()[-1])
chain_text = (FROZEN / "1_chain.md").read_text(encoding="utf-8")
part = {int(m[1]): m[2] for m in re.finditer(r"^## (\d)\. .*?\n(.*?)(?=^## |\Z)", chain_text, re.S | re.M)}
table = [[c.strip() for c in line.strip("|").split("|")] for line in part[3].splitlines() if line.startswith("|")][2:]
chain = {r[0]: dict(own=r[2].split() + r[4].split(), on=r[3].split(), status=r[5]) for r in table}
ancestors = {}
for k, v in chain.items():
    ancestors[k] = set(v["on"]).union(*(ancestors[r] for r in v["on"]))
needs = {k: set(v["own"]).union(*(chain[a]["own"] for a in ancestors[k])) for k, v in chain.items()}
depth = {}
for k, v in chain.items():
    depth[k] = 1 + max((depth[r] for r in v["on"]), default=0)
falls = lambda c: sum(c in n for n in needs.values())
free = sum(not any(c.startswith("(") for c in n) for n in needs.values())
clauses = {c for n in needs.values() for c in n if not c.startswith("(")}
conditions = {c for n in needs.values() for c in n if c.startswith("(")}
page = (FROZEN / "0_what_sprint2_shows.md").read_text(encoding="utf-8")
says = [
    f"**With {len(conditions)} conditions beside the laws, they do",
    f"The laws alone give {free} of the {len(chain)} results. The other {len(chain) - free},",
    f"now there are {len(clauses)} clauses and {len(conditions)} conditions",
    f"is the state where nothing is settled, {falls('(E)')} of {len(chain)} results fall",
    f"that the world has very different sizes, {falls('(L)')} fall too",
    f"about small balls, {falls('(b)')} fall",
    f"The longest road through the chain has {max(depth.values())} arrows",
]
wrong = [s for s in says if s not in page]
check("Every number on the summary page is the number in the chain", not wrong, str(wrong) if wrong else f"{len(says)} sentences")
kinds = {"fully": [], "published": [], "Our own": [], "Estimate": []}
for k, v in chain.items():
    kinds["fully" if v["status"].startswith("Agda") else "published" if v["status"].startswith("Theorem") else "Our own" if v["status"].startswith("Paper") else "Estimate"].append(k)
rows = {r[0]: (int(r[1]), r[2].split(", ")) for r in ([c.strip() for c in line.strip("|").split("|")] for line in page.splitlines() if line.startswith("|")) if r[1].isdigit()}
check("So is the table of how solid each result is", len(rows) == 4 and all(any(key in name and n == len(ids) and sorted(ids) == sorted(which) for name, (n, which) in rows.items()) for key, ids in kinds.items()),
      ", ".join(f"{key} {len(ids)}" for key, ids in kinds.items()))
partly = sum("Agda" in v["status"] and not v["status"].startswith("Agda") for v in chain.values())
check("Agda takes part in as many other results as the page says", f"checks the bookkeeping in {partly} of the other results" in page, str(partly))
touched = {k for k in chain if k == "hole" or "hole" in ancestors[k]}
check("The puzzle of old holes touches the last block only", touched == {"hole", "17", "18"} and "hole, 17 and 18" in page)
late = [k for k in ("6", "8", "10") if "(m)" not in needs[k] or "G" not in ancestors[k]]
check("Steps 6, 8 and 10 rest both on a finite room and on pieces that fly apart", not late)

print("--- 4. Nothing withdrawn is left")
pages = {f.name: f.read_text(encoding="utf-8") for f in FROZEN.glob("*.md")}
stale = [(n, w) for n, t in pages.items() for w in ("Not yet attacked", "not yet attacked", "2026-12-23_s2_0") if w in t]
check("No page is marked as untested or points to an old version", not stale, str(stale) if stale else f"{len(pages)} pages")
named = {(n, m) for n, t in pages.items() for m in re.findall(r"`(\d_\w+\.md)`(?! \(frozen, Sprint 1\))", t)}
gone = [(n, m) for n, m in named if m not in pages]
check("Every page that is named exists", not gone and len(named) > 5, str(gone) if gone else f"{len(named)} references")
withdrawn = {"6_fewer_sentences.md": ["**Theorem Y.**", "So the whole is settled.\n"], "7_one_clause_at_a_time.md": ["One clause is not needed", "some ways never get their turn"]}
left = [(n, w) for n, ws in withdrawn.items() for w in ws if w in pages[n]]
check("The withdrawn claims are gone from the frozen proofs", not left, str(left) if left else "")
ledger = [r for r in pages["9_withdrawn.md"].splitlines() if r.startswith("|") and not r.startswith(("| Turn", "|---"))]
check("Every line of the honesty list says who found it", len(ledger) > 20 and all(re.search(r"(Opus|Gemini)[^|]*\|$", r) for r in ledger), f"{len(ledger)} lines")

if FULL:
    print("--- 5. Everything once more")
    scripts = [n for n in listed if n.startswith("verification") and "s2_t027_frozen" not in n]
    with ThreadPoolExecutor(4) as pool:
        codes = list(pool.map(lambda n: run(*PYTHON, ROOT / n)[0], scripts))
    check("Every script of Sprint 2 passes", not any(codes), ", ".join(n for n, c in zip(scripts, codes) if c) or f"{len(scripts)} scripts")
    with tempfile.TemporaryDirectory() as tmp:
        shutil.copytree(ROOT / "proofs/agda", Path(tmp) / "agda", ignore=shutil.ignore_patterns("*.agdai"))     # some modules use others
        codes = [run("agda", "--safe", "--without-K", f"Opus/{f.name}", cwd=Path(tmp) / "agda")[0] for f in modules]
    check("Agda accepts every module", not any(codes), ", ".join(f.name for f, c in zip(modules, codes) if c) or f"{len(modules)} modules")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
