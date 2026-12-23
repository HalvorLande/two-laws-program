"""Sprint 3, turn 25, updated in turn 27. Checks the frozen pages of Sprint 3.

Part 1  Every file has the checksum it was frozen with, and the list is complete.
Part 2  Every Agda module is strict, without postulates and holes.
Part 3  The chain passes its own tests, and the summary page says what the chain says.
Part 4  Nothing that was withdrawn is still claimed, and all pages that are named exist.
Part 5  (only with --full) Agda accepts every module, and every script of Sprint 3 passes.

Run:  python -B -X utf8 -W error s3_t025_frozen.py [--full]
      python -B -X utf8 -W error s3_t025_frozen.py --freeze      writes the list of checksums anew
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

from s3_pages import OLD_CHAIN, PROOFS, ROOT, SPRINT2, SPRINT3

PYTHON = [sys.executable, "-B", "-X", "utf8", "-W", "error"]
AGDA = ROOT / "proofs/agda"
SUMS = SPRINT3 / "SHA256SUMS.txt"
HERE = "frozen_s3/"
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def run(*command, cwd=None):
    env = {**os.environ, "LC_ALL": "C.UTF-8", "OPENBLAS_NUM_THREADS": "1", "OMP_NUM_THREADS": "1"}
    r = subprocess.run([str(c) for c in command], capture_output=True, text=True, encoding="utf-8", errors="replace", cwd=cwd, env=env, timeout=600)
    return r.returncode, r.stdout


def digest(path):
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def place(name):
    return SPRINT3 / name[len(HERE):] if name.startswith(HERE) else ROOT / name


def modules_needed():
    """All modules of Sprint 3, all that the chain names, and all of ours that these build on."""
    todo = [f.stem for f in (AGDA / "Opus").glob("S3_*.agda")] + re.findall(r"`(\w+): [^`]+`", (SPRINT3 / "1_chain.md").read_text(encoding="utf-8"))
    seen = set()
    while todo:
        m = todo.pop()
        if m not in seen:
            seen.add(m)
            todo += re.findall(r"import Opus\.(\w+)", (AGDA / f"Opus/{m}.agda").read_text(encoding="utf-8"))
    return sorted(seen)


modules = modules_needed()
there = sorted([HERE + f.relative_to(SPRINT3).as_posix() for f in SPRINT3.rglob("*.md")] + [f"proofs/agda/Opus/{m}.agda" for m in modules]
               + [f"verification/probes_opus/{f.name}" for f in (ROOT / "verification/probes_opus").glob("s3_*.py")])
if "--freeze" in sys.argv:
    SUMS.write_text("".join(f"{digest(place(n))}  {n}\n" for n in there), encoding="utf-8", newline="\n")

print("--- 1. Checksums")
listed = {name: d for d, name in (line.split("  ", 1) for line in SUMS.read_text(encoding="utf-8").splitlines())}
changed = [n for n, d in listed.items() if not place(n).exists() or digest(place(n)) != d]
check("Every frozen file is unchanged", not changed, str(changed) if changed else f"{len(listed)} files")
check("The list is complete", sorted(listed) == there, str(sorted(set(listed) ^ set(there))) if sorted(listed) != there else "")
before = {name.split("/")[-1]: d for d, name in (line.split("  ", 1) for line in (SPRINT2 / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines())}
check("The chain of Sprint 2, where the scripts start, is the frozen one", digest(SPRINT2 / "1_chain.md") == before["1_chain.md"])

print("--- 2. Agda")
bad = []
for m in modules:
    first_line, body = (AGDA / f"Opus/{m}.agda").read_text(encoding="utf-8").split("\n", 1)
    code = re.sub(r"--.*", "", body)
    if first_line.strip() != "{-# OPTIONS --safe --without-K #-}" or re.search(r"\bpostulate\b|\{!|(?<!\S)\?(?!\S)|\{-#", code):
        bad.append(m)
new = [m for m in modules if m.startswith("S3_")]
check("Every module is strict, without postulates, holes or further options", not bad and len(new) == 12, str(bad) if bad else f"{len(modules)} modules, {len(new)} of them new")

print("--- 3. The chain and the summary")
for script, chain_file, what in (("s3_t021_whole_chain.py", OLD_CHAIN, "The chain of turn 21 is what the frozen proofs say"),
                                 ("s3_t023_hard_questions.py", SPRINT3 / "1_chain.md", "The frozen chain is that of turn 21 with the changes of turns 23 and 27")):
    code, out = run(*PYTHON, ROOT / "verification/probes_opus" / script, script[5:7], chain_file)
    check(what, code == 0, out.strip().splitlines()[-1] if out.strip() else "no answer")


def tables(text):
    return [[c.strip() for c in line.strip().strip("|").split("|")] for line in text.splitlines() if line.startswith("|")]


chain_text = (SPRINT3 / "1_chain.md").read_text(encoding="utf-8")
part = {int(m[1]): m[2] for m in re.finditer(r"^## (\d)\. .*?\n(.*?)(?=^## |\Z)", chain_text, re.S | re.M)}
chain = {r[0]: dict(own=r[2].split() + r[4].split(), on=r[3].split(), status=r[5]) for r in tables(part[3]) if len(r) == 7 and r[0] != "Id" and set(r[0]) != {"-"}}
needs, depth = {}, {}
for k, v in chain.items():
    needs[k] = set(v["own"]).union(*(needs[a] for a in v["on"]))
    depth[k] = 1 + max((depth[a] for a in v["on"]), default=0)
falls = {c: sum(c in n for n in needs.values()) for c in set().union(*needs.values())}
clauses, conditions = [c for c in falls if c[0] != "("], [c for c in falls if c[0] == "("]
free = [k for k, n in needs.items() if not n & set(conditions)]
page = (SPRINT3 / "0_what_sprint3_shows.md").read_text(encoding="utf-8")
says = [f"**Now it is {len(clauses)} clauses and {len(conditions)} conditions, {len(falls)} in all.**", f"has fallen from 28 to {len(falls)}.",
        f"Whoever counts one of them gets {len(falls) + 1}, and with both it is {len(falls) + 2}.",
        f"{falls['(E)']} of {len(chain)} results, now also the light cone", f"The other {falls['(E)']} need (E), {falls['(L)']} of them also (L), and {falls['(B)']} of them also (B).",
        f"The longest road through the chain has {max(depth.values())} arrows", "**Ten results need no condition at all:** " + ", ".join(free[:-1]) + " and " + free[-1] + "."]
wrong = [s for s in says if s not in page]
check("Every number on the summary page is the number in the chain", not wrong and len(free) == 10 and all("(E)" in n for n in needs.values() if "(L)" in n or "(B)" in n), str(wrong) if wrong else f"{len(says)} sentences")
check("The chain page gives the same score, with the same two sentences beside it", f"**The score: {len(clauses)} clauses and {len(conditions)} conditions, {len(falls)} in all.**" in part[2]
      and f"gets {len(falls) + 1}." in part[2] and f"and {len(falls) + 2} with both" in part[2])
kinds = {"fully": [], "published": [], "Our own": [], "Estimate": []}
for k, v in chain.items():
    kinds[{"Agda": "fully", "Theorem": "published", "Paper": "Our own", "Estimate": "Estimate"}[re.match(r"\w+", v["status"])[0]]].append(k)
rows = {r[0]: (int(r[1]), r[2].split(", ")) for r in tables(page) if len(r) == 3 and r[1].isdigit() and not r[0].startswith("`")}
check("So is the table of how solid each result is", len(rows) == 4 and all(any(key in name and n == len(ids) and which == ids for name, (n, which) in rows.items()) for key, ids in kinds.items()),
      ", ".join(f"{key} {len(ids)}" for key, ids in kinds.items()))
partly = sum("Agda" in v["status"] and not v["status"].startswith("Agda") for v in chain.values())
check("Agda takes part in as many other results as the page says", f"checks the bookkeeping in {partly} of the other results" in page, str(partly))
second = (SPRINT2 / "1_chain.md").read_text(encoding="utf-8").split("## 2.")[1].split("## 3.")[0]
twelve = {r[0] for r in tables(second) if re.fullmatch(r"\(\w\)", r[0])}
fate = {r[0]: (r[2], r[3]) for r in tables(page) if len(r) == 4 and re.fullmatch(r"\(\w\)", r[0])}
stay = {c for c, (what, _) in fate.items() if "**Stays.**" in what}
by_number = {f.name.split("_")[0]: f.read_text(encoding="utf-8") for f in SPRINT3.glob("*_*.md")}
check("The fate of each of the 12 conditions of Sprint 2 is told, and those that stay are in the chain. Only (B) came in", set(fate) == twelve and len(twelve) == 12 and stay | {"(B)"} == set(conditions) and "(B)" not in twelve
      and "no condition but (B)" in page
      and all(any(c in by_number[n] for n in where.split(", ")) for c, (_, where) in fate.items()), " ".join(sorted(stay)))
old_clauses = set(re.findall(r"\*\((\d[a-z])\)\*", (SPRINT2 / "1_chain.md").read_text(encoding="utf-8").split("## 2.")[0]))
gone = old_clauses - set(clauses)
check("The clauses that carry nothing are the three on the page, and none came in", gone == {"0d", "0h", "2d"} and set(clauses) < old_clauses and all(f"({c})" in page for c in gone), " ".join(sorted(gone)))

print("--- 4. Nothing withdrawn is left")
pages = {f.relative_to(SPRINT3).as_posix(): f.read_text(encoding="utf-8") for f in SPRINT3.rglob("*.md")}
stale = [(n, w) for n, t in pages.items() for w in ("Not attacked", "ot yet attacked", "2026-12-23_s3_") if w in t]
check("No page is marked as untested or points to a working version", not stale, str(stale) if stale else f"{len(pages)} pages")
named = {(n, m) for n, t in pages.items() for m in re.findall(r"`((?:older/)?\w+\.md)`(?! \(frozen, Sprint [12]\))", t)}
missing = [(n, m) for n, m in named if m not in pages]
check("Every page that is named exists, and the summary names them all", not missing and {m for n, m in named if n.startswith("0_")} == set(pages) - {"0_what_sprint3_shows.md"}, str(missing) if missing else f"{len(named)} references")
marks = {"2_whole_room.md": "## 3. *Withdrawn:* cut and paste as a proof of 7b", "3_empty_room.md": "*(Withdrawn in turn 5.)*", "4_no_bags.md": "**A proof that did not work.**",
         "12_out_of_reach.md": "~~The edge argument is not delicate", "13_hard_questions.md": "**The second way fails.**"}
check("What was withdrawn is marked as such where it stands", all(m in pages[n] for n, m in marks.items()), f"{len(marks)} places")
claimed = [(n, w) for n, ws in {"13_hard_questions.md": ["add up to at most *e*²"], "1_chain.md": ["not delicate", "carries no mark", "without any new input", "is (Z)"],
                                    "0_what_sprint3_shows.md": ["not delicate", "carries no mark", "without any new input"]}.items()
           for w in ws if w in pages[n]]
check("The withdrawn claims are not made again", not claimed, str(claimed) if claimed else "")
ledger = [r for r in pages["withdrawn.md"].splitlines() if r.startswith("|") and not r.startswith(("| Turn", "|---"))]
check("Every line of the honesty list says who found it", len(ledger) > 20 and all(re.search(r"(Opus|Gemini)[^|]*\|$", r) for r in ledger), f"{len(ledger)} lines")
told = {n: re.search(r"`verification/probes_opus/(s3_t\d+\w+\.py)` \((\d+)/(\d+)\)", pages[n]) for n in PROOFS.values()}
check("Each proof page names its script and its Agda module", all(told.values()) and all(re.search(r"`proofs/agda/Opus/S3_\w+\.agda`", pages[n]) for n in told), f"{len(told)} pages")

if "--full" in sys.argv:
    print("--- 5. Everything once more")
    scripts = [n for n in listed if re.search(r"/s3_t\d+", n) and "s3_t025_frozen" not in n]
    with ThreadPoolExecutor(3) as pool:
        answers = dict(zip(scripts, pool.map(lambda n: run(*PYTHON, ROOT / n), scripts)))
    failed = [n for n, (code, _) in answers.items() if code]
    check("Every script of Sprint 3 passes", not failed and len(scripts) == 12, ", ".join(failed) or f"{len(scripts)} scripts")
    last = {n.split("/")[-1]: re.search(r"(\d+)/(\d+) checks passed", out) for n, (_, out) in answers.items()}
    differ = [n for n, m in told.items() if not last[m[1]] or last[m[1]].groups() != (m[2], m[3])]
    check("Each has as many checks as its page says", not differ, str(differ) if differ else f"{sum(int(m[1]) for m in last.values())} checks")
    with tempfile.TemporaryDirectory() as tmp:
        shutil.copytree(AGDA, Path(tmp) / "agda", ignore=shutil.ignore_patterns("*.agdai"))     # nothing is taken from an earlier run
        codes = {m: run("agda", "--safe", "--without-K", f"Opus/{m}.agda", cwd=Path(tmp) / "agda")[0] for m in modules}
    check("Agda accepts every module", not any(codes.values()), ", ".join(m for m, c in codes.items() if c) or f"{len(modules)} modules")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
