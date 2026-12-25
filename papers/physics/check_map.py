"""Sprint 9. Checks where each of the 79 rows is told, and writes the numbers that the papers use.

1  Every row of the frozen chain has just one home, and no other row is named.
2  No row rests on one that comes later, in the same paper or in a later one.
3  Which laws and conditions each paper needs, and how many of its rows need none.
Writes row_numbers.tex (numbers such as I.17) for physics_style.tex.

Run:  python -B -X utf8 -W error check_map.py
"""
import csv
import re
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHAIN = HERE.parents[1] / "docs/toe_sprint8_2026_12/frozen_s8/1_chain.md"
PAPERS = ["I", "II", "III", "IV"]
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


chain, text = {}, CHAIN.read_text(encoding="utf-8")
for line in text[text.index("## 3. The chain"):text.index("## 4. What carries")].splitlines():
    c = [x.strip() for x in line.strip().strip("|").split("|")]
    if line.startswith("|") and len(c) == 8 and c[0] != "Id" and not set(c[0]) <= set("-: "):
        chain[c[0].rstrip(" *")] = dict(laws=c[2].split(), rests=c[3].split(), own=re.findall(r"\([EL]\)", c[4]))

home = list(csv.DictReader((HERE / "row_map.csv").read_text(encoding="utf-8").splitlines(), delimiter=";"))
names = [h["row"] for h in home]
check("Each of the 79 rows has just one home", len(chain) == 79 and sorted(names) == sorted(chain), str(sorted(set(names) ^ set(chain))) if set(names) ^ set(chain) else f"{len(names)} rows")
check("Papers and sections go forward", [PAPERS.index(h["paper"]) * 100 + int(h["section"]) for h in home] == sorted(PAPERS.index(h["paper"]) * 100 + int(h["section"]) for h in home))
place = {n: i for i, n in enumerate(names)}
late = [(n, r) for n in names for r in chain[n]["rests"] if place[r] > place[n]]
check("No row rests on a later one", not late, str(late) if late else "")


def needs(n, what):
    return set(chain[n][what]).union(*[needs(r, what) for r in chain[n]["rests"]])


number, seen = {}, Counter()
for h in home:
    seen[h["paper"]] += 1
    number[h["row"]] = f"{h['paper']}.{seen[h['paper']]}"
free = {n for n in names if not needs(n, "own")}
check("30 rows need no condition, 48 need (E) and 48 need (L)", (len(free), sum("(E)" in needs(n, "own") for n in names), sum("(L)" in needs(n, "own") for n in names)) == (30, 48, 48))
for p in PAPERS:
    mine = [h for h in home if h["paper"] == p]
    out = Counter(next(h["paper"] for h in home if h["row"] == r) for m in mine for r in chain[m["row"]]["rests"])
    print(f"  {p}: {len(mine)} rows, {sum(h['role'] == 'main' for h in mine)} in the main text, {sum(h['row'] in free for h in mine)} without a condition; arrows to {dict(sorted(out.items()))}")

lines = ["% Written by check_map.py from row_map.csv. Do not edit."]
lines += [rf"\defrow{{{h['row']}}}{{{h['paper']}}}{{{number[h['row']]}}}{{{h['title']}}}" for h in home]
(HERE / "row_numbers.tex").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
