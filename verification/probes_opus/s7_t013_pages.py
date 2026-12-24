"""Sprint 7, turn 13. Checks the pages of frozen_s7 against each other, and against what they name.

Part 1  The chain: no circle, and every number that is said about it.
Part 2  Every place, lemma, page, section and script that the pages name is there.
Part 3  Numbers that several pages give, computed once more.
Part 4  The honesty list, and what the first page says of the others.

Run:  python -B -X utf8 -W error s7_t013_pages.py
"""
import math
import re
import sys

from s3_pages import ROOT, first

PAGES = first("collab/from_opus/frozen_s7", "docs/toe_sprint7_2026_12/frozen_s7")
FOLDER = {n: first(f"collab/from_opus/frozen{'' if n == 1 else f'_s{n}'}", f"docs/toe_sprint{'' if n == 1 else n}_2026_12/frozen{'' if n == 1 else f'_s{n}'}") for n in range(1, 8)}
AGDA, PROBES = ROOT / "proofs/agda", ROOT / "verification/probes_opus"
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


text = {f.name: f.read_text(encoding="utf-8") for f in sorted(PAGES.glob("*.md"))}
chain, front = text["1_chain.md"], text["0_what_sprint7_shows.md"]

print("--- 1. The chain")


def read(page):
    rows = {}
    for line in page.splitlines():
        cell = [x.strip() for x in line.strip().strip("|").split("|")]
        if line.startswith("| ") and len(cell) == 8 and cell[0] != "Id":
            assert cell[0].replace(" *", "") not in rows, cell[0]
            rows[cell[0].replace(" *", "")] = cell
    return rows


def follow(rows):
    needs, above, depth = {}, {}, {}
    todo = {k: (r[2].split(), r[3].split(), r[4].split()) for k, r in rows.items()}
    while todo:
        ready = [k for k, (_, rests, _) in todo.items() if all(r in needs for r in rests)]
        if not ready:
            break
        for k in ready:
            laws, rests, under = todo.pop(k)
            needs[k] = set(laws) | set(under) | set().union(*(needs[r] for r in rests))
            above[k] = set(rests) | set().union(*(above[r] for r in rests))
            depth[k] = 1 + max((depth[r] for r in rests), default=0)
    return needs, above, depth, sorted(todo)


rows = read(chain)
needs, above, depth, stuck = follow(rows)
names = lambda s: set(re.sub(r"\*|\.$", "", s).replace(" and ", ", ").split(", "))
carried = {k: sum(k in x for x in needs.values()) for k in sorted(set().union(*needs.values()))}
free = {k for k, x in needs.items() if not any(y.startswith("(") for y in x)}
leaf = {k for k in rows if not any(k in a for a in above.values())}
count = re.search(r"\*\*(\d+) rows, no circle, longest path (\d+)\. (\d+) need no condition\.\*\*", chain)
check("No circle, and the three numbers are right", not stuck and [int(x) for x in count.groups()] == [len(rows), max(depth.values()), len(free)], f"{len(rows)} rows, longest path {max(depth.values())}, {len(free)} without a condition")
said = {a: int(b) for a, b in re.findall(r"(0[a-i]|1[ab]|2[a-c]|\([EL]\)) (\d+)\b", re.search(r"\*\*Falls\.\*\* (.*)", chain)[1])}
table = {a: int(b) for a, b in re.findall(r"^\| (\([EL]\)) \|.*\| (\d+) \|$", chain, re.M)}
check("How many rows each clause and condition carries", said == carried and table == {k: carried[k] for k in ("(E)", "(L)")})
law = "\n".join(x for x in chain.splitlines() if x.startswith("> "))
clauses = re.findall(r"\*\((\d[a-i])\)\*", law)
check("The laws on the page have just the clauses that the rows use, and the score is their number and two", sorted(clauses) == sorted(k for k in carried if k[0] != "(") and f"**The score: {len(clauses)} clauses and 2 conditions, {len(clauses) + 2} in all.**" in chain and f"| **Sprint 7** | {len(clauses)} | (E) (L) | **{len(clauses) + 2}** |" in front, f"{len(clauses)} + 2")
strict = [(int(a) if a.isdigit() else 0, int(b)) for a, b in re.findall(r"^\| (?:what|that) [^|]*\| ([^|]+) \| (\d) \|$", chain, re.M)]
check("The strictest reader: the sum is right", 15 + sum(a for a, _ in strict) == 20 and len(clauses) + 2 + sum(b for _, b in strict) == 20 and "| **A strict reader** | **20** | **20** |" in chain and "For a strict reader it is 20, as before" in front and "adds one more" in chain, f"{len(strict)} lines")
check("The list of rows without a condition, and of those that nothing rests on", names(re.search(r"need no condition at all:\*\* (.*)", chain)[1]) == free and names(re.search(r"nothing else rests on:\*\* (.*)", chain)[1]) == leaf, f"{len(free)} and {len(leaf)}")
every = set(clauses)
check("Gravity and relativity need every clause, and so do the rows on space in two ways", all(every <= needs[k] for k in ("7b", "rel", "cone", "both", "pair", "first", "jitter")))
check("The beginning needs no condition", {"pasts", "ends"} <= free)
older = read((FOLDER[6] / "1_chain.md").read_text(encoding="utf-8"))
marked = {k for k in older if rows[k][0].endswith("*")}
same = [k for k in older if k not in marked and rows[k][1:] != older[k][1:]]
silent = [k for k in marked if rows[k][1:] == older[k][1:]]
check("Every old row is there. Those without a mark are as they were, and those with one are not", not same and not silent, f"{len(older)} rows, {len(marked)} marked")
new = [k for k in rows if k not in older]
told = {k for line in re.findall(r"^\| ([^|]*\*[^|]*) \| [^|]* \| [^|]* \|$", chain[chain.index("**What changed in the old rows**"):], re.M) for k in names(line)}
check("The table of changes names just the marked rows", told == marked, str(sorted(told ^ marked)) if told != marked else "")
kinds = {}
for k, r in rows.items():
    kinds.setdefault(re.split(r"[ ,]", r[5])[0], set()).add(k)
solid = {int(n): w for n, w in re.findall(r"^\| [^|]+ \| (\d+) \| ([^|]+) \|$", front[front.index("## How solid"):], re.M)}
check("The first page says how solid the rows are", len(kinds["Agda"]) == 3 and names(solid[3]) == kinds["Agda"] and names(solid[8]) == kinds["Theorem"] and f"| {len(kinds['Paper'])} | all others |" in front and len(kinds) == 3 and f"How solid the {len(rows)} results" in front)
check("And which of the new rows need no condition", names(re.search(r"Of the new rows only this one needs no condition: (.*)", front)[1]) == free & set(new) and names(re.search(r"\*\*Five new rows:\*\* (.*?)\. Of", front)[1]) == set(new), f"{len(new)} new rows")

place_of = {"still": ("2_dark_energy.md", "still"), "17": ("3_kept_numbers_and_matter.md", "values"), "faint": ("3_kept_numbers_and_matter.md", "faint"), "balance": ("3_kept_numbers_and_matter.md", "balance"), "quarter": ("4_one_top_speed_with_forces.md", "quarter"), "awake": ("5_inside_and_end_of_holes.md", "awake")}
wrong = {}
for k, (page, name) in place_of.items():
    after = text[page][text[page].index(f"> **Theorem ({name})"):]
    said_here = set(re.sub(r"\*", "", re.search(r"It rests on ([^.]*)\.", after)[1]).replace(" and ", ", ").split(", "))
    if said_here != set((rows[k][2] + " " + rows[k][3] + " " + rows[k][4]).split()):
        wrong[k] = said_here
check("What each new theorem rests on is the same on its page and in the chain", not wrong and set(place_of) == set(new) | {"17"}, str(wrong) if wrong else "")

print("--- 2. What the pages name")
sections = lambda page: set(re.findall(r"^## (\d+)\.", page, re.M))
where = {}
bad = []
for k, r in rows.items():
    last = None
    for s, p, q in re.findall(r"s(\d)/(\d+)((?: §\d+,?)*)", r[7]):
        hit = [f for f in FOLDER[int(s)].glob("*.md") if re.match(rf"0?{p}_", f.name)]
        have = sections(hit[0].read_text(encoding="utf-8")) if hit else set()
        if not hit or not set(re.findall(r"§(\d+)", q)) <= have:
            bad.append((k, f"s{s}/{p}{q}"))
check("Every proof is where the chain says", not bad, str(bad) if bad else f"{sum(len(re.findall(r's\d/', r[7])) for r in rows.values())} places")
check("Every new row has its proof in this folder", all("s7/" in rows[k][7] for k in new))
source = {f.stem: f.read_text(encoding="utf-8") for f in (AGDA / "Opus").glob("S*.agda")}
source |= {f.stem: f.read_text(encoding="utf-8") for f in AGDA.rglob("*.agda") if f.stem not in source}
has = lambda m, x: re.search(rf"^\s*{re.escape(x)}\s*:", source.get(m, ""), re.M)
full = [(m, x) for t in text.values() for m, xs in re.findall(r"`(\w+): ([a-z][^`]+)`", t) for x in xs.split(", ")]
check("Every lemma that the pages name is there", not [p for p in full if not has(*p)], str([p for p in full if not has(*p)]) if [p for p in full if not has(*p)] else f"{len(full)} names")
alone = {x for t in text.values() for x in re.findall(r"`([a-z]+(?:-[a-z]+)+)`", t)}
check("Lemmas that are named alone are in a module of ours", all(any(has(m, x) for m in source) for x in alone), ", ".join(sorted(alone)))
gone = []
for n, t in text.items():
    for folder, page, sec in re.findall(r"`(?:frozen_s(\d)/)?(\d+_\w+\.md)`(?:, section (\d+))?", t):
        f = FOLDER[int(folder or 7)] / page
        if not f.is_file() or (sec and sec not in sections(f.read_text(encoding="utf-8"))):
            gone.append((n, page, sec))
check("Every page and section that is named is there", not gone, str(gone) if gone else "")
scripts = {x for t in text.values() for x in re.findall(r"`(?:verification/probes_opus/)?(s\d_t\d+_\w+\.py)`", t)}
check("Every script that is named is there", all((PROBES / s).is_file() for s in scripts), f"{len(scripts)} scripts")
points = set(re.findall(r"^(\d+)\. \*\*", chain[chain.index("**What the words mean"):chain.index("## 2.")], re.M))
used = {p for t in text.values() for x in re.findall(r"section 1, points? ([\d, and]+)", t) for p in re.findall(r"\d+", x)}
check("Every point of section 1 that is named is there", used <= points, f"{len(points)} points, {', '.join(sorted(used))} are named")

print("--- 3. Numbers that several pages give")
under = {k: sum(k in a for a in above.values()) for k in rows}                       # how many rows rest on this one
dark, matter, holes, table6 = text["2_dark_energy.md"], text["3_kept_numbers_and_matter.md"], text["5_inside_and_end_of_holes.md"], text["6_predictions.md"]
check("How many rows rest on (E), on row 1, and lie under *pair* and 15", f"The {carried['(E)']} rows that rest on it" in table6 and f"the {carried['(E)']} rows that rest on it" in dark and f"Row *1*, and {under['1']} more. For the second half row *C*, and {under['C']} more" in table6 and f"One of the {len(above['pair'])} rows under *pair*" in table6 and f"one of the {len(above['15'])} rows under it" in dark, f"{carried['(E)']}, {under['1']}, {len(above['pair'])}, {len(above['15'])}")
lines = {x: len(re.findall(rf"^\| \*\*{x}\d+\*\* \|", table6, re.M)) for x in "AB"}
empty = len(re.findall(r"^\| \*\*.*\| [35–] \|$", table6[table6.index("## C."):], re.M))
number = {3: "Three", 9: "nine", 10: "ten", 11: "eleven"}
check("The first page counts the lines of the table right", f"a table with {sum(lines.values())} lines that can be tested, and {empty} where" in front and f"{number[lines['A']]} lines where we say more, {number[lines['B']]} that we share, {number[empty]} where we say nothing" in front, f"{lines}, C {empty}")
G, hbar, c = 6.6743e-11, 1.054571817e-34, 2.99792458e8
mp = math.sqrt(hbar * c / G)
least = lambda R: math.sqrt(2 * math.pi) * math.exp(-math.pi * (R / 2) ** 2)          # of a charge, with holes of radius R
e = math.sqrt(4 * math.pi / 137.036)
where = lambda q, spare=0.: 2 * math.sqrt((math.log(math.sqrt(2 * math.pi) / q) - spare) / math.pi)
pairs = {x: (f"{where(x * e) / math.sqrt(48):.1f} to {where(x * e) / math.sqrt(12):.1f}", f"{where(x * e):.1f}") for x in (1e-21, 1e-23, 1e-28, .8e-24)}
check("Faint: the radii on page 3 and in the table, by the careful and by the bold count", all(f"| {a} | {b} |" in matter for a, b in pairs.values()) and "already for holes of 8 Planck lengths" in table6 and "only at 1.2 to 2.3" in table6 and "for holes of 8.6 |" in table6, str(pairs))
check("And the least charge: 10^-34 with holes of 10, 10^-49 with 12", [round(math.log10(least(R))) for R in (10, 12)] == [-34, -49] and "10⁻³⁴ at 10 to 10⁻⁴⁹ at 12" in matter)
sun = math.pi * G * 1.98841e30 / c ** 3
check("Falling in: 15.5 millionths of a second, 0.15 thousandths, 1 minute, 28 hours", round(sun * 1e6, 1) == 15.5 and round(sun * 1e4, 2) == .15 and round(sun * 4.3e6 / 60) == 1 and round(sun * 6.5e9 / 3600) == 28 and all(x in holes for x in ("15.5 millionths", "0.15 thousandths", "| 1 minute |", "| 28 hours |")))
fit = [float(x) for x in re.search(r"history since redshift 30 \(row 15\)\*\* \| \*\*([\d.]+)\*\* \| \*\*([\d.]+)\*\*", dark).groups()] + [float(x) for x in re.search(r"^\| The usual fit \(.*?\) \| ([\d.]+) \| ([\d.]+)", dark, re.M).groups()]
missing = [float(x) for x in re.search(r"What is missing is ([\d.]+) and ([\d.]+)\.", dark).groups()]
check("Row 15 and the usual fit: the same numbers on page 2 and in the table, and the difference is right", abs(fit[2] - fit[0] - missing[0]) < .06 and abs(fit[3] - fit[1] - missing[1]) < .06 and f"the usual fit gains {fit[2]}, and what we allow {fit[0]}. With Union3 {fit[3]} and {fit[1]}" in table6, str(fit))
gone_by = 13.8e9 * 3.15576e7 / 1.02e12 ** 3                                          # for hot holes, from the review
check("Light holes: 10^8 g last 0.4 thousandths of a second, 10^10 g 7 minutes, and the last second begins at 10^9 g and 7000 to 9000 GeV", abs(gone_by * 1e15 / 4.1e-4 - 1) < .02 and round(gone_by * 1e21 / 60) == 7 and 1e9 < 1e3 * gone_by ** (-1 / 3) < 2e9 and 7000 < hbar * c ** 3 / (8 * math.pi * G * gone_by ** (-1 / 3)) / 1.602e-10 < 9000)

print("--- 4. The list, and the first page")
ledger = re.findall(r"^\| (\d+)(?: \(hope\))? \|.*\|([^|]*)\|$", text["withdrawn.md"], re.M)
check("The honesty list has no gap, and every line says who found it", [int(n) for n, _ in ledger] == list(range(1, len(ledger) + 1)) and all(re.search("Opus|Gemini|[Ff]resh reader", w) for _, w in ledger), f"{len(ledger)} lines")
check("The first page names all the others", set(re.findall(r"^\| `(\w+\.md)`", front, re.M)) == set(text) - {"0_what_sprint7_shows.md"})
stale = [(n, w) for n, t in text.items() for w in ("2026-12-24_s7_", "Not attacked yet", "not attacked yet") if w in t]
check("No page points to a working version", not stale, str(stale) if stale else f"{len(text)} pages")
heads = {n: t[:400] for n, t in text.items()}
check("Every page says how old it is", all(re.search(r"\*\*Sprint 7\. (First draft, turn|Second draft, turn|Third draft, turn|Fourth draft, turn|Fifth draft, turn|Sixth draft, turn|Seventh draft, turn|Eighth draft, turn|Ninth draft, turn|Tenth draft, turn|Eleventh draft, turn|Twelfth draft, turn|Thirteenth draft, turn|Frozen in turn) \d+\. Opus 5\.6\.\*\*", h) for h in heads.values()))

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
