"""Sprint 8, turn 5. Checks the pages of frozen_s8 against each other, and against what they name.

Part 1  The chain: no circle, and every number that is said about it.
Part 2  Every place, lemma, page, section and script that the pages name is there.
Part 3  Numbers that several pages give, computed once more.
Part 4  The honesty list, and what the first page says of the others.

Run:  python -B -X utf8 -W error s8_t005_pages.py
"""
import math
import re
import sys

from s3_pages import ROOT, first

PAGES = first("collab/from_opus/frozen_s8", "docs/toe_sprint8_2026_12/frozen_s8")
FOLDER = {n: first(f"collab/from_opus/frozen{'' if n == 1 else f'_s{n}'}", f"docs/toe_sprint{'' if n == 1 else n}_2026_12/frozen{'' if n == 1 else f'_s{n}'}") for n in range(1, 9)}
AGDA, PROBES = ROOT / "proofs/agda", ROOT / "verification/probes_opus"
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


text = {f.name: f.read_text(encoding="utf-8") for f in sorted(PAGES.glob("*.md"))}
chain, front = text["1_chain.md"], text["0_what_sprint8_shows.md"]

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
check("The laws on the page have just the clauses that the rows use, and the score is their number and two", sorted(clauses) == sorted(k for k in carried if k[0] != "(") and f"**The score: {len(clauses)} clauses and 2 conditions, {len(clauses) + 2} in all.**" in chain and f"| **Sprint 8** | {len(clauses)} | (E) (L) | **{len(clauses) + 2}** |" in front, f"{len(clauses)} + 2")
strict = [(int(a) if a.isdigit() else 0, int(b)) for a, b in re.findall(r"^\| (?:what|that) [^|]*\| ([^|]+) \| (\d) \|$", chain, re.M)]
check("The strictest reader: the sum is right", 15 + sum(a for a, _ in strict) == 20 and len(clauses) + 2 + sum(b for _, b in strict) == 20 and "| **A strict reader** | **20** | **20** |" in chain and "For a strict reader it is 20, as before" in front and "adds one more" in chain, f"{len(strict)} lines")
check("The list of rows without a condition, and of those that nothing rests on", names(re.search(r"need no condition at all:\*\* (.*)", chain)[1]) == free and names(re.search(r"nothing else rests on:\*\* (.*)", chain)[1]) == leaf, f"{len(free)} and {len(leaf)}")
every = set(clauses)
check("Gravity and relativity need every clause, and so do the rows on space in two ways", all(every <= needs[k] for k in ("7b", "rel", "cone", "both", "pair", "first", "jitter")))
check("The beginning needs no condition", {"pasts", "ends"} <= free)
older = read((FOLDER[7] / "1_chain.md").read_text(encoding="utf-8"))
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
check("And which of the new rows need no condition", names(re.search(r"Of the new rows only these need no condition: (.*)", front)[1]) == free & set(new) and names(re.search(r"\*\*Five new rows:\*\* (.*?)\. Of", front)[1]) == set(new), f"{len(new)} new rows")

place_of = {"even": ("2_pairs_links_and_smallest_sets.md", "even"), "balance": ("2_pairs_links_and_smallest_sets.md", "balance"), "force": ("3_why_forces.md", "force"), "form": ("3_why_forces.md", "form"), "magnets": ("3_why_forces.md", "magnets"), "sides": ("3_why_forces.md", "sides")}
wrong = {}
for k, (page, name) in place_of.items():
    after = text[page][text[page].index(f"> **Theorem ({name})"):]
    said_here = set(re.sub(r"\*", "", re.search(r"It rests on ([^.]*)\.", after)[1]).replace(" and ", ", ").split(", "))
    if said_here != set((rows[k][2] + " " + rows[k][3] + " " + rows[k][4]).split()):
        wrong[k] = said_here
check("What each new theorem rests on is the same on its page and in the chain", not wrong and set(place_of) == set(new) | marked, str(wrong) if wrong else "")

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
check("Every new row has its proof in this folder", all("s8/" in rows[k][7] for k in new))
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
        f = FOLDER[int(folder or 8)] / page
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
table4, before = text["4_predictions.md"], (FOLDER[7] / "6_predictions.md").read_text(encoding="utf-8")
check("How many rows rest on (E), on row 1, on C and on 16, and lie under *pair*", f"The {carried['(E)']} rows that rest on it" in table4 and f"Row *1*, and {under['1']} more. For the second half row *C*, and {under['C']} more" in table4 and f"One of the {len(above['pair'])} rows under *pair*" in table4 and f"Row 16, and {under['16']} more" in table4, f"{carried['(E)']}, {under['1']}, {under['C']}, {under['16']}, {len(above['pair'])}")
plain = lambda t: re.sub(r"The \d+ rows that rest|and \d+ more|frozen_s7/|of the \d+ rows", "", t)
part = lambda t, a, b: plain(t[t.index(a):t.index(b)])
check("Parts A and B are those of Sprint 7, but for these numbers", part(table4, "## A.", "## C.") == part(before, "## A.", "## C."))
lines = {x: len(re.findall(rf"^\| \*\*{x}\d+\*\* \|", table4, re.M)) for x in "AB"}
rows_c = lambda t: re.findall(r"^\| (\*\*.*?\*\*) \|", t[t.index("## C."):t.index("## What stood")], re.M)
fresh = [x for x in rows_c(table4) if x not in rows_c(before)]
left = [x for x in rows_c(before) if x not in rows_c(table4)]
number = {1: "one", 4: "four", 5: "five"}
check("The first page counts the lines of the table right", f"The table has the same {sum(lines.values())} lines that can be tested. It says in {number[len(fresh)]} more lines why we say nothing, in place of {number[len(left)]}" in front and f"with {number[len(fresh) - len(left)]} more lines in part C" in table4, f"{lines}, C {len(rows_c(table4))}")
sets, forces = text["2_pairs_links_and_smallest_sets.md"], text["3_why_forces.md"]
ways = [(t + 1) * (t + 2) * (2 * t + 3) // 6 for t in (1, 2, 3, 4, 6, 9)]
check("Ways of a link with two partners, up to a given level", ways == [5, 14, 30, 55, 140, 385] and "5, 14, 30 or 55 for a top level of 1, 2, 3 or 4" in sets and all(f"| {t} | {w} |" in sets for t, w in ((3, 30), (4, 55), (6, 140), (9, 385))))
lift = [round(2 / 3 * t * (t + 1) * (2 * t + 1)) for t in (.5, 1, 1.5, 2, 2.5)]
check("Lifted levels: 1 for a pair, then 4, 10, 20, 35", lift == [1, 4, 10, 20, 35] and "1 for a pair, and 4, 10, 20, 35 for weak spin 1, 3/2, 2, 5/2" in sets)
check("The lightest hole with one magnetic charge, and what one costs on a grid", round(1 / (2 * math.sqrt(1 / 137.036)), 1) == 5.9 and "weighs 5.9 Planck masses" in forces and round(4.6 / (4 * math.pi / 137.036), -1) == 50 and "some 50 for electricity" in forces)

sentence = lambda n: re.search(rf"^{n}\. \*\*.*", front[front.index("**The answer in seven sentences:**"):], re.M)[0]
box = lambda page, name: re.search(rf"> \*\*Theorem \({name}\)[^*]*\*\*.*", text[page])[0]
part_c = table4[table4.index("## C."):]
same = {"force": (["values", "spin", "strings"], [sentence(1), box("3_why_forces.md", "force"), rows["force"][1], part_c]),
        "sides": (["because of|allow none|allows none", "carr(?:y|ies|ied) no load"], [sentence(3), box("3_why_forces.md", "sides"), rows["sides"][1], part_c])}
missing = [(k, w, i) for k, (words, places) in same.items() for w in words for i, t in enumerate(places) if not re.search(w, t)]
check("The main conditions of *force* and *sides* stand on the first page, in the box, in the row and in the table alike", not missing, str(missing) if missing else "")

two, three = "2_pairs_links_and_smallest_sets.md", "3_why_forces.md"
once = "holds? one thing or none"
premises = {"balance": (box(two, "balance"), [once, "short against that of any sea", "held still"]),
            "even": (box(two, "even"), [once, "sits? at places"]),
            "sides": (box(three, "sides"), [once, "relativity", "antimatter", "compact", "grows? out of no turn", "feels? a force", "made of these (?:things )?alone", "without its mirror image"]),
            "form": (box(three, "form"), ["compact", "antimatter", "acts on"]),
            "magnets": (box(three, "magnets"), ["like electricity", "whole levels", "Dirac"]),
            "force": (box(three, "force"), ["centre of mass", "strings", "more values", "until a large hole has shrunk", "no end inside the room"])}
whole_row = lambda name: " ".join(rows[name])
missing = [(n, w) for n, (b, words) in premises.items() for w in words if not (re.search(w, b) and re.search(w, whole_row(n)))]
check("Each box of this sprint names the same conditions as its row", not missing, str(missing) if missing else f"{sum(len(w) for _, w in premises.values())} conditions in {len(premises)} boxes")

print("--- 4. The list, and the first page")
ledger = re.findall(r"^\| (\d+)(?: \(hope\))? \|.*\|([^|]*)\|$", text["withdrawn.md"], re.M)
check("The honesty list has no gap, and every line says who found it", [int(n) for n, _ in ledger] == list(range(1, len(ledger) + 1)) and all(re.search("Opus|Gemini|[Ff]resh reader", w) for _, w in ledger), f"{len(ledger)} lines")
check("The first page names all the others", set(re.findall(r"^\| `(\w+\.md)`", front, re.M)) == set(text) - {"0_what_sprint8_shows.md"})
stale = [(n, w) for n, t in text.items() for w in ("2026-12-24_s8_", "draft_s8", "Not attacked yet", "not attacked yet") if w in t]
check("No page points to a working version", not stale, str(stale) if stale else f"{len(text)} pages")
heads = {n: t[:400] for n, t in text.items()}
check("Every page says how old it is", all(re.search(r"\*\*Sprint 8\. (First draft, turn|Second draft, turn|Third draft, turn|Fourth draft, turn|Fifth draft, turn|Sixth draft, turn|Seventh draft, turn|Eighth draft, turn|Ninth draft, turn|Tenth draft, turn|Eleventh draft, turn|Twelfth draft, turn|Thirteenth draft, turn|Frozen in turn) \d+\. Opus 5\.6\.\*\*", h) for h in heads.values()))

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
