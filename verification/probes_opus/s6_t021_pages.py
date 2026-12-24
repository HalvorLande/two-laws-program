"""Sprint 6, turn 21. Checks the pages of frozen_s6 against each other, and against what they name.

Part 1  The chain: no circle, and every number that is said about it.
Part 2  Every place, lemma, page, section and script that the pages name is there.
Part 3  Numbers on page 2, computed once more.
Part 4  The honesty list, and what the first page says of the others.

Run:  python -B -X utf8 -W error s6_t021_pages.py
"""
import math
import re
import sys

import numpy as np

from s3_pages import ROOT, first

PAGES = first("collab/from_opus/frozen_s6", "docs/toe_sprint6_2026_12/frozen_s6")
FOLDER = {n: first(f"collab/from_opus/frozen{'' if n == 1 else f'_s{n}'}", f"docs/toe_sprint{'' if n == 1 else n}_2026_12/frozen{'' if n == 1 else f'_s{n}'}") for n in range(1, 7)}
AGDA, PROBES = ROOT / "proofs/agda", ROOT / "verification/probes_opus"
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


text = {f.name: f.read_text(encoding="utf-8") for f in sorted(PAGES.glob("*.md"))}
chain, front = text["1_chain.md"], text["0_what_sprint6_shows.md"]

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
check("The laws on the page have just the clauses that the rows use, and the score is their number and two", sorted(clauses) == sorted(k for k in carried if k[0] != "(") and f"**The score: {len(clauses)} clauses and 2 conditions, {len(clauses) + 2} in all.**" in chain and f"| **Sprint 6** | {len(clauses)} | (E) (L) | **{len(clauses) + 2}** |" in front, f"{len(clauses)} + 2")
strict = [(int(a) if a.isdigit() else 0, int(b)) for a, b in re.findall(r"^\| (?:what|that) [^|]*\| ([^|]+) \| (\d) \|$", chain, re.M)]
check("The strictest reader: the sum is right", 15 + sum(a for a, _ in strict) == 20 and len(clauses) + 2 + sum(b for _, b in strict) == 20 and "| **A strict reader** | **20** | **20** |" in chain and "For a strict reader it is 20, as in Sprint 5" in front, f"{len(strict)} lines")
check("The list of rows without a condition, and of those that nothing rests on", names(re.search(r"need no condition at all:\*\* (.*)", chain)[1]) == free and names(re.search(r"nothing else rests on:\*\* (.*)", chain)[1]) == leaf, f"{len(free)} and {len(leaf)}")
every = set(clauses)
check("Gravity and relativity need every clause, and so do the rows on space in two ways", all(every <= needs[k] for k in ("7b", "rel", "cone", "both", "pair", "first", "jitter")))
check("The beginning needs no condition", {"pasts", "ends"} <= free)
older = read((FOLDER[5] / "1_chain.md").read_text(encoding="utf-8"))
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
check("The first page says how solid the rows are", len(kinds["Agda"]) == 3 and names(solid[3]) == kinds["Agda"] and names(solid[8]) == kinds["Theorem"] and len(kinds["Paper"]) == 57 and 57 in solid and names(solid[1]) == kinds["Estimate"] and f"How solid the {len(rows)} results" in front)
check("And which of the new rows need no condition", names(re.search(r"new rows need no condition: (.*)", front)[1]) == free & set(new) and f"{len(new)} new rows" in front, f"{len(new)} new rows")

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
check("Every new row has its proof in this folder", all("s6/" in rows[k][7] for k in new))
source = {f.stem: f.read_text(encoding="utf-8") for f in (AGDA / "Opus").glob("S*.agda")}
source |= {f.stem: f.read_text(encoding="utf-8") for f in AGDA.rglob("*.agda") if f.stem not in source}
has = lambda m, x: re.search(rf"^\s*{re.escape(x)}\s*:", source.get(m, ""), re.M)
full = [(m, x) for t in text.values() for m, xs in re.findall(r"`(\w+): ([a-z][^`]+)`", t) for x in xs.split(", ")]
check("Every lemma that the pages name is there", not [p for p in full if not has(*p)], str([p for p in full if not has(*p)]) if [p for p in full if not has(*p)] else f"{len(full)} names")
alone = {x for t in text.values() for x in re.findall(r"`([a-z]+(?:-[a-z]+)+)`", t)}
check("Lemmas that are named alone are in a module of Sprint 6", all(any(has(m, x) for m in source if m.startswith("S6_")) for x in alone), ", ".join(sorted(alone)))
gone = []
for n, t in text.items():
    for folder, page, sec in re.findall(r"`(?:frozen_s(\d)/)?(\d+_\w+\.md)`(?:, section (\d+))?", t):
        f = FOLDER[int(folder or 6)] / page
        if not f.is_file() or (sec and sec not in sections(f.read_text(encoding="utf-8"))):
            gone.append((n, page, sec))
check("Every page and section that is named is there", not gone, str(gone) if gone else "")
scripts = {x for t in text.values() for x in re.findall(r"`(?:verification/probes_opus/)?(s\d_t\d+_\w+\.py)`", t)}
check("Every script that is named is there", all((PROBES / s).is_file() for s in scripts), f"{len(scripts)} scripts")
points = set(re.findall(r"^(\d+)\. \*\*", chain[chain.index("**What the words mean"):chain.index("## 2.")], re.M))
used = {p for t in text.values() for x in re.findall(r"section 1, points? ([\d, and]+)", t) for p in re.findall(r"\d+", x)}
check("Every point of section 1 that is named is there", used <= points, f"{len(points)} points, {', '.join(sorted(used))} are named")

print("--- 3. Numbers on page 2")
G, hbar, c = 6.6743e-11, 1.054572e-34, 2.99792458e8
planck, heavy = math.sqrt(G * hbar / c ** 3), math.sqrt(hbar * c / G)
says = lambda *w: all(x in text["2_space_in_two_ways.md"] for x in w)
R = 1.6e26
tide = G * 1e-3 * 1 ** 2 / (c ** 2 * R ** 3)                                          # how much one gram over one metre stretches a piece of the edge
ripples = (tide * R / planck) ** 2
check("The square of the tide times the area of the edge is (m/mP)^2 (d/R)^4: for one gram over one metre 3 x 10^-96", abs(ripples / ((1e-3 / heavy) ** 2 / R ** 4) - 1) < 1e-9 and abs(ripples / 1e-96 - 3.2) < .1 and says("3 × 10⁻⁹⁶"), f"{ripples:.1g}")


def piece(strength, crossing, waves):
    """A small piece of a light sheet that is quiet at the end. Gives the change of its size and of its shape since the start."""
    steps, long = 4000, 10.
    dv, near, speed = long / steps, np.eye(2), np.zeros((2, 2))

    def pull(v):
        p, q = (waves[:, :2] * (np.exp(-2 * (v - waves[:, 2]) ** 2) * np.sin(waves[:, 3] * v))[:, None]).sum(0)
        return strength * (np.array([[p, q], [q, -p]]) + crossing * math.exp(-(v - 5) ** 2) * np.eye(2))    # tide, and what crosses

    for k in range(steps, 0, -1):
        speed = speed + dv / 2 * pull(k * dv) @ near
        near = near - dv * speed
        speed = speed + dv / 2 * pull((k - 1) * dv) @ near
    return abs(np.linalg.det(near) - 1), np.linalg.norm(near - np.trace(near) / 2 * np.eye(2))


rng = np.random.default_rng(0)
waves = np.column_stack([rng.normal(size=(4, 2)), rng.uniform(3, 7, 4), rng.uniform(.5, 2, 4)])
(big, shape), (small, shape2), (hit, _), (hit2, _) = [piece(e, x, waves) for x in (0, 1) for e in (1e-2, 1e-3)]
check("The tide changes the shape of a piece of the edge, and its size only at second order. What crosses changes the size at first order", abs(shape / shape2 / 10 - 1) < .02 and abs(big / small / 100 - 1) < .02 and abs(hit / hit2 / 10 - 1) < .1 and hit2 > 100 * small, f"size {big:.1g} and {small:.1g}, shape {shape:.1g} and {shape2:.1g}")
S = math.pi * R ** 2 / planck ** 2
check("The radius is unsharp by 0.28 Planck lengths, whatever it is", abs(math.sqrt(S) * planck ** 2 / (2 * math.pi * R) / planck - 1 / (2 * math.sqrt(math.pi))) < 1e-9 and says("0.28"))
turn = G * 1e-28 * 2.5 / hbar * (1 / 2e-4 + 1 / 7e-4 - 2 / 4.5e-4)
check("Two masses: 0.31 and 0.145", abs(turn - .314) < .002 and abs(math.log(1 + math.sin(turn / 2)) - .145) < .001 and says("0.31", "0.145"))
apart = lambda m, d: 8 * math.pi * m * d * c / hbar                                  # in Planck areas
check("How far space is open: 1.8 x 10^26 and 2.7 x 10^15 Planck areas", abs(apart(1e-14, 2.5e-4) / 1e26 - 1.8) < .05 and abs(apart(172e3 * 1.66054e-27, 133e-9) / 1e15 - 2.7) < .05 and says("1.8 × 10²⁶", "2.7 × 10¹⁵"))
openness = lambda e: S * (1 - e / S - (e / S) ** 2 / 2)                              # of the edge, when it has given away e in units of its warmth
h = S * 1e-4
bend = (openness(h) - 2 * openness(0) + openness(-h)) / h ** 2
check("The bend of the openness gives a bell curve whose spread^2 is the openness", abs(-1 / bend / S - 1) < 1e-4)


def together(u, v, y, mass):
    """How the energies along the light at two places vary together, for free matter without spin. On the sheet v = 0."""
    field = lambda s: math.exp(-mass * math.sqrt(s)) / s                               # falls off with the distance squared, s
    bent = (field(y * y - u * v + .02) - 2 * field(y * y - u * v + .01) + field(y * y - u * v)) / 1e-4
    return 2 * (v * v * bent) ** 2


check("On a light sheet the energies along the light at two places do not vary together. Off the sheet they do", all(together(u, 0., 1.3, m) == 0 and together(u, -.4, 1.3, m) > 1e-9 for u in (.1, 1., 7.) for m in (0., .7)))
check("A partner with n levels shows 0, 0.50, 0.87, 0.99", [round(math.cos(math.pi / (n + 1)), 2) for n in (1, 2, 5, 20)] == [0, .5, .87, .99] and says("0, 0.50, 0.87 and 0.99"))
wait = c * .1 ** 2 / G / 3.156e7
check("One kilogram over 0.1 m: 1.4 billion years", abs(wait / 1e9 - 1.42) < .02 and says("1.4 billion"))

print("--- 4. The list, and the first page")
ledger = re.findall(r"^\| (\d+)(?: \(hope\))? \|.*\|([^|]*)\|$", text["withdrawn.md"], re.M)
check("The honesty list has no gap, and every line says who found it", [int(n) for n, _ in ledger] == list(range(1, len(ledger) + 1)) and all(re.search("Opus|Gemini|[Ff]resh reader", w) for _, w in ledger), f"{len(ledger)} lines")
check("The first page names all the others", set(re.findall(r"^\| `(\w+\.md)`", front, re.M)) == set(text) - {"0_what_sprint6_shows.md"})
stale = [(n, w) for n, t in text.items() for w in ("2026-12-24_s6_", "Not attacked yet", "not attacked yet") if w in t]
check("No page points to a working version", not stale, str(stale) if stale else f"{len(text)} pages")
heads = {n: t[:400] for n, t in text.items()}
check("Every page says how old it is", all(re.search(r"\*\*Sprint 6\. (First draft, turn|Second draft, turn|Third draft, turn|Fourth draft, turn|Fifth draft, turn|Sixth draft, turn|Frozen in turn) \d+\. Opus 5\.6\.\*\*", h) for h in heads.values()))

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
