"""Sprint 5, turn 11. The chain of Sprint 4 with 0h and the new rows: every arrow is followed back to the laws.

Run:  python -B -X utf8 -W error s5_t011_chain.py [--fill]     (--fill prints the numbers for the page)
"""
import re
import sys

from s3_pages import ROOT, first

S4 = first("collab/from_opus/frozen_s4", "docs/toe_sprint4_2026_12/frozen_s4") / "1_chain.md"
S5 = first("collab/from_opus/frozen_s5", "docs/toe_sprint5_2026_12/frozen_s5") / "older/chain_turn11.md"
old_text, new_text = S4.read_text(encoding="utf-8"), S5.read_text(encoding="utf-8")
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def read(text):
    rows = {}
    for line in text.splitlines():
        c = [x.strip() for x in line.strip().strip("|").split("|")]
        if line.startswith("| ") and len(c) == 8 and c[0] != "Id":
            rows[c[0].replace(" *", "")] = c
    return rows


def follow(rows):
    """What each row needs in the end, what stands above it, and how long the longest way to it is."""
    needs, above, depth = {}, {}, {}
    todo = {k: (c[2].split(), c[3].split(), c[4].split()) for k, c in rows.items()}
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


def carry(needs):
    return {c: sum(c in v for v in needs.values()) for c in sorted(set().union(*needs.values()))}


def told(text, pattern):
    return {a: int(b) for a, b in re.findall(pattern, text)}


CLAUSE = r"\b(0[a-i]|1[ab]|2[a-c]) [a-z ]+\| (\d+)"
old, new = read(old_text), read(new_text)
n0, a0, d0, left0 = follow(old)
check("Sprint 4 stands as it was frozen: 40 rows, no circle, longest path 16, and the numbers of its own page", (len(old), left0, max(d0.values())) == (40, [], 16) and all(carry(n0)[k] == v for k, v in told(old_text, CLAUSE).items()))
changed = {"odds", "1"}                                                        # the only old rows with a new arrow
both = {**old, **new}
needs, above, depth, left = follow(both)
now = carry(needs)
if "--fill" in sys.argv:
    print(len(both), max(depth.values()), now)
    print("free:", [k for k in both if k in needs and not any(x.startswith("(") for x in needs[k])])
    print("ends:", sorted(needs["ends"]), "leaves:", [k for k in both if not any(k in v for v in above.values())])
count = re.search(r"\*\*(\d+) rows, no circle, longest path (\d+)\.\*\*", new_text)
check("With the new rows: no circle, and as many rows and as long a path as the page says", not left and set(old) & set(new) == changed and count and (len(both), max(depth.values())) == (int(count[1]), int(count[2])), f"{len(both)} rows, longest path {max(depth.values())}" + (f"; open: {left}" if left else ""))
check("13 clauses and 2 conditions are used, and nothing else", len(now) == 15 and {"(E)", "(L)", "0h"} <= set(now), " ".join(now))
said = told(new_text, CLAUSE) | {a: int(b) for a, b in re.findall(r"(\([EL]\)) \| (\d+)", new_text)}
check("The page gives the right number of rows that fall for each of the 15", said == now, str({k: (said.get(k), v) for k, v in now.items() if said.get(k) != v}) if said != now else ", ".join(f"{k} {v}" for k, v in now.items()))
free = sorted(k for k, v in needs.items() if not any(x.startswith("(") for x in v))
named = sorted(re.search(r"rows need no condition now:\*\* ([^.]*)\.", new_text)[1].replace(" and ", ", ").split(", "))
number = int(re.search(r"\*\*(\d+) rows need no condition now", new_text)[1])
check("The rows without conditions are the ones that the page names", named == free and number == len(free), f"{len(free)}: {', '.join(free)}")
check("The beginning rests on no condition. And 0h stands at the root: only the row whole is left without it", "ends" in free and "H" not in above["ends"] and [k for k in both if "0h" not in needs[k]] == ["whole"], f"ends needs {' '.join(sorted(needs['ends']))}")
check("No old row rests on a new one. The two with a new arrow have got clauses of the laws, and nothing else", all(not set(c[3].split()) & (set(new) - changed) for c in old.values()) and all(set(new[k][2].split()) - set(old[k][2].split()) == more and new[k][3:5] == old[k][3:5] for k, more in (("odds", {"0h"}), ("1", {"0h", "2a"}))))
AGDA = ROOT / "proofs/agda/Opus"
missing = [(m, x) for m, xs in re.findall(r"`(S\d_\w+): ([^`]+)`", new_text) for x in xs.split(", ") if not re.search(rf"^\s*{re.escape(x)}\s*:", (AGDA / f"{m}.agda").read_text(encoding="utf-8"), re.M)]
check("Every lemma that the page names is there", not missing, str(missing) if missing else "")
folder = next((f for f in (S5.parents[2], S5.parents[1]) if (f / "2026-12-23_s5_011_proof.md").is_file() or (f / "2026-12-23_s5_001_proof.md").is_file()), None)
lost = []
for k, c in new.items():
    for turn, parts in [] if folder is None else re.findall(r"turn (\d+) ((?:§\d+(?:, )?)+)", c[7]):
        page = (folder / f"2026-12-23_s5_{int(turn):03d}_proof.md").read_text(encoding="utf-8")
        lost += [(k, turn, p) for p in re.findall(r"§(\d+)", parts) if not re.search(rf"^## {p}\. ", page, re.M)]
    if "turn" not in c[7]:
        lost.append((k, c[7]))
check("Every new row names a proof" + (" that is there" if folder else ". (The working pages are not here, so only the names are looked at)"), not lost, str(lost) if lost else f"{len(new)} rows")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
