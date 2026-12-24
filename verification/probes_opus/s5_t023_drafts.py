"""Sprint 5, turns 23 to 29. The frozen pages: the arrows go back to the laws, every row has a proof that can be found, every count
is right, every name exists, and nothing that was withdrawn is still claimed.

Run:  python -B -X utf8 -W error s5_t023_drafts.py
"""
import re
import sys

from s3_pages import ROOT, SPRINT1, SPRINT2, SPRINT3, first

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


FOLDERS = {"s1": SPRINT1, "s2": SPRINT2, "s3": SPRINT3, "s4": first("collab/from_opus/frozen_s4", "docs/toe_sprint4_2026_12/frozen_s4"),
           "s5": first("collab/from_opus/frozen_s5", "docs/toe_sprint5_2026_12/frozen_s5")}
WORK = first("collab/from_opus", "docs/toe_sprint5_2026_12")
pages = {f.name: f.read_text(encoding="utf-8") for f in sorted(FOLDERS["s5"].glob("*.md"))}
chain = pages["1_chain.md"]


def read(text):
    rows = {}
    for line in text.splitlines():
        c = [x.strip() for x in line.strip().strip("|").split("|")]
        if line.startswith("| ") and len(c) == 8 and c[0] != "Id":
            rows[c[0].replace(" *", "")] = c
    return rows


rows, old = read(chain), read((FOLDERS["s4"] / "1_chain.md").read_text(encoding="utf-8"))
needs, above, depth, todo = {}, {}, {}, dict(rows)
while todo:
    ready = [k for k, c in todo.items() if all(r in needs for r in c[3].split())]
    if not ready:
        break
    for k in ready:
        c = todo.pop(k)
        rests = c[3].split()
        needs[k] = set(c[2].split()) | set(c[4].split()) | set().union(*(needs[r] for r in rests))
        above[k] = set(rests) | set().union(*(above[r] for r in rests))
        depth[k] = 1 + max((depth[r] for r in rests), default=0)
stands = {c: sum(c in v for v in needs.values()) for c in sorted(set().union(*needs.values()))}
said = {a: int(b) for a, b in re.findall(r"\b(0[a-i]|1[ab]|2[a-c]) [a-z ]+\| (\d+)", chain)} | {a: int(b) for a, b in re.findall(r"^\| (\([EL]\)) \|.*\| (\d+) \|$", chain, re.M)}
check("The chain: 55 rows, no circle, longest path 16, 13 clauses and 2 conditions, and the page gives the right number for each of the 15", (len(rows), len(todo), max(depth.values()), len(stands)) == (55, 0, 16, 15) and said == stands and "**55 rows, no circle, longest path 16.**" in chain, str({k: (said.get(k), v) for k, v in stands.items() if said.get(k) != v}) if said != stands else "")
law = " ".join(re.findall(r"^> (.*)$", chain, re.M)[:5])
codes = re.findall(r"\*\((\d[a-i])\)\*", law)
zero = law.split("**Law 1")[0]
check("The laws as they are written name the same 13 clauses, eight of them in the six sentences of Law 0", sorted(codes) == sorted(x for x in stands if x[0] != "(") and len(set(codes)) == 13 and len(re.findall(r"\.(?: |$)", zero.split("**", 2)[2].strip())) == 6 and sum(c[0] == "0" for c in codes) == 8)
new = [k for k in rows if k not in old]
differ = {k: sorted(set().union(*(set(a.split()) ^ set(b.split()) for a, b in zip(old[k][2:5], rows[k][2:5])))) for k in old}
differ = {k: v for k, v in differ.items() if v}
check("All 40 old rows are there. Three have a new arrow, and it comes from the laws or is (E)", set(old) <= set(rows) and len(new) == 15 and differ == {"odds": ["0h"], "1": ["0h", "2a", "2b"], "D": ["(E)"]}, str(differ))
check("The other old rows say the same as in Sprint 4", all(rows[k][1] == old[k][1] for k in old) and {k for k in old if rows[k][6] != old[k][6]} == {"odds", "1", "D", "dark", "kept", "18a", "18b"} and {k for k, c in ((c[0], c) for c in read(chain).values()) if "*" in k} == {k + " *" for k in ("odds", "1", "D", "dark", "kept", "18a", "18b")})
check("No old row rests on a new one", not any(set(rows[k][3].split()) & set(new) for k in old))
work = read((FOLDERS["s5"] / "older/chain_turn11.md").read_text(encoding="utf-8"))
moved = {k: sorted(set().union(*(set(a.split()) ^ set(b.split()) for a, b in zip(work[k][2:5], rows[k][2:5])))) for k in new}
moved = {k: v for k, v in moved.items() if v}
check("The new rows have the arrows that were attacked in turns 12 to 22, but for five that were mended in turns 31 to 37", moved == {"pasts": ["0a", "1a"], "order": ["0a"], "arrow": ["0e", "order"], "next": ["0e"], "pace": ["dark"]}, str(moved))
check("And they say the same, but for eleven, which say less since turns 22 to 43", {k for k in new if rows[k][1] != work[k][1]} == {"pasts", "sharp", "ends", "down", "next", "whole", "order", "arrow", "hot", "tilt", "fill"})
told = lambda start: sorted(re.search(re.escape(start) + r" ([^.]*)\.", chain)[1].replace(" and ", ", ").split(", "))
free = sorted(k for k, v in needs.items() if not any(x.startswith("(") for x in v))
leaf = sorted(k for k in rows if not any(k in v for v in above.values()))
check("The rows without conditions and the rows that nothing rests on are the ones that the page names", told("**20 results need no condition at all:**") == free and len(free) == 20 and told("**Results that nothing else rests on:**") == leaf)
check("Ends rests on all clauses but 0f and 1b, and on neither condition", {x for x in stands} - needs["ends"] == {"0f", "1b", "(E)", "(L)"})

lost, waiting = [], []
for key, c in rows.items():
    last = None
    for ref in (r.strip() for r in c[7].split(",")):
        if ref == "Agda":
            lost += [] if "Agda" in c[5] else [(key, ref)]
            continue
        m = re.fullmatch(r"(?:(?:(s[1-5])/(\d+)|turn (\d+)) ?)?(?:§(\d+))?", ref)
        if m and m[1]:
            hit = list(FOLDERS[m[1]].glob(f"{m[2]}_*.md"))
            last = hit[0].read_text(encoding="utf-8") if len(hit) == 1 else None
        elif m and m[3]:
            hit = WORK / f"2026-12-23_s5_{int(m[3]):03d}_proof.md"
            last = hit.read_text(encoding="utf-8") if hit.is_file() else None
            waiting.append(key)
        if not m or last is None or (m[4] and not re.search(rf"^## {m[4]}\. ", last, re.M)):
            lost.append((key, ref))
check("Every row names a proof, and the page and the section are there", not lost and all(c[7] for c in rows.values()), f"{len(rows)} rows; not yet on a page: {', '.join(waiting)}" if not lost else str(lost))
home = {"odds": ("2", "odds"), "sharp": ("2", "sharp"), "whole": ("3", "whole"), "pasts": ("3", "pasts"), "throat": ("3", "throat"), "order": ("4", "order"), "price": ("4", "price"), "ends": ("4", "ends"), "arrow": ("5", "arrow")} | {k: ("6", k) for k in ("shrink", "next", "down", "hot", "fill", "pace", "tilt")}
off = []
for key, (number, name) in home.items():
    text = next(t for n, t in pages.items() if n.startswith(number + "_"))
    part = re.search(rf"\*\*Theorem \({name}\)\.\*\*.*?(?=\n## |\Z)", text, re.S)
    if not part:
        off.append((key, "no theorem"))
        continue
    base = re.search(r"It rests on ([^.]*)", part[0].replace("page 4", ""))
    names = set(re.findall(r"\b(?:0[a-i]|1[ab]|2[a-c])\b", base[1])) if base else set()
    rests = {r for r in rows[key][3].split() if re.search(rf"(?<!\w){re.escape(r)}(?!\w)", base[1])} if base else set()
    if (names != set(rows[key][2].split()) or rests != set(rows[key][3].split())):
        off.append((key, sorted(names ^ set(rows[key][2].split())), sorted(rests ^ set(rows[key][3].split()))))
    if {x for x in ("(E)", "(L)") if x in base[1]} != set(rows[key][4].split()):
        off.append((key, "conditions"))
check("What each proof on pages 2 to 6 says it rests on is what its row in the chain says", not off, str(off) if off else f"{len(home)} theorems")

AGDA = ROOT / "proofs/agda/Opus"
modules = {f.stem: f.read_text(encoding="utf-8") for f in (ROOT / "proofs/agda").rglob("*.agda")}
bad, names = [], 0
for name, text in pages.items():
    for module, listed in re.findall(r"`(\w+): ([^`]+)`", text):
        for x in (x.strip() for x in listed.split(",")):
            names += 1
            if module not in modules or not re.search(rf"^\s*{re.escape(x)}\s*:", modules[module], re.M):
                bad.append((name, module, x))
    for x in re.findall(r"`(s\d_t\d+_\w+\.py)`", text) + [y.split("/")[-1] for y in re.findall(r"`(verification/probes_opus/\w+\.py)`", text)]:
        names += 1
        if not (ROOT / "verification/probes_opus" / x).is_file():
            bad.append((name, x))
    for x in re.findall(r"`(\w+)\.agda`", text):
        names += 1
        if x not in modules:
            bad.append((name, x))
    for folder, x, part in re.findall(r"`(?:frozen_(s[234])/)?(\w+\.md)`(?:, section (\d+))?", text):
        names += 1
        f = FOLDERS[folder or "s5"] / x
        if not f.is_file() or (part and not re.search(rf"^## {part}\. ", f.read_text(encoding="utf-8"), re.M)):
            bad.append((name, folder, x, part))
check("Every lemma, script, page and section that the drafts name is there", names > 90 and not bad, f"{names} names" + (f"; not found: {bad}" if bad else ""))

RETIRED = {"has one source": (), "the same number": (), "nine clauses": (), "what does not touch shares nothing": ("used to say", "It said", r"Was|Not there|\*What does not", "empty space", "Empty space", "now"), "odds better than one half": ("began",), "counts once": ("It does not",),
           "Two alike can": (), "three things are missing": (), "10⁸⁸ rooms": (), "one yes or no, made by a pair": (), "makes one more bit open": (), "one way in 10": (), "nearer to sure": ("Until turn 25",), "no part of its life": (), "true trace has an end": (), "trace** has an end": (), "ends of time": (), "every viewpoint has an end": (), "goes for the last room as well": (), "perfect order": ("for itself",), "same clause": ("Both said too much",), "no earlier and later": (), "beginning was not special": (), "almost always goes down": ("Both said too much",), "whole has no beginning": (), "are one arrow, and it": (), "not met before": (), "for the first time": (), "end of a small empty room": (), "came in open": (), "5 × 10¹²¹": (), "ask for the same thing": (), "factor of about e²": (), "obey all 15": (), "Sprint 3 shows it": (), "about 3 and 9000": (), "nothing in the clauses makes": (), "eternal empty room": (), "film looks the same": (), "worth no more than chance": (), "unless it stops growing": (), "and for the beginning.*": (), "the laws allow worlds": (), "at every moment is not allowed": (), "all twelve clauses of Sprint 4 hold": (), "Heat follows": (), "nobody has to put a direction": (), "The order we live on is": (), "hot from the start": (), ", 0h asks for no more": (), "1/(3√": (), "2 × 10⁻⁶²": (), "of all time, each kind": (), "has a past of its own elsewhere": (), "all 13 clauses hold": (), "there is no largest room": ()}
slips = [(n, p) for n, t in pages.items() if n != "withdrawn.md" for p, allowed in RETIRED.items() for line in t.splitlines() if p.lower() in line.lower() and not any(re.search(a, line) for a in allowed)]
check("Nothing that was withdrawn is still claimed", not slips, str(slips) if slips else f"{len(RETIRED)} phrases, {len(pages)} pages")
check("Every page says that no outside physicist has checked it, and that it is a draft or frozen", all(re.search(r"[Nn]o outside physicist has checked", t) and re.search(r"DRAFT|Frozen", t[:400]) for n, t in pages.items() if n != "withdrawn.md") and "DRAFT" in pages["withdrawn.md"][:200] or "Frozen" in pages["withdrawn.md"][:200])
front = pages["0_what_sprint5_shows.md"]
check("The score stands beside that of Sprint 4, on both first pages", all(re.search(p, front) for p in (r"\| \*\*Sprint 5\*\* \| 13 \| \(E\) \(L\) \| \*\*15\*\* \|", r"Sprint 4, as we said\*{0,2} \| 12 \| \(E\) \(L\) \| 14 \|", r"\*\*14\*\*, \*\*16\*\* and \*\*17\*\*")) and all(re.search(p, chain) for p in (r"13 clauses and 2 conditions, 15 in all", r"Sprint 4 said 14", r"\*\*14\*\*", r"\*\*16\*\*", r"\*\*17\*\*")))
kinds = {"The logic": "Agda", "Rests on": "Theorem", "Our own": "Paper", "Estimate": "Estimate"}
solid = {kinds[a]: (int(k), sorted(w.split(", "))) for a, k, w in re.findall(r"^\| (The logic|Rests on|Our own|Estimate)[^|]*\| (\d+) \| ([^|]+) \|$", front, re.M)}
count = {kind: sorted(k for k, c in rows.items() if re.match(kind, c[5])) for kind in kinds.values()}
check("The first page counts the kinds of proof as the chain does", all(solid.get(k) == (len(v), v) for k, v in count.items()) and sum(map(len, count.values())) == 55, ", ".join(f"{k} {len(v)}" for k, v in count.items()))
check("The first page counts right: 54 of 55 rows need 0h, and ten of the 15 new rows need no condition", "54 of 55 rows need it" in front and stands["0h"] == 54 and "Ten of them need no condition" in front and len(set(new) & set(free)) == 10)
listed = set(re.findall(r"^\| `(\w+\.md)` \|", front, re.M))
check("The first page lists all other pages", listed == set(pages) - {"0_what_sprint5_shows.md"}, f"{len(listed)} pages")
ledger = WORK / "2026-12-23_s5_withdrawn.md"
ledger = (ledger if ledger.is_file() else FOLDERS["s5"] / "withdrawn.md").read_text(encoding="utf-8")      # the working ledger may be gone
check("The ledger page is the working ledger", [x for x in ledger.splitlines() if x.startswith("| ")] == [x for x in pages["withdrawn.md"].splitlines() if x.startswith("| ")], f"{sum(x.startswith('| ') for x in ledger.splitlines()) - 1} entries")
long = [(n, len(s.split())) for n, t in pages.items() if n != "withdrawn.md" for s in re.split(r"(?<=[.?!:])\s+|\n", re.sub(r"^\|.*$|^#.*$|^- (?:[A-Z]\. ).*$", "", t, flags=re.M)) if len(s.split()) > 45 and "*(0" not in s and "**20 results" not in s and "nothing else rests" not in s]
check("No sentence is longer than 45 words, but for the laws and two lists", not long, str(long) if long else "")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
