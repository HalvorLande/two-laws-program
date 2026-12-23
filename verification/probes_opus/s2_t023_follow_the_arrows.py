"""Sprint 2, turn 23. Follow every arrow of the chain back to the three laws.

The chain is read from the document itself, so that the document cannot say one thing
and this script another.

Part 1  The document: every arrow complete, no circles, nothing loose.
Part 2  Where the old premises went, and what falls with each clause.
Part 3  The sources: every named proof exists.
Part 4  The new arrow 7b: at one place the first-order equation is the full one.

Run:  python -B -X utf8 -W error s2_t023_follow_the_arrows.py [seed] [path of the chain]
"""
import re
import sys
from pathlib import Path

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 23
rng = np.random.default_rng(SEED)
ROOT = Path(__file__).resolve().parents[2]
CHAIN = Path(sys.argv[2]) if len(sys.argv) > 2 else ROOT / "collab/from_opus/2026-12-23_s2_023_chain.md"
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


text = CHAIN.read_text(encoding="utf-8")
part = {int(m[1]): m[2] for m in re.finditer(r"^## (\d)\. .*?\n(.*?)(?=^## |\Z)", text, re.S | re.M)}


def rows(section):
    out = [[c.strip() for c in line.strip().strip("|").split("|")] for line in part[section].splitlines() if line.startswith("|")]
    return [r for r in out[1:] if not set("".join(r)) <= set("-")]


laws = re.findall(r"\*\((\d[a-z])\)\*", part[1].split("**\"Preferred\"")[0])
conditions = {r[0]: r[1:] for r in rows(2)}
chain = {r[0]: dict(result=r[1], laws=r[2].split(), on=r[3].split(), under=r[4].split(), status=r[5], weak=r[6]) for r in rows(3)}

print("--- 1. The arrows")
check("Every clause has its own code", len(laws) == len(set(laws)) == 15, f"{len(laws)} clauses")
complete = [k for k, v in chain.items() if not (v["result"] and v["status"] and len(v["weak"]) > 10 and (v["laws"] or v["on"]))]
check("Every arrow has a result, a source, a status and a weakest point", not complete and len(chain) == len(rows(3)), f"{len(chain)} arrows")
seen, late = set(), []
for k, v in chain.items():
    late += [(k, r) for r in v["on"] if r not in seen]
    seen.add(k)
check("No circles: every arrow rests only on what stands above it", not late, str(late) if late else "")
unknown = [(k, c) for k, v in chain.items() for c in v["laws"] if c not in laws] + [(k, c) for k, v in chain.items() for c in v["under"] if c not in conditions]
used = {c for v in chain.values() for c in v["laws"] + v["under"]}
idle = [c for c in [*laws, *conditions] if c not in used]
check("Nothing undeclared is used", not unknown, str(unknown) if unknown else "")
check("Nothing declared is idle", not idle, str(idle) if idle else "")


def roots(k):
    out = set(chain[k]["laws"]) | set(chain[k]["under"])
    for r in chain[k]["on"]:
        out |= roots(r)
    return out


base = {k: roots(k) for k in chain}
check("Every result goes back to at least one clause of the laws", all(any(c in laws for c in b) for b in base.values()))
words = "area energy metric hilbert complex light gravity einstein entropy quantum speed dimension mass temperature spin wave particle field probability".split()
law_text = " ".join(line for line in part[1].splitlines() if line.startswith(">")).lower()
found = [w for w in words if re.search(rf"\b{w}", law_text)]
check("The laws use no word from physics", not found, str(found) if found else f"{len(words)} words looked for")

print("--- 2. What carries what")
old = {r[0]: r[1].split() for r in rows(4)}
check("Each premise of Sprint 1, and the three dimensions, is now a result", set(old) == {"Q", "N", "C1", "C2", "V1", "V2", "V3", "Three dimensions"} and all(x in chain for v in old.values() for x in v))
for name, ids in old.items():
    b = set().union(*(base[i] for i in ids))
    print(f"         {name:17s} {' '.join(ids):10s} laws: {' '.join(sorted(b & set(laws)))}   conditions: {' '.join(sorted(b - set(laws))) or 'none'}")
free = [k for k in chain if not base[k] - set(laws)]
print(f"         without any condition: {' '.join(free)}")
falls = {c: [k for k in chain if c in base[k]] for c in [*laws, *conditions]}
print("         falls with each clause:    " + ", ".join(f"{c} {len(falls[c])}" for c in laws))
print("         falls with each condition: " + ", ".join(f"{c} {len(falls[c])}" for c in conditions))
said = {}
for r in rows(5):
    for name, n in zip(r[::2], r[1::2]):
        said[name.split()[0]] = n
check("The numbers for the conditions in section 2 are right", all(v[2] == str(len(falls[c])) for c, v in conditions.items()))
check("The numbers in section 5 are right", said == {c: str(len(falls[c])) for c in laws})
total = re.search(r"which of the (\d+) results fall", part[5])
check("So is the number of results", total and int(total[1]) == len(chain))
claim = re.search(r"\*\*(\w+) results need no condition at all:\*\* (.*?)\.", part[5])
listed = re.split(r", | and ", claim[2]) if claim else []
check("So is the list of results that need no condition", listed == free and claim[1] == "Ten" and len(free) == 10)
gravity = ["G", "5", "7", "7b", "8", "11"]
common = set.intersection(*(base[g] for g in gravity)) & set(laws)
check("Gravity and relativity need every clause but one", "need every clause except 0h" in part[5] and common == set(laws) - {"0h"})
most = sorted(conditions, key=lambda c: -len(falls[c]))
check("(E) and (L) carry most of all conditions", f"is (E),** together with (L): {len(falls['(E)'])} of {len(chain)} each" in part[5]
      and set(most[:2]) == {"(E)", "(L)"} and len(falls[most[1]]) == len(falls[most[0]]) > len(falls[most[2]]))
direct = [k for k, v in chain.items() if "2a" in v["laws"]]
check("'Nothing is preferred' is used directly by ten arrows", len(direct) == 10 and "Ten arrows use" in part[7])

print("--- 3. The sources")
missing, count = [], 0
for k, v in chain.items():
    for module, lemmas in re.findall(r"`(\w+): ([^`]*)`", v["status"]):
        f = ROOT / f"proofs/agda/Opus/{module}.agda"
        body = f.read_text(encoding="utf-8") if f.exists() else ""
        for lemma in lemmas.split(", "):
            count += 1
            if not re.search(rf"^\s*{re.escape(lemma)} :", body, re.M) or "--safe --without-K" not in body or re.search(r"^\s*postulate", body, re.M):
                missing.append(f"{module}: {lemma}")
check("Every lemma named in the table is there, in a strict file without postulates", not missing and count >= 23, str(missing) if missing else f"{count} lemmas")
loose = [k for k, v in chain.items() if "Agda" in v["status"] and not re.search(r"`\w+: [^`]+`", v["status"]) or re.search(r"`\w+:?`", v["status"])]
check("Whoever claims Agda names a lemma", not loose, str(loose) if loose else "")
proofs = {f.name: f.read_text(encoding="utf-8") for f in CHAIN.parent.glob("*.md") if re.search(r"_proof|^[2-8]_", f.name)}
nowhere = []
for k in chain:
    if k.isupper() and len(k) == 1:
        spots = [n for n, body in proofs.items() if re.search(rf"\*\*Theorem {k}\.\*\*", body)]
        if not spots:
            nowhere.append(k)
check("Every lettered theorem is written out in one of the proof pages", not nowhere, str(nowhere) if nowhere else "")

print("--- 4. One place at a time")
eta = np.diag([-1., 1, 1, 1])


def curvature():
    """A random curvature with all the symmetries it should have."""
    R = np.zeros((4,) * 4)
    for _ in range(12):
        A = rng.normal(size=(4, 4))
        A = A + A.T
        R += rng.choice([-1, 1]) * (np.einsum("ac,bd->abcd", A, A) - np.einsum("ad,bc->abcd", A, A))
    return R / abs(R).max()


def einstein(R4, g):
    gi = np.linalg.inv(g)
    ric = np.einsum("ab,acbd->cd", gi, R4)
    return ric - .5 * g * np.einsum("ab,ab", gi, ric)


def metric(R, x):
    """How someone falling freely at 0 measures lengths and times nearby."""
    return eta - np.einsum("acbd,c,d->ab", R, x, x) / 3


def both(R, x):
    """Full and first-order Einstein tensor at x. The metric is quadratic, so differences are exact derivatives."""
    e = np.eye(4) / 2
    g = metric(R, x)
    d1 = np.array([metric(R, x + a) - metric(R, x - a) for a in e])
    d2 = np.array([[metric(R, x + a + b) - metric(R, x + a - b) - metric(R, x - a + b) + metric(R, x - a - b) for b in e] for a in e])
    first = .5 * (np.einsum("bcad->abcd", d2) + np.einsum("adbc->abcd", d2) - np.einsum("acbd->abcd", d2) - np.einsum("bdac->abcd", d2))
    low = .5 * (np.einsum("cab->abc", d1) + np.einsum("bac->abc", d1) - np.einsum("abc->abc", d1))  # low[a, b, c]
    gi = np.linalg.inv(g)
    full = first + np.einsum("ebc,ef,fad->abcd", low, gi, low) - np.einsum("ebd,ef,fac->abcd", low, gi, low)
    return einstein(full, g), einstein(first, eta), einstein(R, eta)


R = curvature()
n = rng.normal(size=4)
n /= np.linalg.norm(n)
at = both(R, 0 * n)
off = [abs(np.subtract(*both(R, r * n)[:2])).max() / abs(at[0]).max() for r in (.02, .04, .08)]
check("At the place itself the first-order equation and the full one say the same, however strong the curvature",
      abs(at[0] - at[1]).max() < 1e-12 and abs(at[0] - at[2]).max() < 1e-12 and abs(at[0]).max() > .01)
check("Away from it the difference grows with the square of the distance", all(3.4 < b / a < 4.6 for a, b in zip(off, off[1:])),
      "each doubling: " + ", ".join(f"{b / a:.2f}" for a, b in zip(off, off[1:])))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
