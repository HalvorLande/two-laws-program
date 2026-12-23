"""Sprint 3, turn 21. The whole chain from the top, and every clause of the laws.

The chain is read from the document itself. Every row is compared with the proof it comes from.

Part 1  The table: complete, no circles, nothing loose, and each row as its proof says.
Part 2  What falls with each clause and each condition.
Part 3  Something always stays out of reach.
Part 4  If something is out of reach, there is a light cone. And nothing else will do.
Part 5  Three kinds of alike worlds, and which of them leaves something out of reach.
Part 6  Nothing outside, and hidden faces.
Part 7  Tables with a planted error must be rejected.

Run:  python -B -X utf8 -W error s3_t021_whole_chain.py [seed] [path of the chain]
"""
import copy
import re
import sys
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import linprog

from s3_pages import OLD_CHAIN, PROOFS, ROOT, SPRINT2, SPRINT3

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 51
rng = np.random.default_rng(SEED)
CHAIN = Path(sys.argv[2]) if len(sys.argv) > 2 else OLD_CHAIN
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def tables(text):
    """All table rows of a text, without headers and rulers."""
    out, head = [], True
    for line in text.splitlines():
        if not line.startswith("|"):
            head = True
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if head or set("".join(cells)) <= set("-:"):
            head = False
            continue
        out.append(cells)
    return out


text = CHAIN.read_text(encoding="utf-8")
part = {int(m[1]): m[2] for m in re.finditer(r"^## (\d)\. .*?\n(.*?)(?=^## |\Z)", text, re.S | re.M)}
laws = re.findall(r"\*\((\d[a-z])\)\*", part[1].split("**\"Preferred\"")[0])
conditions = {r[0]: r[1:] for r in tables(part[2])}
rows = tables(part[3])
chain = {r[0]: dict(result=r[1], laws=r[2].split(), on=r[3].split(), under=r[4].split(), status=r[5], weak=r[6]) for r in rows}

print("--- 1. The table")


def roots(ch, k):
    out = set(ch[k]["laws"]) | set(ch[k]["under"])
    for r in ch[k]["on"]:
        out |= roots(ch, r)
    return out


# What each row should be: the frozen table of Sprint 2, then every "new rows" table of Sprint 3 in order,
# then the conditions that have fallen, then what turn 21 does.
should = {}
for r in tables((SPRINT2 / "1_chain.md").read_text(encoding="utf-8").split("## 3.")[1].split("## 4.")[0]):
    should[r[0]] = [set(r[2].split()), set(r[3].split()), set(r[4].split())]
touched = {}
for turn in range(1, 19, 2):
    page = (SPRINT3 / PROOFS[turn]).read_text(encoding="utf-8")
    found = re.search(r"^## \d\. The new rows\n(.*?)(?=^## |\Z)", page, re.S | re.M)
    for r in tables(found[1] if found else ""):
        if len(r) != 4 or not re.match(r"[*\w]", r[0]) or "condition" in r[0]:
            continue
        for k in re.split(r", ", re.sub(r"\*|\(.*?\)|, weaker|, new", "", r[0]).strip()):
            before = should.get(k, [set(), set(), set()])
            on = set(re.sub(r"\*\(.*?\)\*", "", r[2]).split())
            same_laws = set(r[1].split())
            if "as before" in r[2]:
                on = before[1] | ({"reach"} if "reach" in r[2] else set())
                same_laws = before[0]
            under = set(re.findall(r"\([A-Za-z]\)", r[3])) if "before" not in r[3] else before[2]
            should[k] = [same_laws, on, under]
            touched[k] = turn
should.pop("18")
fallen = {"(A)", "(b)", "(v)", "(u)", "(k)", "(x)", "(m)", "(w)", "(n)", "(a)", "(p)"}
for v in should.values():
    v[2] -= fallen
gone = {"0b": {"U": "1a", "S": "0a", "20": "0a", "G": None, "19": None}, "0d": {"H": None, "reach": None}, "2d": {"H": None},
        "0h": {"2": None, "3": None, "19": None}}
stale = [(c, k) for c, where in gone.items() for k in should if (c in should[k][0]) != (k in where)]
for clause, where in gone.items():
    for k, instead in where.items():
        should[k][0] = should[k][0] - {clause} | ({instead} if instead else set())
should["edge"] = [{"0a", "0g", "1b"}, {"C"}, {"(E)"}]
should["H"][1].add("edge")
should["dark"] = [{"2a"}, {"edge", "H", "7b"}, {"(E)"}]
check("Every use of the four clauses in the old rows is known, and there is no other", not stale, str(stale) if stale else "0b in 5 rows, 0d in 2, 2d in 1, 0h in 3")


def faults(ch, wanted):
    """Everything that is wrong with a table of arrows."""
    out, seen = [], set()
    for k, v in ch.items():
        out += [f"{k}: rests on {r}, which does not stand above it" for r in v["on"] if r not in seen]
        out += [f"{k}: unknown {c}" for c in v["laws"] + v["under"] if c not in laws and c not in conditions]
        if not (v["result"] and v["status"] and len(v["weak"]) > 10 and (v["laws"] or v["on"])):
            out.append(f"{k}: incomplete")
        if k not in wanted:
            out.append(f"{k}: has no proof")
        elif [set(v["laws"]), set(v["on"]), set(v["under"])] != wanted[k]:
            out.append(f"{k}: is {v['laws']} {v['on']} {v['under']}, the proof says {[sorted(x) for x in wanted[k]]}")
        seen.add(k)
    used = {c for v in ch.values() for c in v["laws"] + v["under"]}
    out += [f"{c}: declared but idle" for c in [*laws, *conditions] if c not in used]
    out += [f"{k}: missing" for k in wanted if k not in ch]
    return out


wrong = faults(chain, should)
check("Each of the 39 rows is what its proof says, complete, without circles, and nothing is idle", not wrong and len(chain) == len(rows) == 39,
      "; ".join(wrong) if wrong else f"{len(touched)} rows changed in turns 1 to 17, 11 in turn 21")
check("11 clauses and 2 conditions", len(laws) == len(set(laws)) == 11 and list(conditions) == ["(E)", "(L)"], " ".join(laws))
words = "area energy metric hilbert complex light gravity einstein entropy quantum speed dimension mass temperature spin wave particle field probability".split()
law_text = " ".join(line for line in part[1].splitlines() if line.startswith(">")).lower()
found = [w for w in words if re.search(rf"\b{w}", law_text)]
check("The laws use no word from physics", not found, str(found) if found else "")
missing, count = [], 0
for k, v in chain.items():
    for module, lemmas in re.findall(r"`(\w+): ([^`]*)`", v["status"]):
        f = ROOT / f"proofs/agda/Opus/{module}.agda"
        body = f.read_text(encoding="utf-8") if f.exists() else ""
        for lemma in lemmas.split(", "):
            count += 1
            if not re.search(rf"^\s*{re.escape(lemma)} :", body, re.M) or "--safe --without-K" not in body or re.search(r"^\s*postulate", body, re.M):
                missing.append(f"{module}: {lemma}")
loose = [k for k, v in chain.items() if "Agda" in v["status"] and not re.search(r"`\w+: [^`]+`", v["status"])]
check("Every lemma named in the table is there, in a strict file without postulates", not missing and not loose and count > 40, str(missing + loose) if missing or loose else f"{count} lemmas")

print("--- 2. What carries what")
base = {k: roots(chain, k) for k in chain}
falls = {c: [k for k in chain if c in base[k]] for c in [*laws, *conditions]}
print("         falls with each clause:    " + ", ".join(f"{c} {len(falls[c])}" for c in laws))
print("         falls with each condition: " + ", ".join(f"{c} {len(falls[c])}" for c in conditions))
check("The numbers for the conditions in section 2 are right", all(v[2] == str(len(falls[c])) for c, v in conditions.items()))
said = {}
for r in tables(part[5]):
    for name, n in zip(r[::2], r[1::2]):
        if name:
            said[name.split()[0]] = n
check("The numbers in section 5 are right", said == {c: str(len(falls[c])) for c in laws} and f"which of the {len(chain)} results fall" in part[5])
free = [k for k in chain if not base[k] - set(laws)]
claim = re.search(r"\*\*(\w+) results need no condition at all:\*\* (.*?)\.", part[5])
check("So is the list of results that need no condition", claim and re.split(r", | and ", claim[2]) == free and claim[1] == "Ten" and len(free) == 10, " ".join(free))
common = set.intersection(*(base[g] for g in ("G", "5", "7", "7b", "8", "11"))) & set(laws)
check("Gravity and relativity need every clause", ("need every clause.**" in part[5]) == (common == set(laws)), " ".join(sorted(common)))

print("--- 3. Something always stays out of reach")
one = np.array([np.eye(2), [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], np.diag([1, -1])])


def settled(rho, n):
    """How settled a room of n places is: ask every place by itself, compare the answers, add up (average)^2 over all comparisons."""
    t = rho.reshape((2,) * (2 * n)).transpose([x for i in range(n) for x in (i, i + n)]).reshape((4,) * n)
    ask = one.transpose(0, 2, 1).reshape(4, 4)
    for i in range(n):
        t = np.moveaxis(np.tensordot(ask, t, (1, i)), 0, i)
    return float((t.real ** 2).sum() - 1)


def room(psi, k):
    m = psi.reshape(2 ** k, -1)
    return m @ m.conj().T


def settled_whole(n):
    v = rng.normal(size=2 ** n) + 1j * rng.normal(size=2 ** n)
    return v / np.linalg.norm(v)


n = 6
wholes = [settled_whole(n) for _ in range(12)]
least = [max(0., 2. ** k / 2 ** (n - k) - 1) for k in range(1, n + 1)]
have = [[settled(room(p, k), k) for p in wholes] for k in range(1, n + 1)]
pair = np.array([[0, 1.], [-1, 0]]) / 2 ** .5
pairs = np.einsum("ad,be,cf->abcdef", pair, pair, pair).ravel()
best = [settled(room(pairs, k), k) for k in range(1, n + 1)]
check("Whoever can be told about every place finds a settled whole fully settled, though each place looks open",
      np.allclose(have[-1], 2 ** n - 1) and best[0] < 1e-12, f"{have[-1][0]:.3f} = {2 ** n} - 1")
check("A room can be even only if at least as much stays outside it. Twelve random wholes stay above the bound, and pairs reach it",
      all(min(h) > b - 1e-9 for h, b in zip(have, least)) and np.allclose(best, least), "pairs: " + ", ".join(f"{b:.0f}" for b in best))
d = np.arange(1, 50)
check("The viewpoint itself cannot be all that is out of reach: with three alike it would have only one way to be", list(d[d >= d * d]) == [1])

print("--- 4. What can come before")


def turn3():
    """A turn in space, all alike. (The signs from QR are not random by themselves.)"""
    q, r = np.linalg.qr(rng.normal(size=(3, 3)))
    q = q * np.sign(np.diag(r))
    return q * np.linalg.det(q)


def faster(kind, s, u):
    """A change of speed along u."""
    B = np.eye(4)
    if kind == "rest":
        return B                                                    # nobody can move
    if kind == "light cone":
        c, x = np.cosh(s), np.sinh(s)
    elif kind == "Euclid":
        c, x = np.cos(s), np.sin(s)
    elif kind == "Newton":
        c, x = 1, np.sinh(s)
    else:
        c, x = 1, s                                                 # Carroll: only the moments shift
    B[0, 0] = c
    B[1:, 1:] += (c - 1) * np.outer(u, u)
    if kind != "Carroll":
        B[1:, 0] = x * u
    if kind != "Newton":
        B[0, 1:] = -x * u if kind == "Euclid" else x * u
    return B


def past(kind, also=(), many=1500):
    """All that can have reached: the own past of every viewpoint, and whatever else is given, seen by every viewpoint."""
    out = []
    for _ in range(many):
        R = np.eye(4)
        R[1:, 1:] = turn3()
        u = R[1:, 1]
        B = faster(kind, rng.uniform(0, np.pi if kind == "Euclid" else 3), u)
        out += [B @ R @ w for w in ([-1., 0, 0, 0], *also)]
    out = np.array(out)
    return out / np.linalg.norm(out, axis=1)[:, None]


def reached(P, x):
    return linprog(np.zeros(len(P)), A_eq=P.T, b_eq=x, bounds=(0, None), method="highs").status == 0


def ball(t, r):
    out = []
    for _ in range(4):
        v = rng.normal(size=3)
        out.append(np.r_[t, r * v / np.linalg.norm(v)])
    return out


asked = {"slow": ball(-1, .6), "fast": ball(-1, 3), "at once": ball(0, 1), "later": ball(1, .5)}


def profile(P):
    out = []
    for xs in asked.values():
        got = {reached(P, x) for x in xs}
        out.append("yes" if got == {True} else "no" if got == {False} else "some")
    return " ".join(out)


worlds = {"light cone": profile(past("light cone")), "Newton": profile(past("Newton")), "Euclid": profile(past("Euclid")), "Carroll": profile(past("Carroll"))}
check("Of the worlds where one can move, only the light cone leaves something earlier out of reach",
      worlds == {"light cone": "yes no no no", "Newton": "yes yes no no", "Euclid": "yes yes yes yes", "Carroll": "no no no no"},
      "; ".join(f"{k}: {v}" for k, v in worlds.items()))
more = {"at once": [0, 1., 0, 0], "a little faster than light": [-1, 1.2, 0, 0], "one thing that comes later": [1., 0, 0, 0]}
filled = {k: profile(past("light cone", (np.array(v),))) for k, v in more.items()}
check("Add one single thing beyond the cone, and everything is reached: at once, faster than light, or from later",
      set(filled.values()) == {"yes yes yes yes"}, "; ".join(filled))
check("Add something within the cone, and nothing changes", profile(past("light cone", (np.array([-1, .8, 0, 0]),))) == worlds["light cone"])
check("In the world where nothing moves, one neighbour that can reach is enough to let everything in", profile(past("Carroll", (np.array([-1., 1, 0, 0]),))) == "yes yes yes yes")

check("If nobody can move, there can be a top speed and still a place of rest. So 'can move' is needed",
      profile(past("rest", (np.array([-1., 1, 0, 0]),))) == worlds["light cone"])

print("--- 5. Alike worlds")
bend = {"flat": lambda r: 1., "bent like a saddle, time runs round": lambda r: 1 + r * r, "with positive dark energy": lambda r: 1 - r * r}
where = {}
for k, f in bend.items():
    far = lambda t, r: r[0] - 1e6
    far.terminal = True
    run = solve_ivp(lambda t, r: [f(r[0])], (0, 40), [0.], events=far, rtol=1e-10, atol=1e-12)
    where[k] = (run.t[-1], run.y[0, -1])
flat, saddle, dark = where.values()
check("Flat: light from any distance arrives, if one waits long enough", abs(flat[1] - flat[0]) < 1e-6, f"after {flat[0]:.0f}, from {flat[1]:.0f}")
check("Time that runs round: light from endlessly far arrives in finite time. So the old world that broke only 'stays settled' breaks more",
      abs(saddle[0] - np.pi / 2) < 1e-5 and saddle[1] > 9e5, f"after {saddle[0]:.5f}, a quarter of the round")
check("Positive dark energy: something stays out of reach for ever", dark[0] == 40 and 1 - 1e-6 < dark[1] < 1 + 1e-6, f"after {dark[0]:.0f}, from {dark[1]:.6f}")

print("--- 6. Nothing outside, and hidden faces")


def entropy(r):
    e = np.linalg.eigvalsh(r)
    e = e[e > 1e-12]
    return float(-(e * np.log2(e)).sum())


def from_within(rho, n):
    """Average over all turns of everything: what is left is what can be told from within."""
    x, w = np.polynomial.legendre.leggauss(8)
    out = 0
    for a in 2 * np.pi * np.arange(10) / 10:
        for c in 2 * np.pi * np.arange(10) / 10:
            for y, z in zip(x, w):
                b = np.arccos(y) / 2
                U = np.array([[np.exp(-.5j * (a + c)) * np.cos(b), -np.exp(-.5j * (a - c)) * np.sin(b)], [np.exp(.5j * (a - c)) * np.sin(b), np.exp(.5j * (a + c)) * np.cos(b)]])
                V = np.eye(1)
                for _ in range(n):
                    V = np.kron(V, U)
                out = out + z / 200 * (V @ rho @ V.conj().T)
    return out


def shared(link):
    v = np.kron(link.ravel(), link.ravel())
    r = from_within(np.outer(v, v.conj()), 4)
    q = r.reshape(4, 4, 4, 4)
    return entropy(np.einsum("abcb->ac", q)) + entropy(np.einsum("abad->bd", q)) - entropy(r), abs(np.trace(r) - 1)


same, points = shared(pair), shared(np.eye(2) / 2 ** .5)
by_hand = 2 * np.log2(3) - np.log2(3) + 2 / 3 - 2 / 3 * np.log2(5)      # total turn 0 in one of three cases, 2 in the others
check("Pairs that point somewhere: from within one still sees that two far pairs point alike. So they break 'at hand' or (E), not only 'nothing outside'",
      abs(same[0]) < 1e-9 and abs(points[0] - by_hand) < 1e-9 and max(same[1], points[1]) < 1e-12, f"shared by two far pairs: {points[0]:.3f} bits. For pairs that prefer nothing: {abs(same[0]):.3f}")
faces = np.array([0, 0, 0, 0, 0, 1, 2, 3, 4, 5])                    # ten faces, six numbers
seen = np.bincount(faces) / len(faces)
drift = max(abs(np.bincount(faces[rng.permutation(10)]) / 10 - seen).max() for _ in range(50))
check("A fair die with hidden faces breaks only 'the same if nobody can tell': all ten faces are alike, and yet the six is loaded",
      drift == 0 and seen.max() / seen.min() == 5, " ".join(f"{x:.1f}" for x in seen))

print("--- 7. Planted errors")


def planted(k, field, value):
    ch = copy.deepcopy(chain)
    ch[k][field] = value(ch[k][field]) if callable(value) else value
    return ch


bad = {"M back in step 5": planted("5", "on", lambda x: x + ["M"]), "no *reach* in step 10": planted("10", "on", lambda x: x[:-1]),
       "0b back in U": planted("U", "laws", ["0b", "0i", "2a"]), "a circle": planted("H", "on", lambda x: x + ["G"]),
       "7b still on Z": planted("7b", "on", ["7", "Z"]), "(E) back in G": planted("G", "under", ["(E)"]),
       "an old condition in 9": planted("9", "under", ["(p)"]), "no weakest point": planted("T", "weak", ""),
       "a row left out": {k: v for k, v in chain.items() if k != "19"}, "0i left out": planted("U", "laws", ["1a", "2a"])}
slipped = [k for k, ch in bad.items() if not set(faults(ch, should)) - set(wrong)]
check("All ten are found", not slipped, str(slipped) if slipped else ", ".join(bad))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
