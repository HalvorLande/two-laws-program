"""Sprint 6, turn 19. Half a flip, and worlds that lack one clause.

Part 1  Open.  Where everything is settled no change is little. That it has odds (0g) does not follow: see s6_t021.
Part 2  Worlds that obey the other clauses and lack one: 0a, 0f, 0i, 2a, 2c.
Part 3  The working chain.

Run:  python -B -X utf8 -W error s6_t019_worlds.py [seed]
"""
import itertools
import math
import re
import sys
from functools import reduce
from pathlib import Path

import numpy as np
from scipy.linalg import expm

SEED = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 0
rng = np.random.default_rng(SEED)
results = []
ROOT = Path(__file__).resolve().parents[2]


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


pi, norm, dag = np.pi, np.linalg.norm, lambda m: m.conj().T
com = lambda a, b: a @ b - b @ a
kron = lambda *m: reduce(np.kron, m)

print("--- 1. Open")
twice = [tuple(g[g[b]] for b in (0, 1)) for g in itertools.product((0, 1), repeat=2)]
check("If yes and no are all there is, a flip has no half", (1, 0) not in twice)
idle = []
for n in range(2, 7):
    parts = math.lcm(*range(1, n + 1))
    for g in itertools.permutations(range(n)):
        way = tuple(range(n))
        for _ in range(parts):
            way = tuple(g[w] for w in way)
        idle.append(way == tuple(range(n)))
check("The same with up to six settled ways: a change that can be cut into 60 equal parts is no change", all(idle), f"{len(idle)} rules, cut into 2 to 60 parts")
flip = lambda share: expm(-.5j * pi * share * np.array([[0, 1], [1, 0]]))
half = abs(flip(.5) @ np.array([1, 0])) ** 2
check("In quantum theory it has a half, and there the answer is open: one half", abs(abs(flip(.5) @ flip(.5)) - [[0, 1], [1, 0]]).max() < 1e-12 and abs(half - .5).max() < 1e-12)
least = [abs(flip(1 / n) @ np.array([1, 0]))[1] ** 2 * n ** 2 for n in (10, 100, 1000)]
check("A small part of it can hardly be told: the odds to notice it go with its square", max(least) - min(least) < .03, f"{least[-1]:.2f} / (number of parts)^2")


def play(answers, tricks=40):
    """Prices that no steady method can beat, whatever the answers are (Vovk, Takemura and Shafer 2005)."""
    w = rng.normal(size=(tricks, 4))
    purse, past, worst = np.ones(tricks) / tricks, [], 1.
    for k in range(300):
        seen = np.array([1, np.mean(past[-3:]) if past else 0, np.mean(past) if past else 0, k % 2])
        stake = lambda p: (purse * np.tanh(w @ seen + 3 * w[:, 1] * p) * .9).sum()    # each method stakes at most .9 of its purse
        lo, hi = stake(0.), stake(1.)
        if lo <= 0:
            p = 0.
        elif hi >= 0:
            p = 1.
        else:
            a, b = 0., 1.
            for _ in range(60):
                a, b = ((a + b) / 2, b) if stake((a + b) / 2) > 0 else (a, (a + b) / 2)
            p = (a + b) / 2
        y = answers(k, p)
        purse = purse * (1 + .9 * np.tanh(w @ seen + 3 * w[:, 1] * p) * (y - p))
        worst = max(worst, purse.sum())
        past.append(y)
    return worst


swing = lambda k, p: float(rng.random() < (1 / 3 if int(math.log2(k + 1)) % 2 else 2 / 3))
spite = lambda k, p: float(p < .5)
check("There always are prices that forty methods together cannot beat, whatever the answers are. But they move with the answers (s6_t021)", max(play(swing), play(spite), play(lambda k, p: float(k % 2))) < 1 + 1e-9)

print("--- 2. Worlds that lack one clause")
src = (Path(__file__).parent / "s3_t013_one_world.py").read_text(encoding="utf-8")
ns = dict(np=np, norm=norm, dag=dag, pi=pi)
exec(src[src.index("def couple"):src.index("sizes = [4")], ns)                       # the world of Sprint 3, as it was
World = ns["World"]
other = [-1, -1, -1, 1]                                                              # the other hand sees places in a mirror


def openness(v):
    v = v[(v > 1e-13) & (v < 1 - 1e-13)]
    return float(-(v * np.log(v) + (1 - v) * np.log(1 - v)).sum())


def partner(w):
    """Takes each wave of one hand to the wave of opposite energy of the other hand, so that all ten moves fit."""
    M = np.zeros((w.size, w.size), complex)

    def pair(i):
        t = [x[np.ix_(i, i)] for x in w.T]
        up = np.linalg.eigh(t[2])[1][:, 1]
        down = (t[0] - 1j * t[1]) @ up
        return np.column_stack([up, down / norm(down)])

    for s in (1, -1):
        a, b = np.flatnonzero(w.e == 1.5 * s), np.flatnonzero(w.e == -1.5 * s)
        m = pair(b) @ dag(pair(a))
        M[np.ix_(b, a)] = m
        for n in range(1, w.L + 1):
            a2, b2 = np.flatnonzero(w.e == (1.5 + n) * s), np.flatnonzero(w.e == -(1.5 + n) * s)
            have = np.hstack([k[np.ix_(a2, a)] for k in w.k])
            want = np.hstack([c * k[np.ix_(b2, b)] @ m for c, k in zip(other, w.k)])
            m = want @ np.linalg.pinv(have)
            M[np.ix_(b2, a2)], a, b = m, a2, b2
    return M


table = {}
for L in (3, 5, 7):
    w = World(L)
    O, I = np.zeros((w.size, w.size)), np.eye(w.size)
    two = lambda a, b: np.block([[a, O], [O, b]])
    ten = [two(k, c * k) for c, k in zip(other, w.k)] + [two(t, t) for t in w.T] + [two(n, -n) for n in w.N]
    sea = two(w.sea, w.sea)
    M = partner(w)
    B = M @ (I - 2 * w.sea)
    U = expm(.5 * np.block([[O, -dag(B)], [B, O]]))
    paired = U @ sea @ dag(U)
    even = np.eye(2 * w.size) / 2
    e, V = np.linalg.eigh(two(w.X[3], w.X[3]))
    near, far, room = V[:, e > .4], V[:, e < -.4], V[:, e > 0]
    row = {}
    for name, s in (("empty", sea), ("paired", paired), ("even", even)):
        f = lambda P: openness(np.linalg.eigvalsh(dag(P) @ s @ P))
        inside = np.linalg.eigvalsh(dag(room) @ s @ room)
        row[name] = dict(settled=norm(s @ s - s) / norm(s), moved=max(abs(com(g, s)).max() for g in ten), shared=f(near) + f(far) - f(np.hstack([near, far])), rare=min(inside.min(), 1 - inside.max()), cost=f(near))
    row["fit"] = max(norm(dag(M) @ M - I), max(abs(M @ k - c * k @ M).max() for c, k in zip(other, w.k)), max(abs(com(M, t)).max() for t in w.T), max(abs(M @ n + n @ M).max() for n in w.N))
    table[L] = row
show = lambda what, name: ", ".join(f"{table[L][name][what]:.2g}" for L in table)
get = lambda what, name: [table[L][name][what] for L in table]
check("The world of Sprint 3, with both hands: settled, and the same after each of the ten moves", max(get("settled", "empty") + get("moved", "empty")) < 1e-10)
check("Each wave has exactly one partner in the other hand, at the opposite place. All ten moves fit", max(table[L]["fit"] for L in table) < 1e-10)
check("Lacks 2c: pair them. Settled, and the same after each of the ten moves, as before", max(get("settled", "paired") + get("moved", "paired")) < 1e-10)
check("But opposite places, which have never met, share more and more", all(p > 40 * e for p, e in zip(get("shared", "paired"), get("shared", "empty"))) and get("shared", "paired")[-1] > 100, f"{show('shared', 'paired')}, against {show('shared', 'empty')}")
check("And nothing in a room has odds zero, so nothing is ruled out", min(get("rare", "paired")) > 1e-3 and min(get("rare", "empty")) > 0)
check("Lacks 0a: let all ways of the whole be alike. The same after each of the ten moves, and far places share nothing. But the whole is open", max(get("moved", "even")) < 1e-12 and max(abs(x) for x in get("shared", "even")) < 1e-8 and min(get("settled", "even")) > .4)

bad = {0: [], .02: []}
turns = 0
for L in (4, 6, 8):
    w = World(L)
    q = w.lump([.2, .1, 0, 1])
    n = np.array([.6, 0, 0, .8])
    U1 = expm(.3j * np.tensordot(n, w.k, 1))
    for b in bad:
        e = w.e * (1 + b * w.e ** 2)                                                  # a rule that treats fast waves otherwise
        own = [(x * e + e[:, None] * x) / 2 for x in w.X]
        # what comes next for a moving viewpoint, and the moved version of what comes next for one at rest
        rest = expm(.3j * own[3])
        r = expm(.3 * sum(c * np.array([[0] + [k == a for k in range(4)]] + [[k == a] + [0] * 4 for k in range(4)], float) for a, c in enumerate(n)))
        G3 = np.zeros((5, 5))
        G3[0, 4] = G3[4, 0] = 1
        g = r @ G3 @ np.linalg.inv(r)                                                # the moved clock, as a move of the room
        eps = lambda a, c: (3 - a - c, 1 if (c - a) % 3 == 1 else -1)
        moved = sum(g[0, a + 1] * own[a] for a in range(4)).astype(complex)
        for a in range(4):
            for c in range(a):
                moved += g[a + 1, c + 1] * (w.N[c] if a == 3 else eps(a, c)[1] * w.T[eps(a, c)[0]])
        bad[b].append(norm(U1 @ rest @ dag(U1) @ q - expm(.3j * moved) @ q))
        turns = max(turns, max(abs(com(t, own[3])).max() for t in w.T), max(abs(com(k, w.sea)).max() for k in own))
check("Lacks 2a: a rule that treats fast waves otherwise, everywhere and always. The empty state and the turns do not notice", turns < 1e-10)
check("But viewpoints that move differently are not alike there, and that does not go away in a larger room", bad[0][0] / bad[0][-1] > 5 and min(bad[.02]) > 20 * bad[0][-1] and bad[.02][-1] > .5 * bad[.02][0], f"misfit {', '.join(f'{x:.1g}' for x in bad[.02])}, against {', '.join(f'{x:.1g}' for x in bad[0])}")

sites = 8
sx, sy, sz = np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1])
at = lambda m, q: kron(*[m if k == q % sites else np.eye(2) for k in range(sites)])
ring = sum((at(s, q) @ at(s, q + 1)) for q in range(sites) for s in (sx, sy, sz)).real
e, V = np.linalg.eigh(ring)
S = [sum(at(s, q) for q in range(sites)) / 2 for s in (sx, sy, sz)]
late = lambda t: (V * np.exp(1j * e * t)) @ dag(V) @ at(sz, 0) @ (V * np.exp(-1j * e * t)) @ dag(V)
heard = max(norm(com(late(t), at(sx, sites // 2)), 2) for t in (.5, 1., 1.5))
whole = V[:, 0]
check("Lacks 0f (Gemini): a ring of fixed things. All places and directions are alike, the whole faces no way, and news gets everywhere. But no thing moves", max(abs(com(ring, s)).max() for s in S) < 1e-12 and max(norm(s @ whole) for s in S) < 1e-9 and heard > .3 and e[1] - e[0] > .1, f"heard at the far side: {heard:.2f}")

swap = lambda d, n, a, b: np.eye(d ** n).reshape([d] * 2 * n).swapaxes(a, b).reshape(d ** n, -1)


def fair(d, n):
    """All real changes of n things with d sides, little by little, that look the same after any common turn or flip."""
    space = np.linalg.qr(rng.normal(size=(d ** n, d ** n)))[0] * 0
    gens = [(lambda m: m - m.T)(np.eye(d)[:, [a]] @ np.eye(d)[[b]]) for a in range(d) for b in range(a)]
    whole = [sum(kron(*[g if k == q else np.eye(d) for k in range(n)]) for q in range(n)) for g in gens]
    flips = [kron(*[np.diag([-1.] + [1] * (d - 1))] * n)]
    pairs = [(i, j) for i in range(d ** n) for j in range(i)]
    eqs = []
    for i, j in pairs:
        A = space.copy()
        A[i, j], A[j, i] = 1, -1
        eqs.append(np.concatenate([com(g, A).ravel() for g in whole] + [com(f, A).ravel() for f in flips]))
    s = np.linalg.svd(np.array(eqs), compute_uv=False)
    return len(pairs) - int((s > 1e-9).sum())


counts = fair(3, 2), fair(3, 3)
three = com(swap(3, 3, 0, 1), swap(3, 3, 1, 2))
check("Lacks 0i: quantum theory with real numbers. Two alike things alone can do nothing to each other in a fair way, and three can", counts[0] == 0 and counts[1] >= 1 and abs(three + three.T).max() == 0 and norm(three) > 1, f"{counts[0]} and {counts[1]} ways")

pauli = dict(I=np.eye(2), X=sx, Z=sz, E=np.array([[0, 1.], [-1, 0]]))
word = lambda s: kron(*[pauli[c] for c in s])
words = [s for s in map("".join, itertools.product("IXZE", repeat=4)) if s != "IIII" and s.count("E") % 2 == 0]
apart = lambda a, b: sum(x != y and "I" not in (x, y) for x, y in zip(a, b)) % 2 == 1  # these two anticommute


def grow(have, rest):
    if len(have) == 8:
        return have
    return next((g for k, s in enumerate(rest) if (g := grow(have + [s], [t for t in rest[k + 1:] if apart(s, t)]))), None)


gam = [word(s) for s in grow([], words)]                                             # eight real things that anticommute, on real vectors
one, two_ = gam[:4], gam[4:]
drive = sum(a @ b for a, b in zip(one, two_))
question = reduce(np.matmul, one)
asked = expm(-.3 * drive) @ question @ expm(.3 * drive)
fits = all(abs(a @ b + b @ a - 2 * (i == j) * np.eye(16)).max() == 0 for i, a in enumerate(gam) for j, b in enumerate(gam))
check("But not if they are fermions: then two alike things can change each other with real numbers, too. What that is worth: s6_t021", fits and abs(drive + drive.T).max() == 0 and norm(asked - question) > .1 and abs(asked.imag).max() == 0 and abs(question - question.T).max() == 0)

print("--- 3. The chain")
OWN = ROOT / "collab/from_opus"
page = next((p for p in (OWN / "2026-12-24_s6_019_chain.md", *OWN.glob("frozen_s6/older/chain_turn19.md"), *(ROOT / "docs").glob("toe_sprint6*/frozen_s6/older/chain_turn19.md")) if p.is_file()), None)
base = next(p for p in (OWN / "frozen_s5/1_chain.md", ROOT / "docs/toe_sprint5_2026_12/frozen_s5/1_chain.md") if p.is_file())


def read(text):
    rows = {}
    for line in text.splitlines():
        cell = [x.strip() for x in line.strip().strip("|").split("|")]
        if line.startswith("| ") and len(cell) == 8 and cell[0] != "Id":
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


text = page.read_text(encoding="utf-8")
old, now = read(base.read_text(encoding="utf-8")), read(text)
rows = {**old, **now}
needs, above, depth, stuck = follow(rows)
before = follow(old)[0]
carried = {k: sum(k in x for x in needs.values()) for k in sorted(set().union(*needs.values()))}
free = [k for k, x in needs.items() if not any(y.startswith("(") for y in x)]
said = {a: int(b) for a, b in re.findall(r"(0[a-i]|1[ab]|2[a-c]|\([EL]\)) (\d+)\b", re.search(r"\*\*Falls\.\*\* (.*)", text)[1])}
count = re.search(r"\*\*(\d+) rows, no circle, longest path (\d+)\. (\d+) need no condition\.\*\*", text)
check("No circle, and the numbers of the page are right", not stuck and [int(x) for x in count.groups()] == [len(rows), max(depth.values()), len(free)] and said == carried, f"{len(rows)} rows, longest path {max(depth.values())}, {len(free)} without a condition")
check("Ten clauses and two conditions carry all of it", sorted(carried) == ["(E)", "(L)", "0a", "0b", "0c", "0e", "0f", "0i", "1a", "2a", "2b", "2c"])
check("No row has lost its freedom from (E) or (L)", all({x for x in needs[k] if x[0] == "("} == {x for x in before[k] if x[0] == "("} for k in old))
print("       Old rows that need a clause more than before:", {k: sorted(needs[k] - before[k]) for k in old if needs[k] - before[k]})
missing = [(m, x) for m, xs in re.findall(r"`(S\d_\w+): ([^`]+)`", text) for x in xs.split(", ") if not re.search(rf"^\s*{re.escape(x)}\s*:", (ROOT / "proofs/agda/Opus" / f"{m}.agda").read_text(encoding="utf-8"), re.M)]
check("Every lemma that the page names is there", not missing, str(missing) if missing else "")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
