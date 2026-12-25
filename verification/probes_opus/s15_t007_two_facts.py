"""Sprint 15, turn 7. (E) and (L) on and off in worlds with a light cone, and one table of the clauses for all of them.

Part 1  (E): the empty state against an ether, under one law.
Part 2  (L): no mass, one mass, a ladder of masses, all with a state that no move changes.
Part 3  One set of tests, seven worlds.

Run:  python -B -X utf8 -W error s15_t007_two_facts.py
"""
import math
import sys

import numpy as np

from s15_t007_asymptotic_light_cone import (AXES, Rays, World, all_pushes, bump, com, dag, expm_multiply, few, in_room, norm, openness_of, push, shared, single, sparse,
                                            state, there_and_back, turn_of)

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. An ether")


def alike(A, B, noise=1e-3):
    """How alike two states of a room are, from 0 (told for sure) to 1. Some noise on every reading: that can only make them more alike."""
    one = np.eye(len(A))
    A, B = [(1 - noise) * x + noise / 2 * one for x in (A, B)]
    a, U = np.linalg.eigh(A)
    g = (U * np.sqrt(a / (1 - a))) @ dag(U)
    M = g @ B @ np.linalg.inv(one - B) @ g
    v = np.clip(np.linalg.eigvalsh((M + dag(M)) / 2), 1e-30, None)
    return float(np.exp(.5 * np.log(1 - a).sum() + .5 * np.linalg.slogdet(one - B)[1] + np.log1p(np.sqrt(v)).sum()))


tell, seen = {}, {}
for L in (5, 7):
    w = World(L)
    e, V = np.linalg.eigh(w.k[3])                                     # for one who sits a quarter round from the pole this is a push
    U = (V * np.exp(.5j * e)) @ dag(V)
    x, Q = np.linalg.eigh(w.X[0])
    for cap in (1., .5):
        P = Q[:, x > math.cos(cap)]
        for fill in (0., 2., 3., 4., 5.):                              # one copy is enough, since without a mass they do not mix
            C = np.diag(((w.e < 0) != (abs(w.e) < fill)) * 1.)           # as much matter as antimatter, up to this energy
            A, B = dag(P) @ C @ P, dag(P) @ dag(U) @ C @ U @ P
            seen[L, cap, fill], tell[L, cap, fill] = norm(A - B, 2), alike(A, B)
check("One and the same room, two viewpoints that pass each other: in the empty state they find the same", max(seen[L, c, 0.] for L in (5, 7) for c in (1., .5)) < 1e-12)
check("With an ether they do not, however large the world", all(seen[L, 1., f] > .05 for L in (5, 7) for f in (2., 3., 4., 5.)), few((seen[7, 1., f] for f in (2., 3., 4., 5.)), ".2f"))
check("The denser the ether, the surer they can tell who is at rest: it is settled, and at hand", all(tell[7, 1., a] > tell[7, 1., b] for a, b in ((2., 3.), (3., 4.), (4., 5.))) and tell[7, 1., 5.] < .5, "how alike: " + few((tell[7, 1., f] for f in (2., 3., 4., 5.)), ".2f"))
check("In a smaller room it is harder to tell", all(tell[7, .5, f] > tell[7, 1., f] for f in (2., 3., 4., 5.)), few((tell[7, .5, f] for f in (2., 3., 4., 5.)), ".2f"))
fade = {}
for kind in ("ether", "neutral ether"):
    for L in (32, 128):
        r = Rays(L, 1)
        e, V = np.linalg.eigh(push(r.k, r.X))
        extra = state(r.e, kind, amount=2.) - state(r.e)
        f = V.T @ np.concatenate([r.shape(bump(.8)), 0 * r.e])
        fade[kind, L] = [float(np.vdot(v, extra @ v).real) for t in (0, 1, 2, 3) for v in [V @ (np.exp(1j * e * t) * f)]]
rate = [math.log(fade[k, 128][2] / fade[k, 128][3]) for k in ("ether", "neutral ether")]
check("Left to itself an ether thins out in every room: more matter than antimatter like exp(-3t), as much of both like exp(-4t)", abs(rate[0] - 3) < .15 and abs(rate[1] - 4) < .15 and all(abs(fade[k, 32][3] / fade[k, 128][3] - 1) < .05 for k in ("ether", "neutral ether")),
      "; ".join(few(fade[k, 128]) for k in ("ether", "neutral ether")) + ", rates " + few(rate, ".2f"))

print("--- 2. A mass")
reach = {}
for mass in (0., 4., 8.):
    for L in (64, 128):
        r = Rays(L, 1)
        C = state(r.e, mass=mass)
        Q = np.kron(np.eye(2), r.U)
        v = Q.T @ (C - np.eye(len(C)) / 2) @ np.concatenate([r.shape(bump(.3)), 0 * r.e])
        g = np.log([norm(np.exp(-((np.tile(r.far, 2) - d) / .08) ** 2 / 2) * v) for d in (.8, 1., 1.2, 1.4)])
        reach[mass, L] = -np.diff(g) / .2
check("What a place shares with a ring round it falls like exp(-m d): the length 1/m is in the state, at every size", all(abs(reach[m, 128][-1] - reach[0., 128][-1] - m) < .35 * m and m < reach[m, 128][-1] < 1.15 * m for m in (4., 8.)),
      "fall per unit length at d = .9, 1.1, 1.3 for m = 0, 4, 8: " + "; ".join(few(reach[m, 128], ".1f") for m in (0., 4., 8.)))
check("It does not hang on the cut-off", max(abs(reach[m, 64] - reach[m, 128]).max() for m in (0., 4., 8.)) < .05)


def widest(L, masses):
    marks = sorted([1., L + 1.5] + [m for m in masses if 1 < m < L + 1.5])
    return max(b / a for a, b in zip(marks, marks[1:]))


sizes = (8, 32, 128, 512, 2048)
ladder = [5. ** j for j in range(1, 12)]
check("One mass does not break (L) for good: when the world grows, a wide window opens below its length", widest(8, [8.]) < 10 and widest(512, [8.]) > 50, "widest window: " + few((widest(L, [8.]) for L in sizes), ".0f"))
check("A ladder of masses 5, 25, 125, .. does: no window ever is wider than 5", max(widest(L, ladder) for L in sizes) <= 5 + 1e-9 and min(widest(L, []) for L in sizes[1:]) > 10, f"kinds needed: {', '.join(str(sum(m < L + 1.5 for m in ladder)) for L in sizes)}")

print("--- 3. One set of tests for all")
SMALL, LONG = (4, 6, 8), (6, 12, 24)
W = {L: World(L) for L in SMALL}
moves = {}


def moves_of(law, mass):
    """0f, 2a and 0e, which hang on the law alone. law 'newton': the energy goes with the square of the number of knots."""
    if (law, mass) not in moves:
        chain, clock = [], []
        for L, w in W.items():
            k = None
            if law == "newton":
                E = w.e * abs(w.e) / 3
                k = [(x * E + E[:, None] * x) / 2 for x in w.X]
            K = all_pushes(w, mass, k)
            q = np.concatenate([w.lump([.2, .1, 0, 1]), 0 * w.e]).astype(complex)
            chain.append(there_and_back(w, K, .3, q)[0])
            g = turn_of(AXES[0], .3)
            A, B = sparse(.3j * sum(c * k for c, k in zip(AXES[0], K))), sparse(.3j * K[3])
            v = expm_multiply(A, expm_multiply(B, expm_multiply(-A, q)))
            clock.append(norm(v - expm_multiply(single(w, K, g @ turn_of(np.eye(4)[3], .3) @ np.linalg.inv(g)), q)))
        moves[law, mass] = chain, clock
    return moves[law, mass]


falls = lambda x, by: all(a > b for a, b in zip(x, x[1:])) and x[0] > by * x[-1]


def score(law="light", mass=0., **kw):
    """Fixed for all worlds. Returns which clauses fail, and what belongs to (E)."""
    if kw.get("kind") not in ("flat", "ether", "neutral ether", "warm"):
        kw["mass"] = mass
    bad, C = [], lambda L, lam: state(Rays(L, lam).e, **kw)
    pure = max(norm(C(L, 1) @ C(L, 1) - C(L, 1)) for L in LONG)
    halves = [openness_of(L, lambda w: w > 0, **kw) / openness_of(L, lambda w: w <= 0, **kw) for L in LONG[:2]]
    if pure > 1e-10 or max(abs(h - 1) for h in halves) > 1e-9:
        bad.append("0a")
    chain, clock = moves_of(law, mass)
    if not falls(chain, 5):
        bad.append("0f")
    if not falls(clock, 5):
        bad.append("2a")
    r = Rays(24, 1)
    v = np.concatenate([np.linalg.eigvalsh(in_room(C(24, lam), Rays(24, lam), Rays(24, lam).w > 0)) for lam in range(1, 26)])
    v = v[np.argmin(abs(v - .5))]                                    # the pair of questions that shares most
    if 2 + 2 * v * (1 - v) * (2 * 2 ** .5 - 2) < 2.3:
        bad.append("0g")
    odds = np.concatenate([np.linalg.eigvalsh(in_room(C(3, lam), Rays(3, lam), Rays(3, lam).w > 0)) for lam in range(1, 5)])
    if min(odds.min(), 1 - odds.max()) < 1e-13:
        bad.append("2b")
    ratio = [shared(L, **kw)[1] for L in LONG]
    if not falls(ratio, 4):
        bad.append("2c")
    K = push(r.k, r.X, mass) if law == "light" else push((r.X * r.e * abs(r.e) + (r.e * abs(r.e))[:, None] * r.X) / 6, r.X, mass)
    still = abs(com(K, C(24, 1))).max()                              # turns and shifts leave each shell alone, and so C. So one push stands for all
    c = in_room(C(24, 1), r, r.w > 0)
    return bad, still, norm(c - np.eye(len(c)) / 2, 2), ratio


worlds = {
    "empty, no mass": dict(), "empty, mass 5": dict(mass=5.), "ether, neutral": dict(kind="neutral ether", amount=2.), "ether, charged": dict(kind="ether", amount=2.), "flat": dict(kind="flat"),
    "tilted": dict(amount=.3), "warm everywhere": dict(kind="warm"), "Newton's energy": dict(law="newton")}
out = {}
print(f"       {'world':18}{'fails':10}{'pushes change it':18}{'off from even':15}shared / price, L = 6, 12, 24")
for name, kw in worlds.items():
    out[name] = bad, still, off, ratio = score(**kw)
    print(f"       {name:18}{' '.join(bad) or '-':10}{still:<18.0e}{off:<15.2g}{few(ratio)}")
fails = {n: o[0] for n, o in out.items()}
check("Empty with and without a mass, and the neutral ether, pass all that can fail here", not (fails["empty, no mass"] or fails["empty, mass 5"] or fails["ether, neutral"]))
check("An ether with more matter than antimatter does not: some questions in the room are settled for sure", fails["ether, charged"] == ["2b"])
check("(E) as 'no move changes it': on in both empty worlds, off in the ether, under one law", out["empty, no mass"][1] < 1e-12 and out["empty, mass 5"][1] < 1e-12 and out["ether, neutral"][1] > .3)
check("(E) as 'every question is even': only in the flat world, and that one breaks 2c", fails["flat"] == ["2c"] and out["flat"][2] < 1e-12 and min(out[n][2] for n in out if n != "flat") > .1)
check("Tilted breaks 2c alone. No move changes it", fails["tilted"] == ["2c"] and out["tilted"][1] < 1e-12)
check("The controls fail where they should", "0a" in fails["warm everywhere"] and {"0f", "2a"} <= set(fails["Newton's energy"]), f"{fails['warm everywhere']}, {fails['Newton' + chr(39) + 's energy']}")
part = {L: [shared(L, mass=m)[1] for m in ladder if m < L + 1.5] for L in (8, 32)}
check("The ladder: each of its kinds shares little against its own price", max(max(p) for p in part.values()) < 1e-4, "; ".join(few(p) for p in part.values()))

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
