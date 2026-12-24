"""Sprint 8, turn 7. What the first fresh reader found on page 2, counted anew by other means.

Part 1  Which of the smallest sets hold together without a companion.
Part 2  A heavy pair whose mass comes from a sea, and a wound turn (row *even*).
Part 3  Links without an "if", and forces with several partners.

Run:  python -B -X utf8 -W error s8_t007_first_reader.py
"""
import itertools
import math
import sys
from collections import Counter

import numpy as np

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. Companions")
# A load is given by its weights. A way to put SU(2) into a force is given by how the simplest load of the force falls into bunches.
line = lambda d: [d - 1 - 2 * i for i in range(d)]                                   # twice the weak spin along an axis
of = lambda parts: [w for d in parts for w in line(d)]
pairs = lambda ws: [a + b for a, b in itertools.combinations(ws, 2)]
minus = lambda ws, x: list((Counter(ws) - Counter([x])).elements())


def loads(force, parts):
    w = of(parts)
    if force == "SU2":                                                               # parts is (2,) or (1, 1)
        unit = max(w)
        return lambda n: [unit * x for x in line(int(n))]
    table = {"1": [0], "3": w, "3*": [-x for x in w], "4": w, "6": pairs(w), "5": minus(pairs(w), 0) if force == "Sp4" else w, "5*": [-x for x in w], "10": pairs(w)}
    return lambda n: table[n]


def splits(n, top=None):
    if n == 0:
        yield ()
    for d in range(min(n, top or n), 0, -1):
        for rest in splits(n - d, d):
            yield (d,) + rest


ways = {"SU2": [(1, 1), (2,)], "SU3": list(splits(3)), "SU5": list(splits(5)), "SU4": list(splits(4)), "Sp4": [p for p in splits(4) if all(p.count(d) % 2 == 0 for d in p if d % 2)]}
SETS = [(4, "SU2", "4"), (8, "SU2", "2 6"), (8, "SU2", "8"), (8, "SU2 SU2", "1,2 3,2"), (8, "SU2 SU2 SU2", "2,2,2"), (12, "SU2", "10 2"), (12, "SU2", "12"), (12, "SU2 SU2", "1,2 5,2"),
        (12, "SU2 SU2", "1,6 3,2"), (12, "SU2 SU2", "3,4"), (12, "SU2 SU2 SU2", "1,2,3 3,2,1"), (12, "SU2 SU4", "2,6"), (12, "SU2 Sp4", "2,1 2,5"), (14, "SU2 SU3", "2,3 1,3* 1,3* 2,1"), (15, "SU5", "5* 10")]


def weights(forces, kinds, how):
    maps = [loads(f, h) for f, h in zip(forces, how)]
    return [[sum(x) for x in itertools.product(*[m(n) for m, n in zip(maps, k.split(","))])] for k in kinds]


passes, turned = {}, {}
for members, group, content in SETS:
    forces, kinds = group.split(), content.split()
    odd, some = False, False
    for how in itertools.product(*[ways[f] for f in forces]):
        all_kinds = weights(forces, kinds, how)
        assert sum(map(len, all_kinds)) == members
        if all(w % 2 for k in all_kinds for w in k):                                 # a full turn of this SU(2) is -1 on every kind: the twisted rooms are open to it
            some = True
            c = Counter(w for k in all_kinds for w in k)
            bunch = lambda d: c[d - 1] - c[d + 1]
            odd |= sum(bunch(d) for d in range(4, 60, 8)) % 2 == 1                    # weak spin 3/2, 11/2, 19/2: Wang, Wen and Witten
    passes[group, content], turned[group, content] = not odd, some
good = [f"{m}: {c}" for m, g, c in SETS if passes[g, c]]
check("Of the 13 sets with 4 to 12 members only three hold together in twisted rooms by themselves", good == ["8: 2 6", "8: 8", "12: 10 2", "14: 2,3 1,3* 1,3* 2,1", "15: 5* 10"], str(good))
check("In all 13 one turn of the force is -1 on every kind, and in the last two there is no such turn", [turned[g, c] for _, g, c in SETS] == [True] * 13 + [False] * 2)

print("--- 2. The sea follows")


def end(E, size, m=1.):
    """The level of a pair with mass m in a sea that is wound once within a radius size: follow it outwards from the middle."""
    P = lambda r: math.pi * math.exp(-r / size)
    n, r, far = 1500, 1e-2, 8 / m + 4 * size
    dr = (far - r) / n
    slope = lambda r, y: np.array([-m * math.sin(P(r)) * y[0] - (E + m * math.cos(P(r))) * y[1], (E - m * math.cos(P(r))) * y[0] - (2 / r - m * math.sin(P(r))) * y[1]])
    y = np.array([1., (E - m * math.cos(P(r))) * r / 3])
    for _ in range(n):
        a = slope(r, y)
        b = slope(r + dr / 2, y + dr / 2 * a)
        y, r = y + dr * b, r + dr
        y /= np.abs(y).max()
    return y[0]


def level(size):
    """The level that came from the top of the gap. Others may have come up from below: take the highest."""
    grid = np.linspace(-.97, .97, 25)
    seen = [end(E, size) for E in grid]
    first = next((i for i in reversed(range(24)) if seen[i] * seen[i + 1] < 0), None)
    if first is None:
        return None
    lo, hi = grid[first], grid[first + 1]
    for _ in range(20):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if end(mid, size) * seen[first] > 0 else (lo, mid)
    return lo


levels = {s: level(s) for s in (.8, 1., 1.5, 2., 2.5, 3.)}
known = [x for x in levels.values() if x is not None]
check("A heavy pair in a sea that is wound once sends one level down through zero, when the sea is wide against its mass", len(known) >= 4 and known == sorted(known, reverse=True) and known[0] > .3 and known[-1] < -.1, "  ".join(f"{s}: {'none' if x is None else format(x, '.2f')}" for s, x in levels.items()))

print("--- 3. Links, and several partners")


def top(N):
    """Places on a ring that have one way each, half with load +1 and half with -1. Level = running sum, up to a constant."""
    run = np.cumsum([1] * (N // 2) + [-1] * (N // 2))
    return min(((abs(run - c).max(), ((run - c) ** 2).sum()) for c in range(N)), key=lambda x: x[1])[0]


check("With loads that cannot be left out, the top level grows like a quarter of the links, not like their root", [top(N) for N in (16, 64, 256)] == [4, 16, 64], str({N: int(top(N)) for N in (16, 64, 256)}))
fifth = np.array([1, 1, -1, -1]), np.array([1, -1, 0, 0])
check("Sp(4), four partners: the count is odd and the cube is zero. So it is not covered by the balance of cubes", all((x ** 3).sum() == 0 for x in fifth) and (Counter(of((2, 1, 1)))[1] - Counter(of((2, 1, 1)))[3]) % 2 == 1)
half = np.array([[0, 1], [1, 0]], complex) / 2
turn = lambda a: np.cos(a / 2) * np.eye(2) + 2j * np.sin(a / 2) * half
check("What is -1 on a pair is a full turn, not half a one", np.allclose(turn(2 * math.pi), -np.eye(2)) and not np.allclose(turn(math.pi), -np.eye(2)))

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
