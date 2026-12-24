"""Sprint 8, turn 7. If no force tells left from right, everything without a load has whole spin (row *sides*).

Part 1  Loads that are their own mirror image come in two sorts. One and the same turn of the force tells them apart.
Part 2  What follows for sets of matter, and for the smallest thing that faces some way.

The sort of a load is counted from its weights (Frobenius and Schur), and the turn from the height of its highest weight. The two have nothing in common.
Run:  python -B -X utf8 -W error s8_t007_sides.py
"""
import itertools
import math
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Fr

import numpy as np

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


print("--- 1. Two sorts of loads, and one turn")


def simple_roots(sort, n):
    """Simple roots as vectors with whole or half entries."""
    e = lambda i, m: [Fr(int(i == j)) for j in range(m)]
    minus = lambda a, b: [x - y for x, y in zip(a, b)]
    if sort == "A":
        return [minus(e(i, n + 1), e(i + 1, n + 1)) for i in range(n)]
    chain = [minus(e(i, n), e(i + 1, n)) for i in range(n - 1)]
    last = {"B": e(n - 1, n), "C": [2 * x for x in e(n - 1, n)], "D": [x + y for x, y in zip(e(n - 2, n), e(n - 1, n))]}[sort]
    return chain + [last]


dot = lambda a, b: sum(x * y for x, y in zip(a, b))
plus = lambda a, b, k=1: tuple(x + k * y for x, y in zip(a, b))


class Force:
    def __init__(self, sort, n):
        self.name, self.simple = f"{sort}{n}", [tuple(r) for r in simple_roots(sort, n)]
        roots, new = set(self.simple), list(self.simple)
        while new:                                                                   # all roots, by turning the simple ones into each other
            r = new.pop()
            for s in self.simple:
                t = plus(r, s, -2 * dot(r, s) / dot(s, s))
                if t not in roots:
                    roots.add(t)
                    new.append(t)
        coords = np.linalg.pinv(np.array([[float(x) for x in s] for s in self.simple]).T)
        self.up = [r for r in roots if (coords @ np.array([float(x) for x in r])).min() > -1e-9]
        self.rho = tuple(sum(x) / 2 for x in zip(*self.up))
        gram = np.array([[float(2 * dot(a, b) / dot(b, b)) for b in self.simple] for a in self.simple])
        inv = np.linalg.inv(gram)
        self.basic = [tuple(sum(Fr(inv[i][j]).limit_denominator(1000) * s[k] for j, s in enumerate(self.simple)) for k in range(len(self.simple[0]))) for i in range(n)]
        orbit, new = {self.rho: 1}, [self.rho]
        while new:                                                                   # rho turned in all ways, with signs
            r = new.pop()
            for s in self.simple:
                t = plus(r, s, -2 * dot(r, s) / dot(s, s))
                if t not in orbit:
                    orbit[t] = -orbit[r]
                    new.append(t)
        self.orbit = orbit

    def weights(self, labels):
        """How often each weight occurs (Freudenthal)."""
        top = tuple(sum(l * b[k] for l, b in zip(labels, self.basic)) for k in range(len(self.rho)))
        size = lambda w: dot(plus(w, self.rho), plus(w, self.rho))
        count, layer = {top: 1}, {top}
        while layer:
            below = {plus(w, s, -1) for w in layer for s in self.simple}
            layer = set()
            for w in below:
                total = 0
                for r in self.up:
                    v = plus(w, r)
                    while v in count:
                        total += 2 * count[v] * dot(v, r)
                        v = plus(v, r)
                gap = size(top) - size(w)
                if gap > 0 and total > 0:
                    count[w] = int(total / gap)
                    layer.add(w)
        return top, count

    def sort(self, count):
        """1: own mirror image, and a mass is allowed. -1: own mirror image, and it is not. 0: not its own mirror image."""
        return sum(sign * count.get(tuple(x / 2 for x in plus(r, self.rho, -1)), 0) for r, sign in self.orbit.items())

    def height(self, top):
        return sum(2 * dot(top, r) / dot(r, r) for r in self.up)                     # twice the weak spin of the top weight when all simple roots are turned on alike


tested = defaultdict(Counter)
fails = []
for sort, n, most in (("A", 1, 15), ("A", 2, 4), ("A", 3, 3), ("A", 4, 2), ("A", 5, 2), ("B", 3, 2), ("B", 5, 1), ("C", 2, 5), ("C", 3, 3), ("D", 4, 2), ("D", 5, 1), ("D", 6, 1)):
    force = Force(sort, n)
    for labels in itertools.product(range(most + 1), repeat=n):
        if not 0 < sum(labels) <= most:
            continue
        top, count = force.weights(labels)
        kind, h = force.sort(count), force.height(top)
        tested[force.name][kind] += 1
        if kind and (-1) ** int(h) != kind or h.denominator != 1:
            fails.append((force.name, labels))
    if not all(sum(2 * dot(s, r) / dot(r, r) for r in force.up) % 2 == 0 for s in force.simple):
        fails.append(force.name)
total = Counter()
for c in tested.values():
    total += c
check("A load that is its own mirror image allows a mass just when one certain turn of the force leaves it alone. If it allows none, this turn is -1 on it", not fails and total[-1] > 30, f"{sum(total.values())} loads of {len(tested)} forces: {total[1]} allow a mass, {total[-1]} do not, {total[0]} are not their own mirror image. {fails[:2]}")

print("--- 2. Sets of matter")
five = [tuple(int(i == j) for j in range(5)) for i in range(5)]
anti, two = [tuple(-x for x in w) for w in five], [plus(a, b) for a, b in itertools.combinations(five, 2)]
bunches = lambda *kinds: sum(len(set(plus((0,) * 5, tuple(map(sum, zip(*c)))))) == 1 for c in itertools.product(*kinds))
check("The known family as one force has a bunch without load of three members, so with half a spin: one out of 10 and two out of 5*", bunches(two, anti, anti) == 20 and bunches(anti, anti) == bunches(two, anti) == 0, "20 ways to add up to nothing. With two members there is none")
ten = Force("D", 5)
sixteen = ten.weights((0, 0, 0, 0, 1))[1]
check("The theorem has no way back: one load of 16 under SO(10) tells left from right, and still a full turn of two axes is -1 on it", sum(sixteen.values()) == 16 and ten.sort(sixteen) == 0 and all((2 * w[0]) % 2 == 1 for w in sixteen))
six, twenty = Force("A", 5), (0, 0, 1, 0, 0)
check("A set with two forces and no left and right: the turns of both together are -1 on each kind, for one sort times the other", all((-1) ** int(a.height(a.weights(x)[0]) + b.height(b.weights(y)[0])) == a.sort(a.weights(x)[1]) * b.sort(b.weights(y)[1]) for a, x, b, y in ((Force("A", 1), (1,), Force("A", 3), (0, 1, 0)), (Force("A", 1), (2,), Force("C", 2), (1, 0)), (Force("A", 1), (1,), six, twenty), (Force("A", 1), (3,), Force("C", 2), (0, 1)))))

print("--- 3. What the third fresh reader found (turn 9)")
quarks = [("3", 0)] * 2 + [("3*", 1)] * 2                                             # load, and odd or even of the kept number
cube, per_turn = sum(1 if q == "3" else -1 for q, _ in quarks), sum(o for _, o in quarks)
masses = [(a, b) for a, b in itertools.combinations(quarks, 2) if a[0] != b[0]]
check("The strong force with two kinds of 3 and two of 3*, and the number of 3* kept as odd or even: it holds together, no mass is allowed, it has 12 members and each kind has its mirror image", cube == 0 and per_turn % 2 == 0 and all((a[1] + b[1]) % 2 for a, b in masses) and 3 * len(quarks) == 12 and Counter(q for q, _ in quarks)["3"] == Counter(q for q, _ in quarks)["3*"])
check("So it matters who forbids the mass. By the loads alone every one of these pairs could have one", len(masses) == 4)
index = lambda t: Fr(int(2 * t) * int(2 * t + 2) * int(2 * t + 1), 12)
sets = {"3/2": [1.5], "1/2 + 5/2": [.5, 2.5], "7/2": [3.5], "1/2 + 9/2": [.5, 4.5], "11/2": [5.5]}
strong = {k: Fr(22, 3) - Fr(2, 3) * sum(index(t) for t in v) > 0 for k, v in sets.items()}
check("Of the five smaller sets with one force only the least gets strong at long lengths", [k for k, x in strong.items() if x] == ["3/2"], str({k: int(sum(index(t) for t in v)) for k, v in sets.items()}))
ours, bunch = [(10, 1), (5, -3)], [(1, 1 - 3 - 3)]
other, three = [(6, 1), (3, -1), (3, -1), (2, -3)], [(2, -3)]
total_of = lambda kinds, k: sum(m * q ** k for m, q in kinds)
check("In the sets with 14 and 15 members the bunch of three carries just what a number that is kept asks of a thing without mass", all(total_of(a, k) == total_of(b, k) for a, b in ((ours, bunch), (other, three)) for k in (1, 3)), f"{total_of(ours, 1)}, {total_of(ours, 3)} and {total_of(other, 1)}, {total_of(other, 3)}")


def kept_by(kinds):
    """All k for which the number can be kept but for k at a time, also with gravity: 2 x sum is a multiple of k, the cubes fit (Hsieh 2018), and for k = 4 and its multiples the count of members is right modulo 16."""
    out = []
    for k in range(2, 200):
        s1, s3 = total_of(kinds, 1), total_of(kinds, 3)
        if 2 * s1 % k or (k % 2 and (k * k + 3 * k + 2) * s3 % (6 * k)):
            continue
        if k % 4 == 0 and all(q % 2 for _, q in kinds) and sum(m * (1 if q % 4 == 1 else -1) for m, q in kinds) % 16:
            continue
        out.append(k)
    return out


small_numbers = {"15": (kept_by(ours), bunch[0][1]), "14": (kept_by(other), three[0][1])}
check("If it is kept but for few at a time, and gravity is counted in, the bunch may have a mass (found by Gemini in turn 10)", all(ks and all(2 * q % k == 0 for k in ks) for ks, q in small_numbers.values()), str({n: ks for n, (ks, _) in small_numbers.items()}))

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
