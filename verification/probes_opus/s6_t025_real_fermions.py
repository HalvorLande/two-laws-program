"""Sprint 6, turn 25. Fermions with real numbers, for any number of parts.

The second fresh reader found that `s6_t021_odds_and_real_numbers.py` tested only things of eight real parts, and that six parts behave otherwise. They are right.
So here is what holds for every number n of parts:
1. Under the turns that treat all parts alike, a product of k parts goes over only into products of k or of n - k parts.
2. Questions are products of 0, 4, 8, ... parts, and changes are products of 2, 6, 10, ... parts. So a question can steer a change only if n = 2, 6, 10, ...
3. For those n the product i of all parts commutes with everything one can ask or do, and i i = -1. A question steers through i, and through nothing else. So complex numbers are in there already.

Usage: python -B -X utf8 -W error s6_t025_real_fermions.py [seed]
"""
import itertools
import math
import sys
from functools import reduce

import numpy as np
from scipy.linalg import expm

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []
norm = np.linalg.norm


def check(name, ok, note=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{note}]" if note else ""))


print("--- 1. Which products go over into which")


def times(a, b):
    """Product of two products of parts. Each is a set of parts, written as the bits of a number. Each part squares to 1, and two parts anticommute."""
    sign, t = 1, a >> 1
    while t:
        sign, t = sign * (-1) ** (t & b).bit_count(), t >> 1
    return a ^ b, sign


def ways_to_steer(n):
    """All real maps from questions to changes that look the same however the parts are turned. Exact. Gives how many there are, and what they join."""
    even = [m for m in range(2 ** n) if m.bit_count() % 2 == 0]
    ask, do = [m for m in even if m.bit_count() % 4 == 0], [m for m in even if m.bit_count() % 4 == 2]
    boss, flip, dead = {(d, a): (d, a) for d in do for a in ask}, {(d, a): 1 for d in do for a in ask}, set()

    def top(x):
        s = 1
        while boss[x] != x:
            s, x = s * flip[x], boss[x]
        return x, s

    def turn(g, m):
        (one, s), (_, t) = times(g, m), times(m, g)
        return (one, s) if s != t else None

    for i, j in itertools.combinations(range(n), 2):
        g = 1 << i | 1 << j
        for a in ask:
            moved = turn(g, a)
            for d in do:                                                              # part d of: map(turned a) - turned map(a) = 0
                terms = [((d, moved[0]), moved[1])] if moved else []
                back = turn(g, g ^ d) if (g ^ d).bit_count() % 4 == 2 else None
                if back:
                    terms.append(((g ^ d, a), -back[1]))
                if len(terms) == 1:
                    dead.add(top(terms[0][0])[0])
                elif terms:
                    (x, p), (y, q) = [(top(x)[0], s * top(x)[1]) for x, s in terms]
                    if x == y and p + q:
                        dead.add(x)
                    elif x != y:
                        boss[x], flip[x] = y, -p * q
                        if x in dead:
                            dead.add(y)
    dead = {top(x)[0] for x in dead}
    alive = {x for x in boss if top(x)[0] not in dead}
    return len({top(x)[0] for x in alive}), {(a.bit_count(), d.bit_count()) for d, a in alive}


found = {n: ways_to_steer(n) for n in range(2, 9)}
check("Of 2 to 8 parts, only 2 and 6 have a way to steer. With 2 it starts from the question 'always yes'", {n for n in found if found[n][0]} == {2, 6} and found[2][1] == {(0, 2)} and found[6][1] == {(4, 2), (0, 6)}, str({n: v[0] for n, v in found.items()}))
check("For any number: k(n - k) of the pairs turn a product of k parts. This number is the same for a question and a change only if together they have all n parts", all((k + l == n) == (k * (n - k) == l * (n - l)) for n in range(2, 80) for k in range(0, n + 1, 4) for l in range(2, n + 1, 4)))
full = lambda n: (1 << n) - 1
check("And then n is 2, 6, 10, ... The product of all parts squares to -1, and commutes with every even product", all(times(full(n), full(n)) == (0, -1) and all(times(full(n), m)[1] == times(m, full(n))[1] for m in range(2 ** min(n, 10)) if m.bit_count() % 2 == 0) for n in range(2, 60, 4)))

print("--- 2. Six parts, with real matrices")
letters = {"I": np.eye(2), "X": np.array([[0., 1], [1, 0]]), "Z": np.diag([1., -1]), "E": np.array([[0., 1], [-1, 0]])}
word = lambda s: reduce(np.kron, [letters[c] for c in s])


def grow(have, rest, size):
    if len(have) == size:
        return have
    return next((g for k, s in enumerate(rest) if (g := grow(have + [s], [t for t in rest[k + 1:] if sum("I" != a != b != "I" for a, b in zip(s, t)) % 2], size))), None)


words = [s for s in map("".join, itertools.product("IXZE", repeat=4)) if s != "IIII" and s.count("E") % 2 == 0]
parts = [word(s) for s in grow([], words, 8)][:6]                                     # six real parts on 16 ways
check("Six real parts that anticommute", all(abs(a @ b + b @ a - 2 * (i == j) * np.eye(16)).max() == 0 for i, a in enumerate(parts) for j, b in enumerate(parts)))
unit = reduce(np.matmul, parts)
pairs = [a @ b for a, b in itertools.combinations(parts, 2)]
drive = sum(np.kron(p, unit @ p) + np.kron(unit @ p, p) for p in pairs) / 8
common = [np.kron(p, np.eye(16)) + np.kron(np.eye(16), p) for p in pairs]
check("Two such things can change each other, fairly and with real numbers", abs(drive + drive.T).max() < 1e-12 and max(abs(drive @ c - c @ drive).max() for c in common) < 1e-9)
fours = [reduce(np.matmul, c) for c in itertools.combinations(parts, 4)]


def state():
    """Any state that only questions about pairs of parts can tell of."""
    m = rng.normal(size=(8, 8)) + 1j * rng.normal(size=(8, 8))
    w = rng.normal(size=len(fours))
    r = expm(sum(x * f for x, f in zip(w, fours)) / 2)
    return r / np.trace(r)


second = lambda m: np.einsum("abad->bd", m.reshape(16, 16, 16, 16))
com = lambda a, b: a @ b - b @ a
A, B, C = state(), state(), state()
push = [second(com(drive, np.kron(a, C))) for a in (A, B)]
check("What the one is steers the other, already at first order", norm(push[0] - push[1]) > .01, f"{norm(push[0] - push[1]):.2f}")
ratio = [np.vdot(com(unit @ a, C), p) / np.vdot(p, p) for a, p in zip((A, B), push)]
check("And it does so just as in complex quantum theory: by i times what the first one is", all(norm(com(unit @ a, C) - r * p) < 1e-9 * norm(p) for a, p, r in zip((A, B), push, ratio)) and abs(ratio[0] / ratio[1] - 1) < 1e-9)


def many(a, n):
    """The second thing meets n fresh ones, each for a time 1/n."""
    u, c = expm(drive / n), C
    for _ in range(n):
        c = second(u @ np.kron(a, c) @ u.T)
    return c


apart = [norm(many(A, n) - many(B, n)) for n in (8, 32, 128)]
check("Small pieces add up", max(apart) < 1.1 * min(apart) and apart[2] > .01, ", ".join(f"{x:.3f}" for x in apart))
check("The even products are a complex thing of four ways: 16 questions, 16 changes, and i turns the one kind into the other", 1 + len(fours) == 16 and len(pairs) + 1 == 16 and all(min(min(norm(unit @ f - s * p) for p in pairs) for s in (1, -1)) < 1e-9 for f in fours))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
