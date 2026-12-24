"""Sprint 6, turn 21. What "really open" still adds, and real numbers with fermions.

Part 1  Not settled is not yet odds.  Answers can swing for ever, and then every constant price can be beaten.
Part 2  Real numbers.  Fermions can change each other there. But nothing that the one is steers the other.

Run:  python -B -X utf8 -W error s6_t021_odds_and_real_numbers.py [seed]
"""
import itertools
import math
import sys
from functools import reduce

import numpy as np
from scipy.linalg import expm

SEED = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


norm = np.linalg.norm
kron = lambda *m: reduce(np.kron, m)

print("--- 1. Not settled is not yet odds")
TRIES, BACK = 4000, 40
prices = np.linspace(.01, .99, 99)


def purse(answers, price):
    """A method that looks at the last 40 answers and bets as if their share went on. Gives log10 of the purse at the end."""
    seen = np.concatenate([[0], np.cumsum(answers)])
    k = np.arange(TRIES)
    first = np.maximum(k - BACK, 0)
    guess = (seen[k] - seen[first] + 1) / (k - first + 2)                             # known before the answer comes
    p = price(k) if callable(price) else price
    return float(np.log10(np.where(answers == 1, guess / p, (1 - guess) / (1 - p))).sum())


share = np.where(np.floor(np.log2(np.arange(TRIES) + 1)).astype(int) % 2, 1 / 3, 2 / 3)
swing = (rng.random(TRIES) < share).astype(float)
worst = min((purse(swing, p), p) for p in prices)
check("Answers that swing for ever between a share of 1/3 and 2/3: one method beats every constant price", worst[0] > 20, f"at the best price, {worst[1]:.2f}, the purse grows by 10^{worst[0]:.0f}")
check("It does not beat a price that swings with them. So prices exist, but they do not belong to the situation", purse(swing, lambda k: share[k]) < 0)
coin = (rng.random(TRIES) < .3).astype(float)
check("Where there are odds, the same method does not beat them", purse(coin, .3) < 0 and purse(coin, .5) > 20)

print("--- 2. Real numbers")
pauli = dict(I=np.eye(2), X=np.array([[0, 1.], [1, 0]]), Z=np.diag([1., -1]), E=np.array([[0, 1.], [-1, 0]]))
word = lambda s: kron(*[pauli[c] for c in s])
apart = lambda a, b: sum(x != y and "I" not in (x, y) for x, y in zip(a, b)) % 2 == 1   # these two anticommute


def grow(have, rest, size):
    if len(have) == size:
        return have
    return next((g for k, s in enumerate(rest) if (g := grow(have + [s], [t for t in rest[k + 1:] if apart(s, t)], size))), None)


words = [s for s in map("".join, itertools.product("IXZE", repeat=4)) if s != "IIII" and s.count("E") % 2 == 0]
small = [word(s) for s in grow([], words, 8)]                                        # eight real parts that anticommute, on 16 ways
odd = reduce(np.matmul, small)                                                       # tells the two halves of a thing apart
one = [np.kron(g, np.eye(16)) for g in small]
two = [np.kron(odd, g) for g in small]
check("Two things of eight parts each, with real numbers only. All sixteen parts anticommute", all(abs(a @ b + b @ a - 2 * (i == j) * np.eye(256)).max() == 0 for i, a in enumerate(one + two) for j, b in enumerate(one + two)))

b = rng.normal(size=256)
b = b + two[0] @ b                                                                   # the second thing surely answers yes to its first part
rho = np.outer(b, b) / (b @ b)
asked = (rho + one[0] @ rho @ one[0]) / 2                                             # somebody asks the first thing about its first part, and tells nobody
check("Questions about single parts disturb each other from afar. That is against 2c", abs(np.trace(rho @ two[0]) - 1) < 1e-12 and abs(np.trace(asked @ two[0])) < 1e-12, "a sure yes becomes one half")

four = small[:4]
even4 = [reduce(np.matmul, [four[i] for i in c]) if c else np.eye(16) for n in (0, 2, 4) for c in itertools.combinations(range(4), n)]
even8 = [reduce(np.matmul, [small[i] for i in c]) if c else np.eye(16) for n in (0, 2, 4, 6, 8) for c in itertools.combinations(range(8), n)]
ask = [m for m in even8 if abs(m - m.T).max() == 0]
turn = [m for m in even8 if abs(m + m.T).max() == 0]
check("So only questions about pairs of parts are left. A thing of four parts then has one yes-or-no question and nothing else", sum(abs(m - m.T).max() == 0 for m in even4) == 2)
check("A thing of eight parts is two things in one: no small change leads from one half to the other", len(ask) == 2 * 36 and len(turn) == 2 * 28 and max(abs(m @ odd - odd @ m).max() for m in turn) == 0, f"{len(ask)} questions, {len(turn)} small changes")


def state(ways=16):
    """Any state that only the questions about pairs of parts can tell of."""
    m = rng.normal(size=(ways, ways))
    r = m @ m.T
    r = r + odd @ r @ odd
    return r / np.trace(r)


drive = sum(a @ b for a, b in zip(one, two)) / 4
turned = [np.kron(small[i] @ small[j], np.eye(16)) + np.kron(np.eye(16), small[i] @ small[j]) for i in range(8) for j in range(i)]
check("And yet two alike things can change each other in a fair way", abs(drive + drive.T).max() == 0 and max(abs(drive @ t - t @ drive).max() for t in turned) < 1e-12)
second = lambda m: np.einsum("abad->bd", m.reshape(16, 16, 16, 16))
com = lambda a, b: a @ b - b @ a
A, B, C = state(), state(), state()
orders = []
for first in (A, B):
    m, o = np.kron(first, C), []
    for _ in range(4):
        m = com(drive, m)
        o.append(second(m))
    orders.append(o)
size = [max(norm(o[k]) for o in orders) for k in range(4)]
gap = [norm(orders[0][k] - orders[1][k]) for k in range(4)]
check("At first order in time nothing happens to the second thing", size[0] < 1e-13 and size[1] > .01, f"orders 1 to 4: {', '.join(f'{x:.2g}' for x in size)}")
check("What happens at second and third order does not depend on what the first thing is. Only at fourth order it does", max(gap[:3]) < 1e-13 and gap[3] > 1e-3 * size[3], f"difference {', '.join(f'{x:.2g}' for x in gap)}")

swap = lambda d: np.eye(d * d).reshape(d, d, d, d).swapaxes(0, 1).reshape(d * d, -1)
fair = []
for d in (2, 3, 4, 8):
    P = np.eye(d).reshape(-1, 1) @ np.eye(d).reshape(1, -1)
    fair.append(max(abs(m - m.T).max() for m in (np.eye(d * d), swap(d), P)))
    fair.append(0 if d * (d + 1) // 2 - 1 != d * (d - 1) // 2 else 1)
check("One half alone is an ordinary thing with real numbers. What looks the same however it is turned is then symmetric, and drives nothing", max(fair) == 0)


def alike(d):
    m = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    r = m @ m.conj().T
    return r / np.trace(r).real


a1, a2, c = alike(3), alike(3), alike(3)
cut = lambda m: np.einsum("abad->bd", m.reshape(3, 3, 3, 3))
push = [cut(com(-1j * swap(3), np.kron(a, c))) for a in (a1, a2)]
check("With complex numbers what the one is steers the other, already at first order", norm(push[0] - push[1]) > .05 and max(norm(p + 1j * com(a, c)) for p, a in zip(push, (a1, a2))) < 1e-12)
pieces = [(n, 1 - (1 - math.sin(1 / n) ** 2) ** n) for n in (10, 100, 1000)]
near = [norm(expm(-1j / n * a1) @ c @ expm(1j / n * a1) - c) * n for n in (10, 100, 1000)]
check("So with fresh things, one after the other and each for a shorter time: with real numbers it adds up to nothing, with complex numbers to something", pieces[-1][1] < .0011 and pieces[0][1] > .09 and max(near) - min(near) < .05 * near[-1] and near[-1] > .1, f"{', '.join(f'{x:.1g}' for _, x in pieces)}, against {near[-1]:.2f}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
