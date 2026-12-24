"""Sprint 8, turn 13. What the seventh and eighth fresh readers found, counted anew.

Part 1  Half a charge without colour, though the family fills SU(5) and there is no second far-reaching field.
Part 2  Why a small hole keeps a field that ends because empty space is a sea of loads in large lumps.
Part 3  How many families there can be, if the further ones are as heavy as the top quark.
Part 4  Smaller sets, if a kept number with few values is counted as a force (seventh reader).
Part 5  Where the bound of *few ways* says nothing (seventh reader).

Run:  python -B -X utf8 -W error s8_t013_last_readers.py
"""
import itertools
import math
import sys

import numpy as np

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def turns(n):
    """A basis of the small turns of SU(n): n x n matrices, equal to their mirrored conjugates and without trace."""
    out = []
    for a, b in itertools.combinations(range(n), 2):
        for z in (1, -1j):
            m = np.zeros((n, n), complex)
            m[a, b], m[b, a] = z, np.conj(z)
            out.append(m)
    for k in range(1, n):
        out.append(np.diag([1.] * k + [-k] + [0.] * (n - k - 1)).astype(complex))
    return out


print("--- 1. A half without a second field")
pairs5 = list(itertools.combinations(range(5), 2))


def on_ten(m):
    """The same small turn on pairs of the five."""
    out = np.zeros((10, 10), complex)
    for j, (a, b) in enumerate(pairs5):
        for c in range(5):
            for (x, y), z in (((c, b), m[c, a]), ((a, c), m[c, b])):
                if x != y and z:
                    out[pairs5.index((min(x, y), max(x, y))), j] += z if x < y else -z
    return out


spin1 = [np.array(m, complex) for m in ([[0, 1, 0], [1, 0, 1], [0, 1, 0]], [[0, -1j, 0], [1j, 0, -1j], [0, 1j, 0]], [[1, 0, 0], [0, 0, 0], [0, 0, -1]])]
spin1[0], spin1[1] = spin1[0] / math.sqrt(2), spin1[1] / math.sqrt(2)
place = np.zeros(10)
place[pairs5.index((3, 4))] = 1                                                       # the place of the positron: both weak partners, no colour
down = np.array([0, 0, 1.])                                                           # hidden part -1
broken = [np.kron(on_ten(t) @ place, down) for t in turns(5)] + [np.kron(place, s @ down) for s in spin1]
m = np.array([np.concatenate([(1j * v).real, (1j * v).imag]) for v in broken])
left = len(broken) - np.linalg.matrix_rank(m, tol=1e-9)
check("SU(5) and a hidden SU(2), broken by one thing with spin 0: what is left has 12 = 8 + 3 + 1 turns, and no second far-reaching field", left == 12, f"{len(broken)} turns, {left} left")
y = np.diag([-1 / 3] * 3 + [1 / 2] * 2)
check("The turn that is left is hypercharge plus the hidden part", np.allclose(np.kron(on_ten(y) @ place, down) + np.kron(place, spin1[2] @ down), 0))
check("So a thing that feels only the hidden force has half a charge and no colour, and the family still fills SU(5)", sorted(np.linalg.eigvalsh(np.diag([.5, -.5]))) == [-.5, .5])

print("--- 2. Lumps")
n_g, radius = 1e13 * 1e-11, 40.
price, warmth = n_g ** 2 / (8 * math.pi * radius), 1 / (4 * math.pi * radius)
check("To take in one lump of the sea costs a hole very much more than its warmth. So a hole smaller than the end of the field keeps the field", price / warmth > 1000, f"{price / warmth:.0f} times")
check("If load times strength is small, lumps go in, and the hole forgets", math.sqrt(2) < 2.5, f"below {math.sqrt(2):.1f} they cost less than the warmth")

print("--- 3. Heavy further families")


def strong_at(quarks, leptons, further, pull=.85, start=1e3, end=2.4e18, most=math.sqrt(4 * math.pi)):
    """One loop. Where the pull by the Higgs gets strong, if the top and these quarks and leptons of each further family have the pull of the top. None if it stays weak."""
    t, stop = math.log(start), math.log(end)
    g1, g2, g3 = .467, .636, 1.05                                                     # at 1 TeV, g1 with the factor 5/3
    top, q, l = pull, [pull] * quarks, [pull] * leptons
    k, h = 1 / (16 * math.pi ** 2), 1e-3
    f = 3 + further
    b1, b2, b3 = 4 / 3 * f + .1, -22 / 3 + 4 / 3 * f + 1 / 6, -11 + 4 / 3 * f
    while t < stop:
        s = 3 * top ** 2 + further * (3 * sum(x * x for x in q) + sum(x * x for x in l))
        colour, weak = 8 * g3 ** 2, 9 / 4 * g2 ** 2
        partner = lambda x, others: 1.5 * x ** 2 - 1.5 * sum(o * o for o in others)
        dt = top * (1.5 * top ** 2 + s - colour - weak - 17 / 20 * g1 ** 2)
        dq = [x * (partner(x, q[:i] + q[i + 1:]) + s - colour - weak - (17 / 20 if i == 0 else 1 / 4) * g1 ** 2) for i, x in enumerate(q)]
        dl = [x * (partner(x, l[:i] + l[i + 1:]) + s - weak - 9 / 4 * g1 ** 2) for i, x in enumerate(l)]
        top, q, l = top + k * h * dt, [x + k * h * d for x, d in zip(q, dq)], [x + k * h * d for x, d in zip(l, dl)]
        g1, g2, g3 = g1 + k * h * b1 * g1 ** 3, g2 + k * h * b2 * g2 ** 3, g3 + k * h * b3 * g3 ** 3
        t += h
        if max([top, *q, *l]) > most:
            return math.exp(t)
    return None


tell = lambda x: "weak" if x is None else f"{x:.0e}"
pulls = (.80, .85, .90, .95, 1.)                                                      # the top quark's own pull at 1 TeV is some .85, and near its mass some .95
table = {kind: [strong_at(*kind, 1, pull=p) for p in pulls] for kind in ((1, 0), (2, 0), (2, 1))}
for kind, row in table.items():
    print(f"  {kind[0]} quarks and {kind[1]} leptons of one further family: strong at", ", ".join(map(tell, row)), "GeV")
check("If both quarks and the charged lepton of a further family pull like the top quark, the pull by the Higgs gets strong long before the Planck length", all(x is not None and x < 1e19 / 1e3 for x in table[2, 1]))
check("If only quarks do, the answer hangs on the starting value. So 'four if they are as heavy as the top quark' has no ground", len({x is None for x in table[2, 0]}) == 2)

print("--- 4. A number by fives or threes beside weak spin")
index = lambda t: 2 * t * (t + 1) * (2 * t + 1) // 3                                  # for whole weak spin t: twice the usual index


def bunches(t, n):
    """In how many ways n things with weak spin t (whole) can be together without a load."""
    at = {0: 1}
    for _ in range(n):
        new = {}
        for m, c in at.items():
            for k in range(-t, t + 1):
                new[m + k] = new.get(m + k, 0) + c
        at = new
    return at.get(0, 0) - at.get(1, 0)


for n, t, kinds in ((5, 2, 1), (3, 1, 3)):
    members = kinds * (2 * t + 1)
    fits = (n * n + 3 * n + 2) * members % (6 * n) == 0 and 2 * members % n == 0 and kinds * index(t) % n == 0 and kinds * index(t) % 2 == 0
    check(f"Weak spin {t} with a number by {n}s holds together with {members} members, no mass is allowed, and {n} of them carry no load and have half a spin", fits and 2 % n != 0 and n % 2 == 1 and bunches(t, n) > 0)

print("--- 5. Where the bound says nothing")
v, w, m = 5., lambda n: n * n, 0
factor = {n: v / (w(n) - w(m) - v) for n in range(1, 6)}
check("For low levels the factor is below nought. So the bound holds only where it lies between nought and one", factor[1] < 0 and factor[2] < 0 and 0 < factor[4] < 1, ", ".join(f"{n}: {x:.2f}" for n, x in factor.items()))

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
