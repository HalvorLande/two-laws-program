"""Sprint 12, turn 4 (Opus). Target J2b: whose spread is it? Answer to Astra's four seams (W5).

Part 1  For a real state, spread^2 of K = second derivative of ln Z, always. What eta means, and why it cannot exceed one.
Part 2  Rooms with negative dark energy: both signs of energy, inner balance, and spread^2 = S.
Part 3  Our own room, read with row G: ln W(m) = eta A(m), p(m) = W(m)/D. The edge is as unsharp as what is in the room.
Part 4  Numbers.

Run:  python -B -X utf8 -W error s12_t004_whose_spread.py [seed]
"""
import sys

import numpy as np
import sympy as sp

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def moments(p, x):
    m = p @ x
    return m, p @ (x - m) ** 2


print("--- 1. Real states")
S, b, y, eta = sp.symbols("S b y eta", positive=True)
W = S + b * y - y ** 2 / (2 * S) + eta * S / 2 * (b - y / S) ** 2                  # Astra's model
part = sp.expand(sp.diff(W, b))                                                    # what b multiplies: K, up to a sign, at b = 0
at0 = part.subs(b, 0)
var_y = S / (1 - eta)
between = sp.simplify(sp.diff(at0, y) ** 2 * var_y)                                # spread^2 of the mean of K at given y
within = sp.simplify(sp.diff(W, b, 2))
check("Astra is right: y has the spread^2 S/(1 - eta), which is not S", sp.simplify(-1 / sp.diff(W, y, 2) - var_y) == 0)
check("But then y is not K. K moves with y by the factor 1 - eta, and has a spread of its own at given y", sp.simplify(sp.diff(at0, y) - (1 - eta)) == 0 and sp.simplify(within - eta * S) == 0)
check("Together: (1 - eta) S between sizes + eta S at one size = S", sp.simplify(between + within - S) == 0, f"between {between}, within {within}")
off = 0.
for _ in range(20):                                                                # random states with blocks: size = block
    w = rng.dirichlet(np.ones(5))
    lam = [w[i] * rng.dirichlet(np.ones(rng.integers(2, 9)) * .5) for i in range(5)]
    p = np.concatenate(lam)
    K = -np.log(p)
    lnZ = lambda n: np.log((p ** n).sum())
    h = 1e-3
    second = (lnZ(1 + h) - 2 * lnZ(1) + lnZ(1 - h)) / h ** 2
    means, spreads = zip(*[moments(q / q.sum(), -np.log(q)) for q in lam])
    total = moments(p, K)[1]
    off = max(off, abs(second / total - 1), abs(moments(w, np.array(means))[1] + w @ np.array(spreads) - total))
check("Random states with blocks: second derivative of ln Z = spread^2 of K = between + within", off < 1e-3, f"off by {off:.0e}")
check("So in a real state eta S <= S. A cut with eta > 1 is no state in which size is a label and Einstein's equation holds to second order", sp.simplify(between.subs(eta, 2)) == -S, "at eta = 2 the part between sizes would be -S")

print("--- 2. Rooms with negative dark energy")
# d = dimension of the edge of space. Horizon at x (in units of the curvature radius), edge H^(d-1). S = S0 x^(d-1), K = 2 pi E = S0 (d-1)/2 (x^d - x^(d-2)).


def warm(d, S0, extra=lambda t: 0. * t):
    low = np.sqrt((d - 2) / d)
    wide = 14 / np.sqrt(S0)
    x = np.linspace(max(low + 1e-9, 1 - wide), 1 + wide, 200001)
    k = S0 * (d - 1) / 2 * (x ** d - x ** (d - 2))
    ln = S0 * x ** (d - 1) - k + np.log((d - 1) / 2 * (d * x ** (d - 1) - (d - 2) * x ** (d - 3))) + extra(k / S0)
    p = np.exp(ln - ln.max())
    p /= p.sum()
    return moments(p, k)[1] / S0, p[k < 0].sum(), k.min()


table = {d: [warm(d, s)[0] for s in (1e2, 1e4, 1e6)] for d in (3, 4, 5, 7)}
for d, v in table.items():
    print(f"      {d + 1} dimensions: spread^2 of K / S =", ", ".join(f"{x:.5f}" for x in v), "for S = 10^2, 10^4, 10^6")
check("Spread^2 of K = S in every dimension, better and better for larger edges", all(abs(v[2] - 1) < 1e-4 and abs(v[2] - 1) < abs(v[1] - 1) for v in table.values()))
check("The empty room is inside and not at an end: half of the odds lie on each side", all(abs(warm(d, 1e6)[1] - .5) < .01 for d in table))
bump = lambda t: 3 * np.sin(2 * t) - 5 * t ** 2
check("Corrections to ln(ways) that do not grow with S do not matter", abs(warm(4, 1e6, bump)[0] - 1) < 1e-3)
lam = 1.
check("Astra's e^(-lambda y^2/2S) does: 1/2. But it is as large as the area itself. Row 'hole' (ln ways = area/4 up to a constant) excludes it", abs(warm(4, 1e6, lambda t: -lam * 1e6 * t ** 2 / 2)[0] - .5) < 1e-3)

print("--- 3. Our room, by row G")
sizes = np.array([1, 1, 2, 3, 5, 8, 8, 13])                                        # W(m): ways of the edge for each arrangement m of what is in the room
D = sizes.sum()
p = sizes / D
check("A small room, all D ways alike: ln W = ln D + ln p, so the edge has just the spread of what is in the room", abs(moments(p, np.log(sizes))[1] - moments(p, -np.log(p))[1]) < 1e-14)
check("And the room as a whole has no spread at all: K = ln D", moments(np.full(D, 1 / D), np.full(D, np.log(D)))[1] < 1e-28)


def edge(ys, S0):
    """Area of the edge / area of the empty room, exact, with x = y/S0: the largest root of r^3 - r + x = 0, squared."""
    x = np.asarray(ys) / S0
    return (2 / np.sqrt(3) * np.cos(np.arccos(np.clip(-1.5 * np.sqrt(3) * x, -1, 1)) / 3)) ** 2


roots = np.sqrt(edge(np.linspace(0, .38, 50), 1.))
check("The exact edge solves r^3 - r + x = 0 with the largest root, and starts as 1 - x - x^2/2", abs(roots ** 3 - roots + np.linspace(0, .38, 50)).max() < 1e-14 and roots.min() > 1 / np.sqrt(3)
      and abs(edge(.01, 1.) - (1 - .01 - .00005 - 6.25e-7)) < 3e-8)


def gas(modes, S0, top=70.):
    """Odds over y = 2 pi R M for oscillators with the steps `modes` (whole numbers x `unit`). Odds of a way = W/D."""
    unit = .05
    n = int(top / unit)
    ways = np.zeros(n)
    ways[0] = 1
    for m in modes:
        for i in range(m, n):
            ways[i] += ways[i - m]
    ys = unit * np.arange(n)
    area = S0 * edge(ys, S0)
    w = ways * np.exp(area - S0)
    w /= w.sum()
    return moments(w, area)[1]


modes = sorted(int(m) for m in rng.integers(20, 90, 6))
e = .05 * np.array(modes)
plain = (e ** 2 / 4 / np.sinh(e / 2) ** 2).sum()
got = [gas(modes, s) for s in (3e2, 3e4, 3e6)]
check("A few warm waves in the room: the spread^2 of the edge is that of the waves, and does not grow with S", abs(got[2] / plain - 1) < 1e-3, f"{', '.join(f'{x:.3f}' for x in got)} for S = 300, 3e4, 3e6; the waves alone {plain:.3f}")
S0 = 1e6
ys = np.linspace(0, 14 * np.sqrt(S0), 400001)
ln = S0 * edge(ys, S0) - S0 + ys                                                   # e^y ways of what is in the room, at each y
w = np.exp(ln - ln.max())
w /= w.sum()
check("Factor (1 - 2/pi) needs e^(2 pi R M) ways in the room for every mass M", abs(moments(w, ys)[1] / S0 - (1 - 2 / np.pi)) < 2e-3, f"{moments(w, ys)[1] / S0:.4f}. That is the most that row 'hole' allows a thing, and a gas has nowhere near it")
print("      heat has ln(ways) ~ (M R)^(3/4): about 10^15 for y = 10^20, against 10^20 asked for")

print("--- 4. Numbers")
c = 283 / 120                                                                      # known kinds, turn 1. C per area = c / (pi eps^2) by volume, one cut among many
lP = 1.616e-35
even = 2 * np.sqrt(c / np.pi)
blur = lambda eps: np.sqrt(c) / np.pi * lP / eps                                   # delta R in Planck lengths. spread^2 of A/4G = c A / (pi eps^2)
R = 1.7e26
direct = np.sqrt(c * 4 * np.pi * R ** 2 / np.pi) / (1e-19) / (2 * np.pi * R / lP ** 2) / lP
check("The radius is unsharp by sqrt(c)/pi x (Planck length / eps), whatever the radius", abs(direct / blur(1e-19) - 1) < 1e-9)
check("It would be 0.28 if waves ended at 2 sqrt(c/pi) Planck lengths", abs(blur(even * lP) - 1 / 2 / np.sqrt(np.pi)) < 1e-12, f"{even:.2f} Planck lengths, for the known kinds and this cut. An order of magnitude, no result")
print(f"      from waves longer than 1e-19 m alone: {blur(1e-19):.0e} Planck lengths")
check("Row 'spots' uses the factor f: its '1 part in 1600' is f/1680", abs(1 / (1 / (4 * 2e11) / 2.1e-9) - 1680) < 1)

print(f"\n{sum(results)}/{len(results)} passed")
sys.exit(0 if all(results) else 1)
