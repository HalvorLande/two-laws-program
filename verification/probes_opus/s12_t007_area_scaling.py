"""Sprint 12, turn 7 (Opus). Target J3: does the squared spread of an edge grow like its area? First half of row 'jitter'.

Part 1  The light sheet: energy at two places does not vary together. For every field theory. What "a boost would change it" is true of.
Part 2  The same on a time slice, and why the order of limits matters.
Part 3  A round edge, on a lattice.
Part 4  Row G alone: three rooms that obey it, with three kinds of growth.
Part 5  The whole has no spread. The edge has.
Part 6  My mistake with -34/3, worked out again.
Part 7  Numbers.

Run:  python -B -X utf8 -W error s12_t007_area_scaling.py
"""
import itertools
import sys

import numpy as np
import sympy as sp
from scipy.integrate import quad

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def spread(p, x):
    p, x = np.asarray(p, float), np.asarray(x, float)
    return p @ (x - p @ x) ** 2


print("--- 1. The light sheet u = 0")
u, v, r, a, lam = sp.symbols("u v r a lambda", real=True)
# coordinates (u, v, x, y), ds^2 = -2 du dv + dx^2 + dy^2. Turn that keeps the sheet: x -> x + a u, v -> v + a x + a^2 u / 2
g = sp.Matrix([[0, -1, 0, 0], [-1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
N = sp.Matrix([[1, 0, 0, 0], [a ** 2 / 2, 1, a, 0], [a, 0, 1, 0], [0, 0, 0, 1]])
along = sp.Matrix([0, 1, 0, 0])
moved = N * sp.Matrix([0, v, r, 0])
check("There is a move of space and time that keeps the sheet and shifts one place against the other along the light", sp.simplify(N.T * g * N - g) == sp.zeros(4) and moved == sp.Matrix([0, v + a * r, r, 0]))
check("It leaves T_vv alone, and a boost multiplies T_vv by lambda^-2. So <T_vv T_vv> at r > 0 cannot depend on the shift, and must be lambda^-4 times itself: zero", N * along == along)
pos = sp.Matrix([u, v, r, 0])
low = (g * pos).subs(u, 0)
check("Same by counting tensors: every term has g_vv or x_v, and both are zero there. No conformal symmetry is used", (along.T * g * along)[0] == 0 and low[1] == 0)
print("      The integrated k = 2 pi int v T_vv dv has weight 0. For k a boost changes nothing. Gemini is right on that")

print("--- 2. On a time slice")
# k(place) = 2 pi int_0^X x T00 dx. <T00 T00> = (3/4) C_T / s^8. In units of 3 pi^2 C_T.


def together(X, r=1.):
    """int_0^X int_0^X x x' / ((x-x')^2 + r^2)^4. With d = x - x', the sum over the middle is done by hand."""
    f = lambda d: 2 * ((X - d) ** 3 / 3 + d * (X - d) ** 2 / 2) / (d * d + r * r) ** 4
    return quad(f, 0, X, limit=300, points=[min(1., X / 2)], epsabs=0, epsrel=1e-10)[0]


vals = {X: together(X) for X in (.01, .1, 1., 10., 100., 1000.)}
print("      two places at r = 1, slice of length X:", ", ".join(f"{k:g}: {x:.3g}" for k, x in vals.items()))
check("Short stretches: the two places come apart like X^4. A finite stretch of light sheet is a boosted slice with X -> 0. So: zero", abs(vals[.01] / (.01 ** 4 / 4) - 1) < 1e-3)
check("Long stretches: it grows like X^3 without end. So 'pi^2 C_T/(24 r^4)' is not how two places vary together", abs(vals[1000.] / (1e9 / 3 * 5 * np.pi / 16) - 1) < 5e-3, f"at X = 1000 it is {vals[1000.] * 72:.1e} times that")
both = quad(lambda s: s ** 3 / 6 / (s * s + 1) ** 4, 0, np.inf)[0]
check("That number is <k(0) k(r)> with one place on each side of the edge. It may be used after summing over the edge, since only the whole K - K' kills the empty state", abs(both - 1 / 72) < 1e-12)
total = quad(lambda r_: 2 * np.pi * r_ * quad(lambda s: s ** 3 / 6 / (s * s + r_ * r_) ** 4, 1, np.inf)[0], 0, 60, limit=200)[0]
check("Summed over the edge, with s > cut: pi/36 per area and cut^2, as in turn 1. It converges at large r, so the sum grows like the area", abs(total / (np.pi / 36) - 1) < 1e-3)

print("--- 3. A round edge")


def ball(N, cuts, top):
    out = np.zeros((len(cuts), 2))
    j = np.arange(1, N + 1.)
    d0 = ((j + .5) ** 2 + (j - .5) ** 2 * (j > 1)) / j ** 2
    o = -(j[:-1] + .5) ** 2 / (j[:-1] * j[1:])
    for l in range(top):
        w, q = np.linalg.eigh(np.diag(d0 + l * (l + 1) / j ** 2) + np.diag(o, 1) + np.diag(o, -1))
        X, P = (q / np.sqrt(w)) @ q.T / 2, (q * np.sqrt(w)) @ q.T / 2
        for i, c in enumerate(cuts):
            nu = np.sqrt(np.maximum(np.linalg.eigvals(X[:c, :c] @ P[:c, :c]).real, .25))
            m = nu[nu > .5 + 1e-11] - .5
            e = np.log((m + 1) / m)
            out[i] += (2 * l + 1) * np.array([((m + 1) * np.log(m + 1) - m * np.log(m)).sum(), (m * (m + 1) * e ** 2).sum()])
    return out


cuts = np.array([8, 12, 16, 20])
b = ball(48, cuts, 700)
R = cuts + .5
per = b / R[:, None] ** 2
print("      S/R^2:", per[:, 0].round(4), " C/R^2:", per[:, 1].round(4), " C/S:", (b[:, 1] / b[:, 0]).round(3))
check("On a round edge C grows like the area, with a fixed cut", np.ptp(per[:, 1]) / per[:, 1].mean() < .01 and abs(per[:, 0].mean() - .295) < .01, "S/R^2 = 0.295 is Srednicki's")
check("And C/S is that of the flat edge cut only across, 5.02", abs(b[-1, 1] / b[-1, 0] - 5.02) < .1)

print("--- 4. Row G alone: p(m) = W(m)/D, ln W = area")


def room(kind, n):
    """n equal pieces of edge. Each arrangement m has W(m) ways. Returns mean and spread^2 of ln W."""
    if kind == "each piece has its own":
        W = np.array([np.prod(c) for c in itertools.product((2, 3), repeat=n)], float)
    elif kind == "one thing in the room":
        W = 3. ** n * np.array([1, 1 / 3])
    else:
        W = np.full(2 ** n, 3. ** n)
    p = W / W.sum()
    return p @ np.log(W), spread(p, np.log(W)), abs(spread(p, np.log(W)) - spread(p, -np.log(p)))


ns = (2, 4, 8)
rows = {k: [room(k, n) for n in ns] for k in ("each piece has its own", "one thing in the room", "all alike")}
for k, x in rows.items():
    print(f"      {k}: mean {[round(y[0], 2) for y in x]}, spread^2 {[round(y[1], 4) for y in x]} for {ns} pieces")
grow = {k: x[2][1] / x[0][1] if x[0][1] > 1e-12 else 0. for k, x in rows.items()}
check("All three obey G, and the price goes like the area in all. The spread^2 grows like the area, not at all, or is zero", abs(grow["each piece has its own"] - 4) < 1e-9 and abs(grow["one thing in the room"] - 1) < 1e-9 and rows["all alike"][2][1] < 1e-20
      and max(y[2] for x in rows.values() for y in x) < 1e-12)
check("So G and J do not give the growth. What gives it is that the waves near the edge are many and independent", grow["one thing in the room"] < 1.0001 < grow["each piece has its own"])

print("--- 5. The whole, and the edge")
# what is in the room: levels h with g ways; a clock with energy x >= 0; the edge has e^(S0 - h - x) ways. All ways alike.
h, gh = np.array([0., .7, 1.1, 2.5, 4.]), np.array([1, 2, 2, 5, 9.])
dx = .002
x = np.arange(0, 45, dx) + dx / 2
W = np.exp(-np.add.outer(h, x))                                                    # relative to e^S0
p = gh[:, None] * W * dx
D = p.sum()
p /= D
area = -np.add.outer(h, x)
ph = gh * np.exp(-h)
ph /= ph.sum()
check("With a clock in the room: spread^2 of the edge = that of the waves + 1 from the clock", abs(spread(p.ravel(), area.ravel()) - spread(ph, h) - 1) < 1e-3, f"{spread(p.ravel(), area.ravel()):.4f} = {spread(ph, h):.4f} + 1")
surprise = -(np.log(p / (gh[:, None] * W * dx)))                                   # odds of one way of everything together
check("And the whole has none: every way of waves, clock and edge together has the same odds", np.ptp(surprise) < 1e-10, "this is the zero of Chandrasekaran, Longo, Penington and Witten. It is about K, not about the area")

print("--- 6. The logs of turn 4 again")
t, n = sp.symbols("t n", positive=True)
Q = sp.Rational


def z(chi):
    ser = sp.series(chi, t, 0, 3).removeO()
    return sp.expand(sp.expand(ser * (n / t + t / (12 * n) - t ** 3 / (720 * n ** 3))).coeff(t, 0))


bulk = z((10 * sp.exp(-3 * t) - 6 * sp.exp(-4 * t)) / (1 - sp.exp(-t)) ** 3)
edge = z((10 * sp.exp(-2 * t) - 2 * sp.exp(-3 * t)) / (1 - sp.exp(-t)))
S_ = lambda f: (f - n * sp.diff(f, n)).subs(n, 1)
check("Astra is right: ln Z of the waves is -331/45, their S is -61/45, and the edge character gives -16/3 and not -34/3", (bulk.subs(n, 1), S_(bulk), -edge.subs(n, 1)) == (-Q(331, 45), -Q(61, 45), -Q(16, 3)))
check("ln Z adds up to the sphere", bulk.subs(n, 1) - edge.subs(n, 1) == -Q(571, 45))

print("--- 7. Numbers")
lP, Rr = 1.616e-35, 1.7e26
least = lP / (2 * np.pi * Rr)
check("One natural unit of spread moves the radius by 10^-62 Planck lengths", 1e-62 < least < 2e-62, f"{least:.1e}")
f_at = lambda eps: 4 * 283 / 120 / np.pi / eps ** 2                                # f = spread^2 / S, known kinds, cut by volume
print(f"      f for a cut at 1 and 2 Planck lengths: {f_at(1):.1f}, {f_at(2):.2f}. Radius: sqrt(f) x 0.28")
check("Between 'waves as long as the room' and 'waves down to the Planck length' lie 61 powers of ten", 60 < np.log10(np.sqrt(f_at(1)) / 2 / np.sqrt(np.pi) / least) < 62)
A, end = 2.1e-9, 2e11
check("Row 'spots': f parts in 1680", abs(4 * end * A - 1680) < 1e-6)

print(f"\n{sum(results)}/{len(results)} passed")
sys.exit(0 if all(results) else 1)
