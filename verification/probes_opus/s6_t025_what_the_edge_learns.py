"""Sprint 6, turn 25. What the edge of the room learns while a mass stands still at one of two places.

Gemini (turn 24) asked for a sentence that a tide which stands still "shears the edge steadily". The number they give is right, the picture is not:
1. A tide that stands still does not pull at the edge at all. Worked out exactly for the edge of a hole in the simplest tide (Einstein's equation, first order).
2. The edge is warm. So a stretch that is put on, held and taken off costs ripples in proportion to the time it is held. On a cold edge it would only be the logarithm.
3. The heat inside the room tells far less than the ripples. A large laboratory or a charge makes more ripples, and still far too few (second fresh reader, turn 25).
4. How the openness of an edge bends: the factor one of row *jitter* holds for edges in empty space, and cannot be read off a hole (the same reader).

Usage: python -B -X utf8 -W error s6_t025_what_the_edge_learns.py
"""
import sys

import numpy as np
import sympy as sp

passed = failed = 0


def check(name, ok, note=""):
    global passed, failed
    passed, failed = passed + bool(ok), failed + (not ok)
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{note}]" if note else ""))


print("--- 1. A tide that stands still")
r, th, ph, v, e = sp.symbols("r theta phi v e")
f, P = 1 - 1 / r, (3 * sp.cos(th) ** 2 - 1) / 2                                       # a hole with its edge at r = 1, and a tide with two bulges
high, wide = r ** 2 * f, r ** 2 - sp.Rational(1, 2)                                    # Regge and Wheeler, standing still, regular at the edge
x = (v, r, th, ph)                                                                    # v runs along the light that falls in
g = sp.zeros(4)
g[0, 0] = -f * (1 + e * high * P)
g[0, 1] = g[1, 0] = -g[0, 0] / f
g[1, 1] = g[0, 0] / f ** 2 + (1 - e * high * P) / f
g[2, 2] = r ** 2 * (1 - e * wide * P)
g[3, 3] = g[2, 2] * sp.sin(th) ** 2
g = g.applyfunc(sp.simplify)


def first(z):
    """Keep what is of order 0 and 1 in the strength e of the tide."""
    z = sp.expand(z)
    return sp.simplify(z.subs(e, 0) + e * sp.diff(z, e).subs(e, 0))


still = g.subs(e, 0).inv().applyfunc(sp.simplify)
inverse = (still - still * (g - g.subs(e, 0)) * still).applyfunc(sp.simplify)
four = range(4)
gam = [[[first(sum(inverse[a, d] * (sp.diff(g[d, b], x[c]) + sp.diff(g[d, c], x[b]) - sp.diff(g[b, c], x[d])) for d in four) / 2) for c in four] for b in four] for a in four]


def bend(a, b, c, d):
    return first(sp.diff(gam[a][b][d], x[c]) - sp.diff(gam[a][b][c], x[d]) + sum(gam[a][c][k] * gam[k][b][d] - gam[a][d][k] * gam[k][b][c] for k in four))


check("The tide obeys Einstein's equation without matter", all(sp.simplify(sum(bend(a, i, a, j) for a in four)) == 0 for i in four for j in range(i, 4)))
low = lambda b: first(sum(g[0, k] * bend(k, b, 0, b) for k in four))
pull = sp.simplify((low(2) - low(3) / sp.sin(th) ** 2) / 2)                             # how it pulls one way and pushes the other, for those who go with the light
check("Right at the edge it does not pull at all, and next to it only by the square of the distance", pull.subs(r, 1) == 0 and sp.simplify(sp.diff(pull, r).subs(r, 1)) == 0 and pull != 0, str(sp.factor(pull)))
check("But the shape of the edge is not round any more", sp.diff(g[2, 2].subs(r, 1), e) != 0)

print("--- 2. The edge is warm")


def ripples(held, warm):
    """Number of ripples, up to a factor, of a stretch that is put on, held for so many crossings / 2 pi, and taken off."""
    w = np.linspace(1e-5, 40, 400_000)
    box = (2 * np.sin(w * held / 2) / w) ** 2 * np.exp(-w ** 2)
    return ((w / np.tanh(np.pi * w) if warm else w) * box).sum() * (w[1] - w[0]) / np.pi


hot, cold = [np.array([ripples(t, z) for t in (20, 40, 80, 160)]) for z in (True, False)]
check("On a warm edge twice the time gives twice the ripples", np.allclose(np.diff(hot) / [20, 40, 80], (hot[1] - hot[0]) / 20, rtol=.01), f"{hot[0]:.1f}, {hot[1]:.1f}, {hot[2]:.1f}, {hot[3]:.1f}")
check("On a cold one each doubling would add the same", np.allclose(np.diff(cold), 2 * np.log(2) / np.pi, rtol=.02), f"{cold[0]:.2f}, {cold[1]:.2f}, {cold[2]:.2f}, {cold[3]:.2f}")

print("--- 3. The heat in the room")
G, hbar, c = 6.674e-11, 1.0546e-34, 2.998e8
R, planck, heavy = 1.6e26, (G * hbar / c ** 3) ** .5, (hbar * c / G) ** .5
m, d = 1e-3, 1.
edge = (m / heavy) ** 2 * (d / R) ** 4
heat = (G * m / (c ** 2 * R)) ** 2 * (d / R) ** 4                                       # one quantum as long as the room, bent by a mass whose laboratory recoils
check("One gram over one metre: ripples 3 x 10^-96 in one crossing, and quanta of the heat 10^-218", abs(edge / 3.2e-96 - 1) < .05 and abs(heat / 3.3e-218 - 1) < .1 and abs(heat / edge / (planck / R) ** 2 - 1) < 1e-6, f"{edge:.1e}, {heat:.1e}")

earth, charge = (m / heavy) ** 2 * (6.37e6 * d / R ** 2) ** 2, (d / R) ** 2 / 137.036
check("With the Earth as its laboratory 1 x 10^-82, and with one electron too many 3 x 10^-55", abs(earth / 1.3e-82 - 1) < .05 and abs(charge / 2.85e-55 - 1) < .05, f"{earth:.1e}, {charge:.1e}")

print("--- 4. How the openness bends")
s = sp.symbols("s", positive=True)


def share(warmth, dims):
    """Spread^2 of the openness over the openness, for an edge of radius 1 in so many dimensions, held at its own warmth. The openness goes like s^(dims - 2)."""
    return sp.simplify((dims - 2) / s / sp.diff(sp.log(warmth), s)).subs(s, 1)


empty = {n: share(((n - 1) * s ** 2 - (n - 3)) / s, n) for n in range(4, 9)}          # f = 1 - s^2 with dark energy above zero, f = s^2 - 1 below. The warmth goes alike
check("In empty space it is one, with dark energy above or below zero, and in any number of dimensions", set(empty.values()) == {1})
check("For a hole it is -2. So there is no bell curve, and nothing can be read off", share(1 / s, 4) == -2)
check("For a large flat hole with dark energy below zero it is 2", share(s, 4) == 2)

print(f"\n{passed}/{passed + failed} checks passed")
sys.exit(bool(failed))
