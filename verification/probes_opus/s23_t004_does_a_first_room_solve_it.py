"""Sprint 23, turn 4 (Opus). P2: does a small, nearly empty, growing first room solve the gravity half of Penrose's riddle, or only move it?

Planck units. H = 1 is the pace of the empty room, so its radius is 1 and it holds N.

Part 1  In an empty room smooth is what most ways look like. In a hot flat one it is not. The sign turns round.
Part 2  What does not become an empty room: too much curvature, too much mass. For even dust the two limits are the same number.
Part 3  A closed room that is uneven in its directions: which starts get away is an open question of the start (Bianchi IX).
Part 4  Nothing is lost, so growth cannot make smooth ways more. Wave by wave, and for the whole.
Part 5  'How likely is long growth?' One set of histories, two moments, two answers that differ by e^(3 x crossings).
Part 6  Three counts side by side.

Run:  python -B -X utf8 -W error s23_t004_does_a_first_room_solve_it.py
"""
import sys
from math import exp, log, pi, sqrt

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# ---------------------------------------------------------------- 1
print("--- 1. The sign turns round")


def edges(M):
    """The two edges of a room with a hole of mass M in it (Schwarzschild - de Sitter)."""
    r = np.sort(np.roots([1, 0, -1, 2 * M]).real)
    return r[1], r[2]


Mmax = 1 / sqrt(27)
Ms = np.linspace(1e-4, Mmax * (1 - 1e-6), 400)
rb, rc = np.array([edges(M) for M in Ms]).T
both = rb ** 2 + rc ** 2
check("With a hole of radius b in it, an empty room (edge c) holds less by exactly the share b c. Hole and edge together, all masses", np.allclose(both, 1 - rb * rc) and both.max() < 1, f"from 1 down to {both[-1]:.4f} for the largest hole, which is 2/3")
odds = lambda N, b: np.interp(b, rb, -N * rb * rc)
check("So if all ways are alike (row *G*), the odds of a hole of radius b are e^(-N b c). In a room of a few units holes are common, in a larger one nearly every way is smooth", odds(3, .5) > -2 and odds(1e4, .01) < -90, f"N = 3, b = 1/2: e^{odds(3, .5):.1f}; N = 10^4, b = 1/100: e^{odds(1e4, .01):.0f}")
fill = 8.13e-23
before = -rb * rc                                                                            # change of the count, in parts of N, when a hole forms
share = np.array([1e-3, .1, 1.])
after = share ** 2 - fill * -np.expm1(.75 * np.log1p(-np.minimum(share, 1 - 1e-16)))        # one hole of this share of all energy, the rest stays heat
check("In a flat room ruled by heat it is the other way round (one second after the start)", before.max() < 0 and (after > 0).all(), f"change of the count: always down before, up by {after[0]:.0e}, {after[1]:.0e}, {after[2]:.0f} of N after, for 0.001, 0.1 and all of the energy")

# ---------------------------------------------------------------- 2
print("--- 2. What does not become an empty room")
# closed even dust: H^2 = 1 + C/a^3 - 1/a^2


def fate(C):
    a = np.linspace(1e-3, 3, 300001)
    return (1 + C / a ** 3 - 1 / a ** 2).min() > 0


Cstar = brentq(lambda C: 1 + C / (1.5 * C) ** 3 - 1 / (1.5 * C) ** 2, .1, 1)
check("A closed even ball of dust that starts small gets away if C = 8 pi rho a^3/3 is above 2/sqrt(27), and falls back if it is below", abs(Cstar - 2 * Mmax) < 1e-12 and fate(Cstar * 1.001) and not fate(Cstar * .999), f"{Cstar:.5f}")
check("With C = 2M this is the same number as the largest hole that fits into an empty room: 1 - 2M/r - r^2 has its double root there", abs(np.polyval([1, 0, -1, 2 * Mmax], 1 / sqrt(3))) < 1e-12, f"M = {Mmax:.5f} R")
check("From outside, the inside of a mass between the two falls back and stays a hole. Growth does not smooth it. It pushes everything else away from it", edges(.1)[0] < edges(.1)[1] and abs(edges(.1)[0] - .2) < .01, f"hole of M = 0.1: radius {edges(.1)[0]:.3f} for good (but for its slow glow)")


def leave(M):
    """How long until somebody who leaves the hole with a little more than enough finds an edge of their own around them, without the hole."""
    r0 = brentq(lambda r: M / r ** 2 - r, 1e-3, 1) * 1.01
    e2 = 1 - 2 * M / r0 - r0 ** 2
    f = solve_ivp(lambda t, y: [y[1], y[0] - M / y[0] ** 2], (0, 12), [r0, 0.], rtol=1e-10, atol=1e-12, events=lambda t, y: y[0] - edges(M)[1])
    return f.t_events[0][0], e2


check("Whoever is not bound to it has lost it from sight after a few crossings", leave(.1)[0] < 5, f"start one percent outside the point of balance: {leave(.1)[0]:.1f} crossings")

# ---------------------------------------------------------------- 3
print("--- 3. Uneven directions")


def nine(x0, shear):
    """Closed room, two directions a and one b. No matter, only the energy of empty space (Lambda = 3)."""
    va, vb = x0[0], x0[1]                                                                    # ln a, ln b
    R3 = 8 * exp(-2 * va) - 2 * exp(2 * vb - 4 * va)
    # H_a = h + s, H_b = h - 2s:  3 h^2 - 3 s^2 + R3/2 = 3
    h2 = 1 + shear ** 2 - R3 / 6
    if h2 <= 0:
        return None
    h = sqrt(h2)

    def f(t, y):
        la, lb, Ha, Hb = y
        K = 2 * Ha + Hb
        pa, pb = 4 * exp(-2 * la) - 2 * exp(2 * lb - 4 * la), 2 * exp(2 * lb - 4 * la)
        return [Ha, Hb, 3 - pa - Ha * K, 3 - pb - Hb * K]

    small = lambda t, y: 2 * y[0] + y[1] + 25
    large = lambda t, y: 2 * y[0] + y[1] - 15
    small.terminal = large.terminal = True
    s = solve_ivp(f, (0, 60), [va, vb, h + shear, h - 2 * shear], events=(small, large), rtol=1e-9, atol=1e-11, method="LSODA")
    la, lb, Ha, Hb = s.y[:, -1]
    R = 8 * exp(-2 * la) - 2 * exp(2 * lb - 4 * la)
    miss = abs(Ha ** 2 + 2 * Ha * Hb + R / 2 - 3) / (Ha ** 2 + Hb ** 2 + 3)
    return ("away" if len(s.t_events[1]) else "back" if len(s.t_events[0]) else "?"), abs(Ha - Hb), miss


table, miss, tidy = {}, 0, 0
for size in (.15, .2, .3, .5):
    row = []
    for tilt in np.linspace(-.6, .6, 7):
        for sh in (-6., -3., -1., 0., 1., 3., 6.):
            r = nine((log(size) + tilt / 3, log(size) - 2 * tilt / 3), sh)
            if r:
                row.append(r[0])
                if r[0] == "away":
                    tidy, miss = max(tidy, r[1]), max(miss, r[2])
    table[size] = (row.count("away"), row.count("back"), len(row))
check("Those that get away become even: the directions differ by less than one part in 10^4 at the end", tidy < 1e-4 and miss < 1e-6, f"at most {tidy:.0e}")
away = [a / n for a, b, n in table.values()]
check("Both fates occur. A small closed room without matter falls back, a larger one gets away, and no clause picks the size", all(a + b == n for a, b, n in table.values()) and away == sorted(away) and away[0] < .1 and away[-1] > .9, "; ".join(f"start size {s}: {a} away, {b} back" for s, (a, b, n) in table.items()) + " (of the starts that expand, on an arbitrary grid)")

# ---------------------------------------------------------------- 4
print("--- 4. Nothing is lost")
# one wave of dust: x = delta, y = a^2 d(delta)/dt. H = 1 at a = 1
grow = lambda a: np.array([[a, a ** -1.5], [a ** 1.5, -1.5 * a ** -1.]])                     # columns: growing, fading. y = a^2 H a d/da, H = a^(-3/2)
step = lambda a: grow(1) @ np.linalg.inv(grow(a))
ai = 1 / 3400
check("One wave in dust: its two numbers move without loss of area, so the growing part grows exactly as much as the other one fades", all(abs(np.linalg.det(grow(a)) / np.linalg.det(grow(1)) - 1) < 1e-9 for a in (.5, .1, ai)))
eps = 1e-4
area = 4 * eps ** 2 * ai ** 2 * ai ** -1.5                                                   # |delta| < eps and |d delta/dt| < eps H at a_i
corner = np.array([[s1 * eps, s2 * eps * ai ** 2 * ai ** -1.5] for s1 in (1, -1) for s2 in (1, -1)]) @ step(ai).T
check("Of all states of one wave that are uneven by up to 1 now, the share that was even to 10^-4 when dust took over is below 10^-9. For many waves these shares multiply", area / 4 < 1e-9 and np.abs(corner).max() < 1, f"{area / 4:.1e} per wave, e^({log(area / 4):.0f} x number of waves)")
rng = np.random.default_rng(1)
D, d = 4096, 16
rule = rng.permutation(D)
at = np.arange(d)
seen = []
for _ in range(50):
    at = rule[at]
    seen.append(len(set(at.tolist())))
check("And for any rule without loss: d ways to be a first room lead to d ways to be a later world, out of D", set(seen) == {d}, "growth moves the riddle from 'why this way among D' to 'why among these d'. It does not make it smaller by counting")

# ---------------------------------------------------------------- 5
print("--- 5. How likely is long growth?")
# Flat even room with one rolling field, V = x^2/2 (mass 1): state (x, v), H^2 = (4 pi/3)(v^2 + x^2). Histories = points on a circle of equal energy
c = sqrt(4 * pi / 3)


def run(th, r0, r1):
    """From energy circle r0 to r1. Returns the angle there (not folded) and the crossings (growth of ln a)."""
    f = lambda t, y: [y[1], -y[0] - 3 * c * np.hypot(y[0], y[1]) * y[1], c * np.hypot(y[0], y[1])]
    e = lambda t, y: np.hypot(y[0], y[1]) - r1
    e.terminal = True
    s = solve_ivp(f, (0, 400), [r0 * np.cos(th), r0 * np.sin(th), 0.], events=e, rtol=1e-12, atol=1e-15, method="DOP853")
    x, v, n = s.y_events[0][0]
    return np.arctan2(v, x), n


# nothing is lost: a^3/H dx dv is kept (H hangs on v, hence the 1/H), so the flow of histories through a circle is a^3 v^2 d(angle)
r0, r1 = 1., .1
rows = []
for th in (.25, .5, .8, 1.1, 2.6, -.3):
    h = 1e-3
    (p1, _), (p2, _), (p, n) = run(th - h, .6, r1), run(th + h, .6, r1), run(th, .6, r1)
    squeeze = abs((p2 - p1 + pi) % (2 * pi) - pi) / (2 * h)
    v0, v1 = .6 * np.sin(th), r1 * np.sin(p)
    rows.append((n, squeeze, exp(-3 * n) * v0 ** 2 / v1 ** 2))
check("Histories with n crossings of growth are squeezed at the later moment by e^(-3n), but for the speeds of the field", all(abs(s / w - 1) < 1e-3 for _, s, w in rows), "; ".join(f"n = {n:.1f}: {s:.2e} ({s / w:.3f} of the law)" for n, s, w in rows))
angles = np.linspace(-pi / 2, pi / 2, 241)[1:-1]
out = np.array([run(t, r0, r1) for t in angles])
far = 4
early = (out[:, 1] > far).mean()
order = np.argsort(angles)
wide = np.abs(np.diff(np.unwrap(out[order, 0])))
late = wide[(out[order, 1][1:] > far) & (out[order, 1][:-1] > far)].sum() / wide.sum()
check("The same histories, even odds on the circle at the start: long growth is common. Even odds on the circle at the end: next to nothing", early > .3 and late < 1e-4, f"more than {far} crossings: {early:.0%} against {late:.0e}")
print("      Even odds at one moment prefer that moment (2a). The weight that no moment prefers is a^3/H dx dv, and it is endless in a. So it gives no odds")

# ---------------------------------------------------------------- 6
print("--- 6. Three counts")
S_heat, S_now, N_now, r, P = 3e88, 1e104, 2e122, .036, 2.1e-9
N_first = 16 / (r * P)
check("If all ways were alike: our world, whatever its start, is one of e^(10^104) in e^(2 x 10^122). A hot smooth start has e^(3 x 10^88) ways, a first room of the size the sky allows has e^(2 x 10^11) or more", N_first < S_heat < S_now < N_now and 1e11 < N_first < 1e12, f"so by counting, starts without a first room win by e^(10^{np.log10(S_heat - N_first):.0f}). The objection is right")
print("      But a viewpoint with one true record is not one of 'all ways alike' (row *ends*). So this count is not ours to use, for a first room or against it")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
