"""Sprint 23, turn 4 (Opus). P2: what does it mean that gravity was almost unused, and what kept it unused?

Planck units (hbar = c = G = k = 1). A flat, even room of radius R = 1/H can hold N = pi R^2 (rows J, 7b). The edge itself is left out of what is in it, as in Physics II.

Part 1  Two ceilings for the same contents: heat is full with gravity left out and nearly empty with gravity counted.
Part 2  Holes: what share of the room do they use, and when do they hold more than the heat they were made of?
Part 3  How small a piece of the heat would be better off as a hole? The answer is the share `fill` again.
Part 4  Three locks: chance, pressure, and the size of the seeds.
Part 5  The third lock is n. Late places are the seeds, and their tail is wider than a bell.

Run:  python -B -X utf8 -W error s23_t004_gravity_ceilings.py
"""
import sys
from math import exp, log, pi, sqrt

import numpy as np
from scipy.optimize import brentq
from scipy.special import log_ndtr

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


T_PLANCK, M_PLANCK, M_SUN = 5.391e-44, 2.176e-8, 1.989e30                                    # s, kg, kg


def heat_room(T, g):
    """Radius, energy inside, entropy inside and capacity of a flat room ruled by heat of temperature T."""
    rho = pi ** 2 / 30 * g * T ** 4
    R = sqrt(3 / (8 * pi * rho))
    V = 4 * pi / 3 * R ** 3
    return R, rho * V, 4 * rho / 3 / T * V, pi * R ** 2


def at_time(seconds, g):
    t = seconds / T_PLANCK
    return (3 / (32 * pi * (pi ** 2 / 30) * g)) ** .25 / sqrt(t)


# ---------------------------------------------------------------- 1
print("--- 1. Two ceilings")
T1 = at_time(1, 10.75)
R, E, S, N = heat_room(T1, 10.75)
fill = S / N
check("Row *fill* again: (4/3) T_empty/T, and 8e-23 one second after the start", abs(fill / (4 / 3 / (2 * pi * R) / T1) - 1) < 1e-12 and 7.5e-23 < fill < 8.5e-23, f"{fill:.2e}, T = {T1:.2e}")
# with gravity left out the most open state of energy E in volume V is heat: spread the energy unevenly over cells, or among kinds, and it falls
rng = np.random.default_rng(0)
cells = rng.dirichlet(np.ones(50), 2000) * 50
uneven = (cells ** .75).mean(1)
check("Gravity left out: with this energy and this volume nothing is more open than even heat. Every uneven spread of the energy has less", uneven.max() < 1, f"best of 2000 uneven ones {uneven.max():.3f} of the even one")
check("Gravity counted: the same even heat uses 8e-23 of the room. So 'the matter showed no order' and 'nearly all order was there' are both true, below two different ceilings", 1 - fill > .999999 and uneven.max() < 1 < N / S)
places = 4 * pi / 3 * R ** 3
check("And against a ceiling of ln 2 for every cell of Planck size (row *order* place by place), heat at one second is not 'without order' either: nearly every cell is empty", S / (places * log(2)) < 1e-60, f"{S / (places * log(2)):.0e} of that ceiling used")

# ---------------------------------------------------------------- 2
print("--- 2. Holes")
check("All energy inside the edge is R/2. One hole made of all of it has the radius R and fills the room exactly", abs(E / (R / 2) - 1) < 1e-12 and abs(4 * pi * E ** 2 / N - 1) < 1e-12)
check("A share beta of the energy in holes of m times all of it uses the share beta*m of the room", all(abs(beta / m * 4 * pi * (m * E) ** 2 / N / (beta * m) - 1) < 1e-12 for beta, m in ((.1, .01), (1e-3, .5), (.7, 1e-5))))
turn = brentq(lambda m: 4 * pi * m ** 2 - 4 / 3 * m / T1, 1e-3 / T1, 1 / T1)
check("A hole holds more than the heat it was made of if and only if it is colder than 3/8 of that heat", abs(1 / (8 * pi * turn) / T1 - 3 / 8) < 1e-9, f"at one second: heavier than {turn * M_PLANCK:.1e} kg")
MH = E * M_PLANCK
need = fill * MH / M_SUN
check("At one second: holes of one sun use as much of the room as all heat does, if one part in 10^17 of the energy is in them", 1e-18 < need < 1e-16, f"{need:.1e}; all energy inside the edge is {MH / M_SUN:.1e} suns")

# ---------------------------------------------------------------- 3
print("--- 3. The smallest piece that would be better off as a hole")
# A closed box with energy E: a hole of x E and heat with the rest. S/(4 pi E^2) = x^2 + c (1-x)^(3/4), c = 1/(3 pi E T), T the temperature if all is heat
c_of = lambda x: 8 / 3 * x * (1 - x) ** .25
grid = np.linspace(0, 1, 2000001)
top = grid[c_of(grid).argmax()]
check("A hole can rest in a box of heat only if it has 4/5 of the energy or more (Hawking 1976)", abs(top - .8) < 1e-5, f"{top:.4f}")
xg = brentq(lambda x: x + 8 / 3 * (1 - x) - 8 / 3 * (1 - x) ** .25, .9, .99)
cg = c_of(xg)
gains = [(grid ** 2 + c * (1 - grid) ** .75)[grid > .5].max() > c for c in (cg * 1.001, cg * .999)]
check("It is the most open of all states as soon as E*T passes a fixed number", abs(xg - .97702) < 1e-4 and gains == [False, True], f"E*T > {1 / (3 * pi * cg):.4f}; the hole then has {xg:.4f} of the energy")
Ecrit = 1 / (3 * pi * cg * T1)
check("In parts of all energy inside the edge this smallest piece is fill/1.014. So one number says both how little of the room is used and how small the pieces are that could use it", abs(Ecrit / E * cg / fill - 1) < 1e-9, f"{Ecrit / E:.2e} of the energy, {(Ecrit / E) ** (1 / 3):.1e} of the radius")
ghot = 106.75
Tfull = brentq(lambda T: heat_room(T, ghot)[2] / heat_room(T, ghot)[3] - 1, .01, 1)
r0 = heat_room(Tfull, ghot)
check("Where the heat fills the room (fill = 1) no piece inside the edge would be better off as a hole. There, inside one edge, even heat IS the most open state", 1 / (3 * pi * cg * Tfull) / r0[1] > .98, f"T = {Tfull:.3f} for 106.75 kinds: smallest piece {1 / (3 * pi * cg * Tfull) / r0[1]:.3f} of all")
a = [heat_room(at_time(t, 10.75), 10.75) for t in (1, 100)]
check("After that the room grows like t^2 and what is inside the edge like t^(3/2). The unused part comes from growth, and nothing had to be tidied up", abs(a[1][3] / a[0][3] - 1e4) < 1e-6 and abs(a[1][2] / a[0][2] - 1e3) < 1e-6)

# ---------------------------------------------------------------- 4
print("--- 4. Locks")
lift = lambda M, T, E: 4 * pi * M ** 2 + 4 / 3 * E / T * ((1 - M / E) ** .75 - 1)
big = 1e9
M = np.linspace(0, .2, 400001)[1:] / .1
low = lift(M, .1, big).min()
check("Lock 1, chance. On the way to a hole the count first falls, by 1/(16 pi T^2)", abs(low / (-1 / (16 * pi * .01)) - 1) < 1e-3, f"at one second the odds are exp(-{1 / (16 * pi * T1 ** 2):.0e}), and there are only about exp({4 * log(R / 1):.0f}) places and moments to try")
jeans = sqrt(1 / 3) * sqrt(pi / (3 / (8 * pi)))
check("Lock 2, pressure. In heat a wave falls together only if it is longer than 2.96 R, longer than the room", abs(jeans - sqrt(8) * pi / 3) < 1e-12, f"{jeans:.3f} R. From {(Ecrit / E) ** (1 / 3):.0e} R up to R all pieces would be better off as holes, and are held")
# dust: no pressure. Closed ball with a little more matter: exact motion, and where the straight-line law says 1.686
th = 2 * pi
lin = lambda u: 3 / 5 * (3 / 4 * (u - np.sin(u))) ** (2 / 3)
check("Without pressure (dust) this lock is open, and only the seeds count: a ball falls together when growth like a(t) has brought its seed to 1.686", abs(lin(th) - 1.68647) < 1e-4, f"{lin(th):.5f}")

# ---------------------------------------------------------------- 5
print("--- 5. The seeds are 1/n")


def late(n, m, d):
    """log of the odds that a room with drift n and squared spread 2n per crossing, m crossings before its end, ends more than d crossings late (first passage)."""
    t, L = m + d, m * n
    a1, a2 = (L - n * t) / sqrt(2 * n * t), -(L + n * t) / sqrt(2 * n * t)
    p, q = log_ndtr(a1), L + log_ndtr(a2)
    return p + np.log1p(-np.exp(q - p))


# exact walk with steps of one unit as a referee for the closed form
nn, w = 6., .05                                                                             # n per crossing, piece size
up = 1 / (1 + exp(-w))
per = nn / (w * (2 * up - 1))                                                                # steps per crossing
L = round(1 * nn / w)
odds, steps = np.zeros(6 * L), int(per * 2)
odds[5 * L] = 1                                                                              # distance L below the end, floor far away
for _ in range(steps):
    new = np.zeros_like(odds)
    new[1:] += up * odds[:-1]
    new[:-1] += (1 - up) * odds[1:]
    odds = new
walk = log(odds.sum())
check("The formula for a late end agrees with a walk computed step by step", abs(walk / late(nn, 1, 1) - 1) < .03, f"n = {nn:.0f}, one crossing before the end, one more late: ln odds {walk:.3f} against {late(nn, 1, 1):.3f}")
rate = [late(n, 1, d) / n for n in (4e3, 4e4) for d in (.2, .5, 1.)]
want = [-d * d / 4 / (1 + d) for d in (.2, .5, 1.)]
check("The odds to be late by d go like exp(-n d^2/(4(1+d))) for a place that parted one crossing before. A bell would say exp(-n d^2/4)", all(abs(r / v - 1) < .02 for r, v in zip(rate[3:], want)), ", ".join(f"d = {d}: {r:.4f} n" for d, r in zip((.2, .5, 1.), rate[3:])))
# if a place that is late by about d_c closes in on itself when light has crossed it, holes stay below the heat if odds < fill (all energy inside the edge, m = 1)
bound = {d: brentq(lambda n: late(n, 1, d) - log(fill), 10, 1e5) for d in (.5, 1.)}
check("So if a place that is late by about one half to one crossing becomes a hole, n of a few hundred to about a thousand is enough to keep gravity less used than heat at one second", 300 < bound[1.] < 500 and 800 < bound[.5] < 1400, ", ".join(f"d = {d}: n > {v:.0f}" for d, v in bound.items()) + ". Read off the sky, at far larger lengths: 9.5e8")
print(f"      at n = 9.5e8: ln odds = {late(9.5e8, 1, 1.):.1e}")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
