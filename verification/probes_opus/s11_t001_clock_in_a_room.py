"""Sprint 11, turn 1. How large must a room be to hold one clock? Gravity counted in.

Units: hbar = c = k = G = 1. A room with dark energy alone has radius L and S = pi L^2 (nats).

Part 1  Holes in a room, exactly. How much a viewpoint can remember.
Part 2  How many ticks: told apart, and not taken back.
Part 3  How fine the ticks are. Three demands, three powers.
Part 4  Loads and atoms: Festina Lente and weak gravity.
Part 5  A small room with a clock in it, and one with atoms in it.
Part 6  All these bounds point the same way.

Run:  python -B -X utf8 -W error s11_t001_clock_in_a_room.py
"""
import math

import numpy as np
import sympy as sp
from scipy.optimize import linprog

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


pi, ln = math.pi, math.log

print("--- 1. Holes in a room")
r, L, M = sp.symbols("r L M", positive=True)
f = 1 - 2 * M / r - r ** 2 / L ** 2
nariai = {r: L / sp.sqrt(3), M: L / (3 * sp.sqrt(3))}
check("The heaviest hole in a room has M = L/(3 sqrt 3), and its edge meets the edge of the room at L/sqrt 3", sp.simplify(f.subs(nariai)) == 0 and sp.simplify(sp.diff(f, r).subs(nariai)) == 0)


def edges(x):
    """Radii of the hole and of the room, in units of L, for M = x times the heaviest."""
    a = math.acos(-x) / 3
    return 2 / math.sqrt(3) * math.cos(a + 4 * pi / 3), 2 / math.sqrt(3) * math.cos(a)


xs = np.linspace(1e-3, 1 - 1e-9, 4001)
hole, room = np.array([edges(x) for x in xs]).T
mass = xs / (3 * math.sqrt(3))
check("The radii solve f = 0", max(np.abs(y - y ** 3 - 2 * mass).max() for y in (hole, room)) < 1e-14)
check("The hole's share of S grows with M, up to 1/3", (np.diff(hole ** 2) > 0).all() and abs(hole[-1] ** 2 - 1 / 3) < 1e-4)
check("Hole and room together never have more than the empty room, and at least 2/3 of it", ((hole ** 2 + room ** 2) < 1).all() and (np.diff(hole ** 2 + room ** 2) < 0).all() and abs(hole[-1] ** 2 + room[-1] ** 2 - 2 / 3) < 1e-6)
check("A hole is always larger than 2M: f = 0 gives r - 2M = r^3/L^2", sp.simplify((r - 2 * M - r ** 3 / L ** 2) / r - f) == 0 and (hole > 2 * mass).all())
print("       So whoever remembers K bits needs  S >= 3 ln2 K = 2.08 K.  Ground: it could fall into a hole of the same mass, and order never grows back.")
g = 2
c = 4 / 3 * (pi ** 2 * g / 30) ** 0.25 * (4 * pi / 3) ** 0.25 * 3 ** -0.375 * (3 * math.sqrt(3)) ** -0.75
print(f"       With warm light and no hole: K ln2 < {c:.3f} (S/pi)^(3/4), so S > {pi * (ln(2) / c) ** (4 / 3):.1f} K^(4/3). An estimate, without the pull of the light on itself.")

print("--- 2. How many ticks")
print("       N moments told apart take N states: S >= 3 ln N.  A counter is cheap.")
eps = 1e-3
print(f"       N steps not taken back, each wrong with odds e: S >= (3/2) N ln((1-e)/e), at e = {eps}: {1.5 * ln((1 - eps) / eps):.1f} N.  Ground: S - S(room with M) <= 2S/3 is all the order there is to spend.")
check("The order there is to spend is at most 2/3 of S", ((1 - room ** 2) <= 2 / 3 + 1e-9).all() and abs(1 - room[-1] ** 2 - 2 / 3) < 1e-4)

print("--- 3. How fine")


def least_energy(N, fine=60):
    """Least mean energy (tick = 1) for which N moments in a row are told apart for sure. Only E mod 2 pi enters the condition."""
    th = 2 * pi * np.arange(N * fine) / (N * fine)
    A = np.vstack([np.ones_like(th)] + [h(k * th) for k in range(1, N) for h in (np.cos, np.sin)])
    s = linprog(th, A_eq=A, b_eq=[1] + [0] * (2 * N - 2), bounds=(0, None), method="highs")
    return s.fun


gap = max(abs(least_energy(N) - pi * (N - 1) / N) for N in range(2, 13))
check("N moments in a row, told apart for sure, take E >= pi (1 - 1/N) / tick (Margolus and Levitin)", gap < 1e-8, f"N = 2 to 12 by linear programming, largest misfit {gap:.0e}")
A3 = 3 * math.sqrt(3) * pi ** 2
B3 = 2 * pi ** 2
C3 = pi * math.sinh(2)
print(f"       n = L/tick is how many ticks go into one crossing of the room. For long counts (1 - 1/N = 1):")
print(f"       3a  Any clock lighter than the heaviest hole:                       S >= 3 sqrt3 pi^2 n = {A3:.1f} n")
print(f"       3b  Its parts must hear of each other within a tick, and no hole:   S >  2 pi^2 n^2     = {B3:.1f} n^2")
print(f"       3c  It is free, and its place stays known to a tick for one L:      S >  pi sinh(2) n^3 = {C3:.1f} n^3")
t, w, x0, m = sp.symbols("t w x0 m", positive=True)
spread = x0 ** 2 * sp.cosh(t / L) ** 2 + (L / (2 * m * x0)) ** 2 * sp.sinh(t / L) ** 2
best = sp.solve(sp.diff(spread, x0), x0)[0]
check("In a room with dark energy a free thing spreads at least by (L/2M) sinh(2t/L)", sp.simplify((spread.subs(x0, best) - L / (2 * m) * sp.sinh(2 * t / L)).rewrite(sp.exp)) == 0 and sp.limit(L / 2 * sp.sinh(2 * t / L), L, sp.oo) == t)
S0 = pi * (math.sqrt(3 / 1.1056e-52) / 1.616255e-35) ** 2
print(f"       Our room, with dark energy alone: S = {S0:.2e}. Turned round, n is at most {S0 / A3:.1e}, {math.sqrt(S0 / B3):.1e}, {(S0 / C3) ** (1 / 3):.1e}")
check("Nobody gets 10^122 out of a small number here: with n = 1000 the strongest of the three asks for less than 10^11", C3 * 1e9 < 2e10 < 1e11)

print("--- 4. Loads and atoms")
print("       An atom held by the load and not by gravity has G m1 m2 < alpha, so its lighter part has G m^2 < alpha. No conjecture is needed for that.")
a, G, m, MP, H, gg = sp.symbols("alpha G m M_P H g", positive=True)
S = sp.pi / (G * H ** 2)
units = {MP: 1 / sp.sqrt(8 * sp.pi * G), gg: sp.sqrt(4 * sp.pi * a)}
E = sp.symbols("E", positive=True)
field = sp.solve(E ** 2 / (2 * gg ** 2) - 3 * MP ** 2 * H ** 2, E)[0]
check("The strongest field in a room is sqrt6 g M_P H: its energy is that of the dark energy", sp.simplify(field - sp.sqrt(6) * gg * MP * H) == 0)
Hmax = sp.solve(m ** 2 - sp.sqrt(6) * gg * MP * H, H)[0].subs(units)
check("Festina Lente says S >= 3 pi alpha / (G m^2)^2 for the lightest loaded thing", sp.simplify(S.subs(H, Hmax) - 3 * sp.pi * a / (G * m ** 2) ** 2) == 0)
check("Weak gravity, m <= sqrt2 g M_P, is G m^2 <= alpha", sp.simplify((2 * gg ** 2 * MP ** 2).subs(units) - a / G) == 0)
check("The two together: S >= 3 pi / alpha", sp.simplify((3 * sp.pi * a / (G * m ** 2) ** 2).subs(m, sp.sqrt(a / G)) - 3 * sp.pi / a) == 0, f"{3 * pi * 137.036:.0f} at 1/137")
check("Atoms held by the load, and by more than H: S >= 4 pi / alpha^5", sp.simplify(S.subs(H, a ** 2 * m / 2).subs(m, sp.sqrt(a / G)) - 4 * sp.pi / a ** 5) == 0, f"{4 * pi * 137.036 ** 5:.1e} at 1/137, {4 * pi / 0.3 ** 5:.0f} at 0.3")
al, Gme = 1 / 137.036, (0.51099895e-3 / 1.220890e19) ** 2
Se = 3 * pi * al / Gme ** 2
check("With the mass of the electron put in, Festina Lente asks for 10^88", 2e88 < Se < 2.5e88, f"{Se:.2e}, our room has {S0:.1e}")
mev = math.sqrt(math.sqrt(3 * pi * al / S0)) * 1.220890e28
print(f"       Turned round: in our room nothing loaded may be lighter than {mev * 1e3:.1f} meV. The electron is {0.511e6 / mev:.0e} times heavier.")
print(f"       A body of B atoms that gravity does not crush has B^(2/3) < alpha/(G mp^2). With Festina Lente: S > (3 pi/alpha) B^(4/3). At B = 10^27: {3 * pi / al * 1e36:.0e}. An estimate.")

print("--- 5. Small rooms")
S1 = 1e4
R = math.sqrt(S1 / pi)
tick, size, Mc, N = 10.0, 8.0, 2.0, 64
margins = {"lighter than the heaviest hole": R / (3 * math.sqrt(3)) / Mc, "larger than its own hole": size / (2 * Mc), "larger than its Compton length": size * Mc, "hears itself within a tick": tick / size,
           "energy for the ticks": Mc / (pi * (1 - 1 / N) / tick), "its place stays known for one L": tick ** 2 / (R / (2 * Mc) * math.sinh(2)), "steps above the warmth of the room": 2 * pi / (N * tick) * 2 * pi * R,
           "remembers the count": S1 / (3 * ln(N)), "steps not taken back": S1 / (1.5 * N * ln((1 - eps) / eps)), "fits in the room": R / size, "weak bending at its surface": size ** 3 / Mc}
check(f"A room with S = 10^4 (L = {R:.0f} Planck lengths) can hold a clock with {N} ticks, {R / tick:.1f} to a crossing", all(v > 1 for v in margins.values()), "margins " + ", ".join(f"{k} {v:.1f}" for k, v in margins.items()))
S2 = 1e14                                                                          # two kinds of equal mass and opposite load, each kept by itself
R2, me = math.sqrt(S2 / pi), 0.5 * math.sqrt(al)
atoms = {"held by the load and not by gravity": al / me ** 2, "Festina Lente": S2 / (3 * pi * al / me ** 4), "bound by more than H": al ** 2 * me / 4 * R2, "smaller than the room": R2 * al * me / 2}
check("A room with S = 10^14 can hold atoms at alpha = 1/137", all(v > 1 for v in atoms.values()), "margins " + ", ".join(f"{k} {v:.1f}" for k, v in atoms.items()))
print(f"       Ours is {math.log10(S0 / S2):.0f} powers of ten larger than that, and {math.log10(S0 / S1):.0f} larger than the first.")

print("--- 6. One way only")
rng = np.random.default_rng(11)


def holds(S, p):
    K, n, N, al, q, B = p
    return (S >= 3 * ln(2) * K and S >= 1.5 * N * ln((1 - eps) / eps) and S >= C3 * n ** 3 and S >= B3 * n ** 2 and S >= A3 * n and S >= 3 * pi * al / q ** 2 and S >= 4 * pi / (al ** 4 * q) and S >= 3 * pi / al * B ** (4 / 3))


bad = 0
for _ in range(20000):
    p = [10 ** rng.uniform(0, 6), 10 ** rng.uniform(0, 6), 10 ** rng.uniform(0, 6), 10 ** rng.uniform(-3, 0), 10 ** rng.uniform(-20, -3), 10 ** rng.uniform(0, 9)]
    s1, s2 = np.sort(10 ** rng.uniform(0, 60, 2))
    bad += holds(s1, p) and not holds(s2, p)
check("Whatever fits in a room fits in every larger one: no bound here ever says that a room is too large", bad == 0)

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
