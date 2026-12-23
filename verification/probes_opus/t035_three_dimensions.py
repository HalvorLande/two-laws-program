"""Turn 35 (Opus). Why three space dimensions, without using atoms?

Premise S ("one scale"): C supplies one length, the Planck length. Every other coupling is that
length to the right power, times a number of order one. No second scale is put in by hand.
For masses this premise fails in our world (Higgs mass, Lambda), so it is used for charges only.

A. Charges in d dimensions: the strength at temperature T is (T l)^(d - 3). Against it runs the
   expansion, or collapse, of a gas: (T l)^((d - 1)/2). Hard collisions keep up only if d < 11/3.
B. How often does a charge collide from now to eternity? Without end for d = 3, a finite number
   for d >= 5. For d = 4 soft collisions are exactly on the border.
C. Scales far below the Planck scale come for free only in d = 3.
D. Room per unit of energy: a black hole has S ~ M^((d - 1)/(d - 2)), most for d = 3.
E. Extended charges: a loophole in d = 5.
F. Audit of turn 34: electrons on a honeycomb pass for each momentum, and fail for all together.

Units: hbar = c = G = 1, so l = 1. Run:
python -B -X utf8 -W error verification/probes_opus/t035_three_dimensions.py
"""
import math
from fractions import Fraction as Fr

import numpy as np
from scipy.integrate import quad
from scipy.special import zeta

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


# ---------------------------------------------------------------- A
print("A. Powers of the temperature")


def powers(d, form=1):
    """Exponents of T for: coupling, hard rate, expansion, both from dimensions alone.

    form = 1: charges are points. The action has weight 1/e^2, so [e^2] = length^(d - 3)."""
    d = Fr(d)
    coupling = d - 3
    hard = d + 2 * coupling - (d - 1)                    # density x coupling^2 x (wavelength)^(d - 1)
    expansion = ((d - 1) - (d - 1) + (d + 1)) / 2        # sqrt(G rho), G fixed, rho ~ T^(d + 1)
    return coupling, hard, expansion


for d in range(3, 8):
    c, r, h = powers(d)
    print(f"      d = {d}: coupling T^{c}, collisions T^{r}, expansion T^{h}, ratio T^{r - h}")
ratio = lambda d: powers(d)[1] - powers(d)[2]
border = Fr(3) + (0 - ratio(3)) / (ratio(4) - ratio(3))
check("as the gas cools, hard collisions gain on the expansion only for d < 11/3",
      border == Fr(11, 3) and ratio(border) == 0 and ratio(3) < 0 < ratio(4), f"ratio {ratio(3)} for d = 3, +{ratio(4)} for d = 4")
gravity = [d + 2 * (d - 1) - (d - 1) - Fr(d + 1, 2) for d in range(3, 9)]
# Correction, turn 43: gentle scattering of massive matter does keep up in d = 3, see t043.
check("hard collisions of massless particles by gravity alone never keep up, in any dimension", all(g > 0 for g in gravity), f"{gravity[0]} for d = 3")


# ---------------------------------------------------------------- B
print("\nB. Collisions from now to eternity")
KINDS = 10
sphere = lambda d: 2 * math.pi**(d / 2) / math.gamma(d / 2)
density = lambda d, t: KINDS * sphere(d) / (2 * math.pi)**d * math.gamma(d) * zeta(d) * t**d
heat = lambda d, t: KINDS * sphere(d) / (2 * math.pi)**d * math.gamma(d + 1) * zeta(d + 1) * t**(d + 1)
expand = lambda d, t: math.sqrt(16 * math.pi * heat(d, t) / (d * (d - 1)))
screen2 = lambda d, t: 2 * KINDS * sphere(d) / (2 * math.pi)**d * math.gamma(d - 1) * zeta(d - 1) * t**(d - 1)


def collide(d, t, soft):
    """Rate of collisions per charge, with e^2 = 1 in Planck units. Soft ones reach down to the screening length."""
    low, m2 = (0.0, screen2(d, t)) if soft else (t, 0.0)
    area = quad(lambda x: math.exp(x * (d - 1)) / (math.exp(2 * x) + m2)**2,
                math.log(low) if low else 0.5 * math.log(m2) - 25, math.log(3 * t), limit=200)[0]
    return density(d, t) * sphere(d - 1) / (2 * math.pi)**(d - 1) * area


def slope(f, t=1e-12):
    return math.log(f(t * 1.01) / f(t / 1.01)) / math.log(1.01**2)


hard = {d: slope(lambda t: collide(d, t, False) / expand(d, t)) for d in range(3, 7)}
soft = {d: slope(lambda t: collide(d, t, True) / expand(d, t)) for d in range(3, 7)}
check("the powers in A come out of the explicit rates", all(abs(hard[d] - float(ratio(d))) < 1e-6 for d in hard),
      ", ".join(f"{v:.2f}" for v in hard.values()))
check("with soft collisions included, d = 4 sits exactly on the border",
      abs(soft[3] + 1) < 1e-3 and abs(soft[4]) < 1e-3 and soft[5] > 1.9 and abs(soft[6] - 3.5) < 0.01,
      ", ".join(f"{v:.2f}" for v in soft.values()))


def total(d, start, end, soft=True):
    """Collisions per charge while the gas cools from start to end."""
    return quad(lambda x: collide(d, math.exp(x), soft) / expand(d, math.exp(x)), math.log(end), math.log(start), limit=200)[0]


start = 0.1
rows = {d: [total(d, start, start * 10.0**-k) for k in (2, 4, 8, 12)] for d in range(3, 7)}
for d, row in rows.items():
    print(f"      d = {d}: collisions after cooling by 10^2, 10^4, 10^8, 10^12: " + ", ".join(f"{x:.2g}" for x in row))
check("d = 3: no end, and ever more of them", rows[3][3] > 1e3 * rows[3][2] > 1e6 * rows[3][1] / 10)
check("d = 4: no end either, but only the same number for each factor of cooling",
      abs((rows[4][3] - rows[4][2]) / (rows[4][2] - rows[4][1]) - 1) < 0.01, f"{(rows[4][3]-rows[4][2])/4:.2f} per factor of ten")
check("d = 5 and 6: practically all over at the start, and less than one in all eternity",
      all(rows[d][3] < 1 and rows[d][3] / rows[d][0] - 1 < 1e-3 for d in (5, 6)), f"{rows[5][3]:.1e} and {rows[6][3]:.1e}")


# ---------------------------------------------------------------- C
print("\nC. Where do scales far below the Planck scale come from?")
ALPHA, B0 = 1 / 49.0, 7.0
log_gap = 2 * math.pi / (B0 * ALPHA)
check("d = 3: a coupling of 1/49 at the Planck scale becomes strong 19 to 20 powers of ten below it, as for protons",
      18.5 < log_gap / math.log(10) < 20.5, f"10^{log_gap/math.log(10):.1f}")


def grows(d, alpha=0.3):
    """Does the strength alpha (E l)^(d - 3) reach one at some energy below the Planck scale?"""
    return any(alpha * e**(d - 3) >= 1 for e in np.logspace(-30, 0, 200))


check("d >= 4: the strength only falls with falling energy, so nothing becomes strong at a lower scale",
      not any(grows(d) for d in (4, 5, 6)))
check("d = 2: it becomes strong at once, close to the Planck scale itself",
      grows(2) and max(e for e in np.logspace(-30, 0, 2000) if 0.3 / e >= 1) > 0.1)


# ---------------------------------------------------------------- D
print("\nD. Room per unit of energy")


def hole(d, r):
    """Mass, entropy and temperature of a black hole in d space dimensions (Tangherlini)."""
    return (d - 1) * sphere(d) * r**(d - 2) / (16 * math.pi), sphere(d) * r**(d - 1) / 4, (d - 2) / (4 * math.pi * r)


ok = True
for d in range(3, 8):
    (m1, s1, _), (m2, s2, _), (_, _, t) = hole(d, 1 - 1e-5), hole(d, 1 + 1e-5), hole(d, 1.0)
    ok &= abs((s2 - s1) / (m2 - m1) * t - 1) < 1e-8
check("the formulas obey dS = dM / T", ok)
room = {d: math.log(hole(d, 1e10)[1] / hole(d, 1e9)[1]) / math.log(hole(d, 1e10)[0] / hole(d, 1e9)[0]) for d in range(3, 8)}
check("S grows as M^((d - 1)/(d - 2)): the square for d = 3, and less in every higher dimension",
      all(abs(v - (d - 1) / (d - 2)) < 1e-9 for d, v in room.items()) and max(room, key=room.get) == 3,
      ", ".join(f"{v:.2f}" for v in room.values()))
sun = 9.137e37


def entropy_of(d, m):
    r = (16 * math.pi * m / ((d - 1) * sphere(d)))**(1 / (d - 2))
    return hole(d, r)[1]


check("one solar mass holds 1e77 nats in d = 3, but only 3e57 in d = 4 and 1e51 in d = 5",
      all(abs(entropy_of(d, sun) / v - 1) < 0.3 for d, v in ((3, 1.05e77), (4, 3e57), (5, 1.2e51))),
      ", ".join(f"{entropy_of(d, sun):.0e}" for d in (3, 4, 5)))


# ---------------------------------------------------------------- E
print("\nE. The loophole: charges that are not points")
free = [(p, d) for p in range(1, 5) for d in range(1, 11) if Fr(2 * (p + 1) - (d + 1), 2) == 0]
check("a force between p-1 dimensional objects has no scale only for d = 2 p + 1",
      free == [(1, 3), (2, 5), (3, 7), (4, 9)], "points: 3, strings: 5, membranes: 7")


# ---------------------------------------------------------------- F
print("\nF. Audit of turn 34: electrons on a honeycomb")


def commutes(h, j, modes=60, points=16384):
    """Commutator of the linear energy with the exact vacuum behind a cut. Bonds alternate h, j, h, j, ..."""
    p = 2 * np.pi * np.arange(points) / points
    s = h - j * np.exp(-1j * p)
    g = np.fft.ifft(s / np.abs(s)).real
    n = np.arange(modes // 2)
    gamma = np.zeros((modes, modes))
    gamma[np.ix_(2 * n, 2 * n + 1)] = g[np.subtract.outer(n, n)]
    gamma -= gamma.T
    w = np.diag([i * (h if i % 2 else j) for i in range(1, modes)], 1)
    w = w - w.T
    return np.abs((w @ gamma - gamma @ w)[:modes - 2, :modes - 2]).max()


def agm(a, b):
    while abs(a - b) > 1e-15 * a:
        a, b = (a + b) / 2, math.sqrt(a * b)
    return a


kys = (0.0, 0.8, 1.5, 2.7)
bond = lambda q: 2 * math.cos(q / 2)
check("for each momentum along the cut, the vacuum is exactly thermal with a linear weight",
      all(commutes(1.0, bond(q)) < 1e-9 for q in kys), f"commutator {max(commutes(1.0, bond(q)) for q in kys):.0e}")
temps = [2 * math.pi / agm(1.0, bond(q)) for q in kys]
check("but the temperatures differ, so there is no single price per area: same verdict, other reason",
      max(temps) / min(temps) > 1.5, ", ".join(f"{t:.2f}" for t in temps))
mid = [0.5, 1.25, 2.0, 2.75]
check("the middles of the bonds lie equally spaced behind a zigzag cut, so the linear weight is the natural one",
      np.ptp(np.diff(mid)) == 0 and [(a + b) / 2 for a, b in ((0, 1), (1, 1.5), (1.5, 2.5), (2.5, 3))] == mid)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
