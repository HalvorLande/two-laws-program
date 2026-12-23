"""Turn 43 (Opus). Is a force besides gravity needed to keep settling things?

Turn 35 compared only hard collisions of a massless gas and found that gravity never keeps up. That
misses soft gravitational scattering of massive particles, which reaches as far as they can travel
in one expansion time. Each such scattering carries off a record of where the particle was.

Rate per particle in d space dimensions, with G m^2 / v << 1 (Born):
   rate = n v x integral d^(d-1)q / (2 pi)^(d-1) (g m^2 / (v q^2))^2,  from q = H / v upwards.

A. d = 3: one particle is recorded (3/2) G m^3 v / H times per expansion time. This grows without end.
B. Other dimensions: d = 4 is on the border again, d >= 5 dies out. No charges needed.
C. Limits: massless gas, dark energy, free streaming. Clumps give the same rate, 3 G m^3 v per unit time.
D. Our universe: above which mass, and how sharp?
E. Records that can be read off from positions: (3/2) G M^2 / v in all, only for bodies near the Planck mass.
F. What the other forces add.

Units: hbar = c = 1. Parts A to C and E in Planck units (G = 1), D and F in GeV.
Run: python -B -X utf8 -W error verification/probes_opus/t043_gravity_alone.py
"""
import math

import numpy as np
from scipy.integrate import quad
from scipy.special import j0

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


sphere = lambda d: 2 * math.pi**(d / 2) / math.gamma(d / 2)


pull = lambda d, G=1.0: 8 * math.pi * G * (d - 2) / (d - 1)              # Newton's law: Laplacian of phi = pull x density
matter = lambda d, H, G=1.0: d * (d - 1) * H**2 / (16 * math.pi * G)     # density that goes with the expansion rate H


def records(d, m, H, v, G=1.0):
    """Gravitational scatterings per particle and expansion time, in a world filled with this matter."""
    n = matter(d, H, G) / m
    g = pull(d, G)
    low, high = math.log(H / v), math.log(2 * m * v)
    area = quad(lambda x: math.exp(x * (d - 5)), low, high, limit=200)[0] * sphere(d - 1) / (2 * math.pi)**(d - 1)
    return n * v * (g * m**2 / v)**2 * area / H


# ---------------------------------------------------------------- A
print("A. Three dimensions")
check("Newton's law and the expansion law fit together in every dimension: the braking of a matter world is pull x density / d",
      all(abs(pull(d) * matter(d, 1.0) / d - (d / 2 - 1)) < 1e-12 for d in range(3, 9)) and abs(pull(3) - 4 * math.pi) < 1e-12)
m, v = 1e-19, 1e-3
check("the rate is that of Rutherford's formula: (3/2) G m^3 v / H",
      all(abs(records(3, m, H, v) / (1.5 * m**3 * v / H) - 1) < 1e-6 for H in (1e-55, 1e-61)))
rows = [(H, records(3, m, H, v)) for H in (1e-58, 1e-60, 1e-62, 1e-64)]
print("      a proton-like mass: " + ", ".join(f"H = {H:.0e}: {r:.1e}" for H, r in rows))
check("it grows as the expansion slows, beyond any limit", all(b[1] > 50 * a[1] for a, b in zip(rows, rows[1:])) and rows[-1][1] > 1)
check("the scattering is weak, as the formula requires", m**2 / v < 1e-30, f"G m^2 / v = {m**2/v:.0e}")


# ---------------------------------------------------------------- B
print("\nB. Other dimensions")


def power(d, streaming):
    """How the number per expansion time changes with the size a of the world: exponent of a."""
    size = 1e8
    f = lambda a: records(d, 1e-3, 1e-20 * a**(-d / 2), 0.1 / a if streaming else 0.1)
    return math.log(f(size * 1.1) / f(size / 1.1)) / math.log(1.21)


fixed = {d: power(d, False) for d in range(3, 8)}
free = {d: power(d, True) for d in range(3, 6)}
check("fixed speeds (matter in clumps): exponents 3/2, 0, about -5/2, -3, -7/2",
      abs(fixed[3] - 1.5) < 1e-3 and abs(fixed[4]) < 1e-3 and -2.5 < fixed[5] < -2.3 and abs(fixed[6] + 3) < 0.01 and abs(fixed[7] + 3.5) < 0.01,
      ", ".join(f"d={d}: {x:+.2f}" for d, x in fixed.items()))
check("free streaming (speeds fall as 1/a): exponents 1/2, 0, negative",
      abs(free[3] - 0.5) < 1e-3 and abs(free[4]) < 1e-3 and free[5] < -1, ", ".join(f"d={d}: {x:+.2f}" for d, x in free.items()))


def total(d, folds, mass=1e-3):
    """All records per particle while the world grows by exp(folds), with fixed speed 0.1."""
    return quad(lambda x: records(d, mass, 1e-20 * math.exp(-d * x / 2), 0.1), 0, folds, limit=200)[0]


sums = {d: [total(d, f) for f in (10, 20, 40)] for d in (3, 4, 5)}
for d, s in sums.items():
    print(f"      d = {d}: after growth by e^10, e^20, e^40: " + ", ".join(f"{x:.1e}" for x in s))
check("d = 3 without end, d = 4 without end but equal shares, d = 5 a finite total",
      sums[3][2] > 1e12 * sums[3][1] and abs(sums[4][2] / sums[4][1] - 2) < 0.01 and sums[5][2] / sums[5][0] - 1 < 1e-6)
check("d = 4: the share per expansion time is of order (mass / Planck mass)^3, tiny for light particles",
      0.1 < records(4, 1e-3, 1e-30, 0.1) / 1e-9 < 10 and abs(records(4, 1e-4, 1e-30, 0.1) / records(4, 1e-3, 1e-30, 0.1) - 1e-3) < 1e-5,
      f"{records(4, 1e-3, 1e-30, 0.1)/1e-9:.2f} (m/M)^3")


# ---------------------------------------------------------------- C
print("\nC. Limits")


def massless(T, kinds=10):
    """Soft gravitational scatterings per expansion time in a gas of massless particles, d = 3."""
    H = math.sqrt(8 * math.pi**3 * kinds / 90) * T**2
    n = kinds * 1.202 / math.pi**2 * T**3
    return n * 4 * math.pi * (6 * T**2)**2 / H**2 / H


slope = math.log(massless(1e-20) / massless(1e-21)) / math.log(10)
check("massless gas: soft gravity falls as T, not as T^3, but it still falls", abs(slope - 1) < 1e-9)
now = records(3, 1e-19, 1e-61, 1e-3)
rest = quad(lambda x: now * math.exp(-4 * x), 0, 50)[0]
check("with a cosmological constant matter thins out, and only a quarter of the present number is still to come",
      abs(rest / now - 0.25) < 1e-6)


def partners(a, mass=1e-3):
    """Particles within the reach v / H of a freely streaming gas, when the world has grown by a."""
    H, v = 1e-20 * a**-1.5, 1e-1 / a
    return 3 * H**2 / (8 * math.pi * mass) * (v / H)**3


fall = math.log(partners(1e8) / partners(1e7)) / math.log(10)
check("free streaming ends the growth: the number of partners within reach falls as a^(-3/2)", abs(fall + 1.5) < 1e-9)


def clump(N, R, mass):
    """Scatterings per particle and unit time in a clump held by its own gravity, with q from 1 / R upwards."""
    v = math.sqrt(N * mass / R)
    n = 3 * N / (4 * math.pi * R**3)
    area = quad(lambda x: math.exp(-2 * x), -math.log(R), math.log(2 * mass * v), limit=200)[0] / (2 * math.pi)
    return n * v * (4 * math.pi * mass**2 / v)**2 * area, v


ratios = []
for N, R in ((1e60, 1e55), (1e66, 1e57), (1e70, 1e61)):
    rate, v = clump(N, R, 1e-19)
    ratios.append(rate / (1e-57 * v))
check("in a clump the rate is 3 G m^3 v per unit time, whatever its size and density", max(abs(x - 3) for x in ratios) < 1e-3,
      ", ".join(f"{x:.4f}" for x in ratios))


# ---------------------------------------------------------------- D
print("\nD. Our universe today")
MP, H0, OM = 1.2209e19, 1.437e-42, 0.315
GN = 1 / MP**2
METRE = 1 / 1.9733e-16                       # in 1/GeV
today = lambda mass, speed: OM * records(3, mass, H0, speed, GN)
threshold = lambda speed: (2 * H0 / (3 * OM * GN * speed))**(1 / 3)
check("gravity alone records a particle's place on the largest scale once per expansion time above this mass",
      abs(today(threshold(1.0), 1.0) - 1) < 1e-6 and abs(today(threshold(1e-3), 1e-3) - 1) < 1e-6,
      f"{1e3*threshold(1.0):.0f} MeV if fast, {threshold(1e-3):.2f} GeV at the speed of galaxies")


def seen(u):
    """(1 - J0(u)) / u^2, by its series for small u."""
    return 0.25 - u * u / 64 if u < 1e-2 else (1 - j0(u)) / (u * u)


def place(mass, speed, apart):
    """Records per expansion time that tell two places apart (distance in 1/GeV)."""
    n = OM * 3 * H0**2 / (8 * math.pi * GN * mass)
    low = H0 / speed * apart
    end = 50.0                               # beyond this the Bessel function averages out
    if low < end:
        area = quad(lambda x: seen(math.exp(x)), math.log(low), math.log(end), limit=400)[0] + 0.5 / end**2
    else:
        area = 0.5 / low**2
    return n * speed * 8 * math.pi * (GN * mass**2 / speed)**2 * area * apart**2 / H0


proton = 0.938
grid = np.logspace(18, 27, 400)
sharp = next(x for x in grid if place(proton, 1e-3, x * METRE) >= 1)
heavy = next(x for x in grid if place(100.0, 1e-3, x * METRE) >= 1)
print(f"      proton: {today(proton, 1e-3):.1f} records per expansion time at most; sharpness {sharp/3.086e22:.1f} Mpc; a 100 GeV particle: {heavy/3.086e19:.1f} kpc")
check("at very large distances every scattering counts, at small ones the share falls smoothly", abs(seen(0.00999) / seen(0.01001) - 1) < 1e-5 and abs(place(proton, 1e-3, 1e27 * METRE) / today(proton, 1e-3) - 1) < 1e-3)
check("so gravity alone tells the place of a proton only to about a megaparsec", 0.3 < sharp / 3.086e22 < 10)
electron = today(proton, 1e-3) * (0.511e-3 / proton)**2      # protons as witnesses: rate goes as M^2 m
check("and it does not tell the place of an electron", electron < 1e-5, f"{electron:.0e} per expansion time")


# ---------------------------------------------------------------- E
print("\nE. Which of these records can be read off from where things are?")


def readable(d, M, witness, H, v, G=1.0):
    """As above, but only kicks that move the witness further than its own quantum blur in the time 1 / H:
    q / (m H) > 1 / sqrt(m H). M is the recorded body, witness the mass of the particles that pass it."""
    n = matter(d, H, G) / witness
    g = pull(d, G)
    low, high = 0.5 * math.log(witness * H), math.log(2 * witness * v)
    area = quad(lambda x: math.exp(x * (d - 5)), low, high, limit=400)[0] * sphere(d - 1) / (2 * math.pi)**(d - 1)
    return n * v * (g * M * witness / v)**2 * area / H


cases = [readable(3, 0.02, w, H, 1e-3) / (0.02**2 / 1e-3) for w, H in ((1e-19, 1e-60), (1e-19, 1e-64), (1e-22, 1e-60), (1e-10, 1e-50))]
check("d = 3: their number is (3/2) G M^2 / v, whatever the witness and the age of the world",
      max(abs(x - 1.5) for x in cases) < 1e-3, ", ".join(f"{x:.4f}" for x in cases))
heavy_enough = math.sqrt(1e-3 / (1.5 * OM))
micrograms = heavy_enough * 21.76
check("so gravity alone leaves readable marks only of bodies above about sqrt(v) Planck masses",
      0.5 < micrograms < 2 and abs(OM * readable(3, heavy_enough, 1e-19, 1e-61, 1e-3) - 1) < 1e-3, f"{micrograms:.1f} microgram at the speed of galaxies; a proton: {1.5*OM*(proton/1.2209e19)**2/1e-3:.0e}")
trend = {d: math.log(readable(d, 1.0, 1e-3, 1e-34, 0.1) / readable(d, 1.0, 1e-3, 1e-30, 0.1)) / math.log(1e-4) for d in range(3, 7)}
check("they go as H^((d-3)/2) for d < 5: constant in three dimensions, fading in every higher one",
      abs(trend[3]) < 1e-3 and abs(trend[4] - 0.5) < 1e-3 and all(trend[d] > 0.9 for d in (5, 6)), ", ".join(f"d={d}: H^{x:.2f}" for d, x in trend.items()))


stream = {}
for d in (3, 4, 5):
    f = lambda a: readable(d, 1.0, 1e-3, 1e-24 * a**(-d / 2), 0.1 / a)
    stream[d] = math.log(f(1.1e4) / f(1e4)) / math.log(1.1)
check("for free streaming, d = 4 is once more the border: exponents 1, 0, -3/2 in the size of the world",
      abs(stream[3] - 1) < 1e-2 and abs(stream[4]) < 1e-2 and abs(stream[5] + 1.5) < 0.15, ", ".join(f"d={d}: {x:+.2f}" for d, x in stream.items()))


# ---------------------------------------------------------------- F
print("\nF. What the other forces add")
light = 6.652e-29 * 4.11e8 * 2.998e8 / 2.18e-18
check("the thermal light of the sky alone records a free electron millions of times, to about a millimetre",
      1e6 < light < 1e7, f"{light:.1e} per expansion time")


def exponent(n):
    """Coupling of dimension 1/energy^n: collisions against expansion go as T^(2 n - 1) for massless particles."""
    f = lambda t: t * (t**n)**2 / t**2
    return round(math.log(f(1e-6) / f(1e-7)) / math.log(10), 6)


table = {"gauge forces": exponent(0), "Goldstone particles": exponent(2), "contact forces of fermions": exponent(2), "hard gravity": exponent(2)}
alpha_floor = 1 / 137.036 / math.sqrt(light)
check("so light would still record a free electron once per expansion time with a charge a thousand times smaller",
      3e-6 < alpha_floor < 4e-6, f"alpha down to {alpha_floor:.1e}")
check("of the forces between naturally massless particles, only gauge forces keep pace",
      [k for k, x in table.items() if x < 0] == ["gauge forces"], ", ".join(f"{k}: T^{x:+.0f}" for k, x in table.items()))
run = math.log(1.2209e19 / 91.19) / (2 * math.pi)
inverse = {"hypercharge": 127.95 * (1 - 0.23122) - 41 / 6 * run, "weak": 127.95 * 0.23122 + 19 / 6 * run, "strong": 1 / 0.118 + 7 * run}
charges = {k: math.sqrt(4 * math.pi / x) for k, x in inverse.items()}
check("premise S for charges: all three couplings of nature are close to 1/2 at the Planck scale",
      all(0.45 < g < 0.55 for g in charges.values()), ", ".join(f"{k} {g:.2f}" for k, g in charges.items()))

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
