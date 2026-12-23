"""Turn 33 (Opus). Does premise O follow from Law 2? No. But for free fields C alone gives boosts,
as soon as there are two space dimensions.

A chain with bonds h, J has energy^2 = h^2 + J^2 - 2 h J cos k. Behind a cut its vacuum is
exp(-beta x (sum of distance x energy)). In two or more dimensions h and J depend on the momentum
along the cut, and C asks for one and the same beta for all of them.

A. beta = 2 pi / AGM(h, J), the arithmetic-geometric mean. Compared with exact correlations.
B. Cuts across one direction are not enough: a grid with one beta for all momenta along the cut.
C. Cuts across two directions are enough: 1/AGM is strictly convex along every straight line, so
   no grid has one beta both ways. Only energy^2 = m^2 + c^2 k^2 is left.
D. Law 2 in ordinary time does not give O: the chain of turn 31 is a counterexample.
E. The round cone without assuming equal rates (Gemini's teardrop, turn 32).

Run:
python -B -X utf8 -W error verification/probes_opus/t033_two_directions.py
"""
import math

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


def agm(a, b):
    while abs(a - b) > 1e-15 * a:
        a, b = (a + b) / 2, math.sqrt(a * b)
    return a


beta = lambda h, j: 2 * math.pi / agm(h, j)


# ---------------------------------------------------------------- A
print("A. The temperature of a cut")


def measured(h, j, sites=70, points=8192):
    """beta from the exact vacuum of an infinite chain of oscillators, by its lowest level."""
    k = 2 * np.pi * np.arange(points) / points
    w = np.sqrt(h * h + j * j - 2 * h * j * np.cos(k))
    d = np.abs(np.subtract.outer(np.arange(sites), np.arange(sites)))
    x, p = np.fft.ifft(0.5 / w).real[d], np.fft.ifft(0.5 * w).real[d]
    nu = math.sqrt(np.linalg.eigvals(x @ p).real.max())
    level = math.log((nu + 0.5) / (nu - 0.5))
    # sum over sites of (n - 1/2) (momentum^2 + (h - j)^2 q^2) / 2 and over bonds of n h j (dq)^2 / 2
    n = np.arange(1, sites + 1) - 0.5
    v = np.diag(n * (h - j)**2)
    for i in range(sites - 1):
        v[i, i] += (i + 1) * h * j
        v[i + 1, i + 1] += (i + 1) * h * j
        v[i, i + 1] -= (i + 1) * h * j
        v[i + 1, i] -= (i + 1) * h * j
    root = np.sqrt(n)
    plain = math.sqrt(np.linalg.eigvalsh(root[:, None] * v * root[None, :])[0])
    return level / plain


bonds = [(1.5, 1.0), (2.0, 0.7), (1.2, 0.9), (3.0, 0.5)]
check("beta = 2 pi / AGM(h, J) agrees with the exact vacuum",
      all(abs(measured(*b) / beta(*b) - 1) < 1e-6 for b in bonds),
      ", ".join(f"{measured(*b):.5f}" for b in bonds))


def split(mass2):
    """Bonds of a chain with energy^2 = mass2 + 4 sin^2(k/2)."""
    m = math.sqrt(mass2)
    return (m + math.sqrt(m * m + 4)) / 2, 2 / (m + math.sqrt(m * m + 4))


turn32 = {0.04 + 4: 5.2370, 0.04 + 2: 5.6531, 0.04 + 8: 4.6813}
check("it reproduces the table of turn 32", all(abs(beta(*split(m)) / v - 1) < 3e-4 for m, v in turn32.items()),
      ", ".join(f"{beta(*split(m)):.4f}" for m in turn32))
drop = [(q, 1 - beta(*split(q * q)) / (2 * math.pi)) for q in (0.1, 0.03)]
check("for long waves along the cut the change is (k a)^2 / 16", all(abs(d / (q * q / 16) - 1) < 0.01 for q, d in drop))


# ---------------------------------------------------------------- B
print("\nB. One direction is not enough")


def tuned(ky):
    """Bonds across the cut that depend on ky, chosen so that AGM = 1 for every ky."""
    j = 0.8 - 0.4 * math.sin(ky / 2)**2
    return brentq(lambda h: agm(h, j) - 1, 1, 20, xtol=1e-14), j


kys = [0.0, 1.0, 1.8, 2.5, math.pi]
check("a grid whose cuts across x all have beta = 2 pi, for every momentum along the cut",
      all(abs(measured(*tuned(q)) / (2 * math.pi) - 1) < 1e-6 for q in kys),
      "AGM = 1 fixes h for each J")


def tuned2(kx, ky):
    h, j = tuned(ky)
    return h * h + j * j - 2 * h * j * math.cos(kx)


def neighbour_part(f):
    """How far a function of ky is from a + b cos ky, the form that cuts across y ask for."""
    q = np.linspace(0, math.pi, 41)
    v = np.array([f(x) for x in q])
    fit = np.linalg.lstsq(np.column_stack([np.ones_like(q), np.cos(q)]), v, rcond=None)[0]
    return np.abs(v - fit[0] - fit[1] * np.cos(q)).max() / np.ptp(v)


check("but it does not have the form that cuts across y ask for",
      min(neighbour_part(lambda q: tuned2(kx, q)) for kx in (0.0, 1.0, 2.0, math.pi)) > 0.01,
      f"misfit {min(neighbour_part(lambda q: tuned2(kx, q)) for kx in (0.0, 1.0, 2.0, math.pi)):.2f} at least")


# ---------------------------------------------------------------- C
print("\nC. Two directions are enough")


def inverse(u, v):
    """1 / AGM(h, J) as an integral over straight lines: u = (h + J)^2, v = 4 h J."""
    return 4 / math.pi * quad(lambda t: (u * math.cos(t)**2 + v * math.sin(t)**2)**-0.5, 0, math.pi / 2)[0]


check("1/AGM is an average of (linear function)^(-1/2)",
      all(abs(inverse((h + j)**2, 4 * h * j) * agm(h, j) - 1) < 1e-10 for h, j in bonds))


def bend(u, v, du, dv):
    return 3 / math.pi * quad(lambda t: (du * math.cos(t)**2 + dv * math.sin(t)**2)**2
                              * (u * math.cos(t)**2 + v * math.sin(t)**2)**-2.5, 0, math.pi / 2)[0]


rng = np.random.default_rng(33)
sample = []
for _ in range(200):
    v = rng.uniform(0.2, 3)
    u, turn = v + rng.uniform(0.05, 3), rng.uniform(0, 2 * math.pi)
    du, dv, e = math.cos(turn), math.sin(turn), 1e-3
    direct = (inverse(u + e * du, v + e * dv) + inverse(u - e * du, v - e * dv) - 2 * inverse(u, v)) / e**2
    sample.append((bend(u, v, du, dv), direct))
check("its second derivative along any line is an integral of squares, so it is positive",
      all(b > 0 and abs(d / b - 1) < 1e-3 for b, d in sample), f"smallest of 200: {min(b for b, _ in sample):.1e}")
print("      A grid with neighbour couplings both ways: energy^2 = A - B cos kx - C cos ky + D cos kx cos ky.")
print("      Then u and v move along a straight line as ky changes, and beta cannot stay the same.")


def spread(a, b, c, d):
    """Relative spread of beta over ky for cuts across x."""
    out = []
    for q in np.linspace(0, math.pi, 25):
        s, t = a - c * math.cos(q), b - d * math.cos(q)      # h^2 + J^2 and 2 h J
        out.append(1 / inverse(s + t, 2 * t))
    return max(out) / min(out) - 1


worst = []
for _ in range(400):
    b, c = rng.uniform(0.3, 2, 2)
    d = rng.uniform(-1, 1) * min(b, c) * 0.95
    a = max(abs(b) + abs(c) + abs(d), 0) + rng.uniform(0.01, 1)
    worst.append((max(spread(a, b, c, d), spread(a, c, b, d)), (a, b, c, d)))
check("in 400 random grids with coupling both ways, beta always varies for at least one direction",
      min(w[0] for w in worst) > 1e-3, f"smallest spread {min(w[0] for w in worst):.3f}")
kx, ky = np.meshgrid(np.linspace(-2, 2, 9), np.linspace(-2, 2, 9))
flat = lambda f: np.abs(f - f[:, [4]] - f[[4], :] + f[4, 4]).max()
check("without a grid, both ways together allow only kx^2 + ky^2 plus a constant",
      flat(kx**2 + ky**2 + 0.3) < 1e-12 and flat(kx**2 * (1 + 0.1 * ky**2) + ky**2) > 1,
      "energy^2 = kx^2 + M(ky) = ky^2 + N(kx)")


# ---------------------------------------------------------------- D
print("\nD. Law 2 in ordinary time does not give O")
h, modes, start = 1.25, 1000, 8


def chain(weight):
    b = np.zeros((modes, modes))
    for i in range(1, modes):
        b[i - 1, i] = weight(i) * (h if i % 2 else 1.0)
        b[i, i - 1] = -b[i - 1, i]
    return np.linalg.eigh(1j * b)


def moved(system, time):
    value, vector = system
    return vector @ (np.exp(-1j * value * time) * vector.conj().T[:, start])


clock, thermal = chain(lambda i: 1.0), chain(lambda i: float(i))
left = [(np.abs(moved(clock, t))[:40]**2).sum() for t in (0, 50, 150, 400)]
check("in ordinary time a record leaves its neighbourhood and does not come back",
      left[0] > 0.999 and all(b < a for a, b in zip(left, left[1:])) and left[-1] < 0.05,
      ", ".join(f"{x:.3f}" for x in left))
period = math.pi / agm(h + 1, h - 1)
halfway = (np.abs(moved(thermal, period / 2))[:start + 3]**2).sum()
back = abs(moved(thermal, period)[start])
check("in thermal time the same record goes away and returns completely", halfway < 0.5 and back > 1 - 1e-9,
      f"{halfway:.2f} left halfway, {back:.9f} back after one period")


# ---------------------------------------------------------------- E
print("\nE. A round cone, whatever the rates")
# Kept by a flow with rates a (stretching ray k) and b (shrinking ray l): u^b v^a = |y|^(a+b).


def bending(a, b, y):
    """Curvature-like ratio v / y^2 of the boundary close to ray k, where u = 1."""
    return y**((a + b) / a) / y**2


close = {(a, b): bending(a, b, 1e-6) / bending(a, b, 1e-3) for a, b in ((1, 1), (2, 1), (1, 2))}
check("near the stretched ray the bending is finite and not zero only for equal rates",
      abs(close[1, 1] - 1) < 1e-9 and close[2, 1] > 10 and close[1, 2] < 0.1,
      ", ".join(f"{k}: {v:.0e}" for k, v in close.items()))


def second_derivative(b, x):
    """Of the slice y = (1 + x)^b (1 - x)^(1 - b)."""
    return -b * (1 - b) * (1 + x)**b * (1 - x)**(1 - b) * (1 / (1 + x) + 1 / (1 - x))**2


bent = [second_derivative(b, np.linspace(-0.999, 0.999, 4001)) for b in (0.2, 1 / 3, 0.5, 0.8)]
check("everywhere else on such a cone the bending is finite and not zero",
      all((c < 0).all() and np.isfinite(c).all() for c in bent))
g = lambda s: (1 + s)**(1 / 3) * (1 - s)**(2 / 3)
check("(formula for the bending, compared with a direct derivative)",
      abs((g(0.2 + 1e-4) + g(0.2 - 1e-4) - 2 * g(0.2)) / 1e-8 / second_derivative(1 / 3, 0.2) - 1) < 1e-5)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
