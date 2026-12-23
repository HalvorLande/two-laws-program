"""Seq 89, step 20: the Pauli principle and the mass of antimatter for electrons and protons.

A  Why the argument of steps 9 and 13 does not reach the electron directly
B  Why neutral pairs alone leave one common sign open
C  If the electric force had a finite, enormous range, the electron would be a charge that fits into a bounded region
D  What can be measured nearby has a smooth limit when the range grows without end, also for a strong charge
E  Bookkeeping for the two pages
Units: hbar = c = 1. Tests of single lines in small models. They do not replace the argument.
"""
import itertools
import math

import numpy as np
from scipy.integrate import quad
from scipy.special import eval_legendre, spherical_jn, spherical_yn

rng = np.random.default_rng(89)
ALPHA = 1 / 137.036
checks = []


def check(name, ok, note=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({note})" if note else ""))


# ---------------------------------------------------------------- A
print("A. The electron and the flat side")


def static(r, alpha=ALPHA, screening=0.0):
    """Field and potential of a charge at rest."""
    e = math.sqrt(4 * math.pi * alpha)
    return e / (4 * math.pi * r**2) * (1 + screening * r) * math.exp(-screening * r), e / (4 * math.pi * r) * math.exp(-screening * r)


def cost(low, high, alpha=ALPHA, screening=0.0):
    """Boost energy 2 pi x T_00 of the static field on one side of a flat cut through the charge, between two distances. This bounds how well the side can tell the state from the vacuum."""
    density = lambda r: (static(r, alpha, screening)[0] ** 2 + screening**2 * static(r, alpha, screening)[1] ** 2) / 2
    angles = 2 * math.pi * quad(lambda c: c, 0, 1)[0]                          # x = r cos(theta) > 0
    return quad(lambda s: 2 * math.pi * angles * math.exp(4 * s) * density(math.exp(s)), math.log(low), math.log(high), limit=400)[0]


slope_of = lambda f, r, h=1e-5: (f(r + h) - f(r - h)) / (2 * h)
check("field and potential fit together, with and without a range", all(abs(slope_of(lambda q: static(q, screening=m)[1], r) / static(r, screening=m)[0] + 1) < 1e-8 for m in (0.0, 0.7) for r in (0.5, 1.0, 3.0)))
steps_out = [cost(10.0**k, 10.0 ** (k + 1)) for k in range(5)]
check("every factor of ten in distance adds the same amount to c: it grows with the logarithm of the room, without limit", max(steps_out) - min(steps_out) < 1e-12 and abs(steps_out[0] - math.pi * ALPHA / 4 * math.log(10)) < 1e-12, f"{steps_out[0]:.4f} per factor of ten = (pi alpha/4) ln 10")


def cloud(v, scales, alpha=ALPHA):
    """Average number of soft light quanta by which the field of an electron with speed v differs from that of an electron at rest, over a range of distances exp(scales)."""
    def rate(c):
        k = np.array([1.0, math.sqrt(1 - c * c), 0.0, c])
        j = np.array([1.0, 0, 0, v]) / (1 - v * c) - np.array([1.0, 0, 0, 0])   # difference of the two currents
        assert abs(j[0] - j @ np.array([0, k[1], k[2], k[3]])) < 1e-12           # it is conserved
        return j[1:] @ j[1:] - j[0] ** 2
    return alpha / (4 * math.pi**2) * 2 * math.pi * quad(rate, -1, 1)[0] * scales


formula = lambda v, scales: 2 * ALPHA / math.pi * (math.atanh(v) / v - 1) * scales
room = math.log(4.4e26 / 3.86e-13)                                                        # visible universe / Compton length of the electron
check("different speeds have different clouds of faint light, in an endless room without any overlap: endlessly many kinds", all(abs(cloud(v, room) / formula(v, room) - 1) < 1e-9 for v in (0.1, 0.5, 0.9)) and math.exp(-cloud(0.5, 1e6)) < 1e-100)
n = cloud(0.5, room)
check("but in a room as large as the visible universe, two such clouds are still nearly the same", 0.02 < n < 0.06, f"half light speed against rest: {n:.3f} quanta, overlap {math.exp(-n):.2f}")
area = lambda opening, L: math.pi * L**2 * math.sin(opening) / 1.0               # side of a cone of slant length L
check("a cone instead of a ball does not help: its surface, and with it the entropy that C1 allows, has no limit", area(0.3, 1e6) / area(0.3, 1e3) > 1e5)

# ---------------------------------------------------------------- B
print("\nB. What neutral pairs cannot tell")
SITES = 5


def ladder(m):
    """m anticommuting ladder operators."""
    z, up, one = np.diag([1.0, -1.0]), np.array([[0, 1.0], [0, 0]]), np.eye(2)
    out = []
    for i in range(m):
        op = np.eye(1)
        for f in [z] * i + [up] + [one] * (m - i - 1):
            op = np.kron(op, f)
        out.append(op.astype(complex))
    return out


k = 2 * math.pi * np.arange(SITES) / SITES
omega = np.sqrt(0.5 + 4 * np.sin(k / 2) ** 2)
low = ladder(2 * SITES)
wrong = [sum((low[q] * np.exp(1j * k[q] * x) + low[SITES + q].conj().T * np.exp(-1j * k[q] * x)) / math.sqrt(2 * omega[q] * SITES) for q in range(SITES)) for x in range(SITES)]
density = [f.conj().T @ f for f in wrong]                                        # spin 0 with the wrong sign: anticommuting
dim = 2 ** (2 * SITES)
vacuum = np.zeros(dim, complex)
vacuum[0] = 1
crossed = {(x, y): density[x] @ density[y] - density[y] @ density[x] for x, y in itertools.combinations(range(SITES), 2)}
check("wrong sign, empty space: neutral measurements at two places seem not to disturb each other", max(abs(vacuum.conj() @ c @ vacuum) for c in crossed.values()) < 1e-12)
phases = np.exp(2j * math.pi * rng.random(SITES))
alone = [sum(p * low[q + shift].conj().T @ vacuum for q, p in enumerate(phases)) / math.sqrt(SITES) for shift in (0, SITES)]
trouble = [max(abs(state.conj() @ c @ state) for c in crossed.values()) for state in alone]
check("wrong sign, one lone charge or one lone opposite charge nearby: now they do disturb each other", min(trouble) > 0.01, f"{trouble[0]:.3f} and {trouble[1]:.3f}")
right = max(abs(sum((np.exp(1j * q * d) - np.exp(-1j * q * d)) / (2 * w * SITES) for q, w in zip(k, omega))) for d in range(1, SITES))
check("right sign: the fields at two places commute exactly, in every state", right < 1e-15)
signs = [-1, 1]
fits = [(a, b) for a in signs for b in signs if a * b == 1]                      # a, b = (exchange sign x full turn) of a charge and of its partner. A pair tests the product only
check("a neutral pair tests only the product of two signs, so 'both wrong' passes. Hence the partner must be far away", fits == [(-1, -1), (1, 1)])

# ---------------------------------------------------------------- C
print("\nC. A finite, enormous range")
RANGE = 0.1973269804e-6 / 1e-18                                                  # metres, for a photon mass of 1e-18 eV (observed limit)
flux = lambda x: (1 + x) * math.exp(-x)                                          # share of the electric flux left at distance x, in units of the range
check("the field is gone far beyond the range, so far away the charge leaves no trace", flux(50) < 1e-18 and flux(1e-3) > 0.999999)
finite = [cost(1.0, L, screening=1e-4) for L in (1e5, 1e6, 1e7)]
check("c stays finite, however large the room", max(finite) - min(finite) < 1e-7 and finite[0] < 1.05 * cost(1.0, 1e4), ", ".join(f"{q:.6f}" for q in finite))


def shape(r, R):
    """Share of the flux left at r, and its slope: one below R/2, exactly zero from R on."""
    s = min(max(2 * r / R - 1, 0), 1)
    return 1 - s**3 * (10 - 15 * s + 6 * s**2), -30 * s**2 * (1 - s) ** 2 * 2 / R


def closed(R, mass, alpha=ALPHA):
    """Energy outside R/2 when the field is brought to exactly zero at R. Allowed only with a mass: div E = charge - mass^2 A0."""
    e = math.sqrt(4 * math.pi * alpha)
    electric = quad(lambda r: 4 * math.pi * r**2 * (e * shape(r, R)[0] / (4 * math.pi * r**2)) ** 2 / 2, R / 2, R)[0]
    screen = quad(lambda r: 4 * math.pi * r**2 * (e * shape(r, R)[1] / (4 * math.pi * r**2)) ** 2 / (2 * mass**2), R / 2, R)[0]
    return electric + screen


check("the closed field is a proper one: full at the charge, zero outside, and its slope fits", shape(0.4, 1.0)[0] == 1 and shape(1.0, 1.0)[0] == 0 and all(abs(slope_of(lambda q: shape(q, 1.0)[0], r) - shape(r, 1.0)[1]) < 1e-7 for r in (0.6, 0.75, 0.9)))
cheap = [closed(1 / m, m) / (ALPHA * m) for m in (1e-2, 1e-4, 1e-6)]
check("a charge can be packed into a ball of the size of the range, with exactly no field outside. The cost is about alpha/range", max(cheap) / min(cheap) < 1 + 1e-9 and cheap[0] < 30, f"{cheap[0]:.1f} alpha/range")
dear = [closed(1.0, m) for m in (1e-1, 1e-2, 1e-3)]
check("with an endless range this is impossible: in a ball of fixed size the cost grows without limit", all(90 < b / a < 101 for a, b in zip(dear, dear[1:])))

# ---------------------------------------------------------------- D
print("\nD. What can be measured nearby")
x = 1e-10 / RANGE
check("the force inside an atom would change by a part in 10^42 or less", (x**2 / 2) < 1e-42 and abs((1 - flux(1e-3)) / (1e-6 / 2) - 1) < 1e-3, f"{x**2 / 2:.0e} at the observed limit, range {RANGE:.1e} m")


def third(mass, conserved=True):
    """Strength of the third kind of light wave relative to the two ordinary ones, for a random current."""
    q = rng.normal(size=3)
    w = math.sqrt(q @ q + mass**2)
    j = rng.normal(size=3) + 1j * rng.normal(size=3)
    j0 = q @ j / w if conserved else rng.normal()
    e = q / np.linalg.norm(q)
    long = abs(np.linalg.norm(q) / mass * j0 - w / mass * (e @ j)) ** 2
    return long / (np.linalg.norm(j - e * (e @ j)) ** 2) * (q @ q / mass**2 if conserved else mass**2 / (q @ q))


kept = [np.median([third(m) for _ in range(400)]) for m in (1e-2, 1e-3, 1e-4)]
lost = [np.median([third(m, False) for _ in range(400)]) for m in (1e-2, 1e-3, 1e-4)]
check("the third kind of light wave fades as (mass/frequency)^2, because charge is conserved. Without that it would blow up", all(0.05 < q < 5 for q in kept + lost))
bend = lambda trace: 1 / (1 - trace)                                              # light bending per unit of static attraction. T T' - trace T T', light has no trace
check("gravity is different: a graviton with a tiny mass would bend light by a quarter less. The trick works for electric charge, not for gravity", abs(bend(1 / 3) / bend(1 / 2) - 3 / 4) < 1e-15)


def legendre_q(z, top):
    """Legendre functions of the second kind, downward recurrence."""
    big = top + int(60 / math.acosh(z)) + 60
    q = np.zeros(big + 2)
    q[big] = 1e-280
    for l in range(big, 0, -1):
        q[l - 1] = ((2 * l + 1) * z * q[l] - (l + 1) * q[l + 1]) / l
        if abs(q[l - 1]) > 1e200:
            q[l - 1:] *= 1e-200
    return (q * (0.5 * math.log((z + 1) / (z - 1)) / q[0]))[: top + 1]


def amplitude(eta, mass, angles):
    """Scattering amplitude (momentum 1) for a repulsion 2 eta exp(-mass r)/r: exact partial waves, the first order summed in closed form."""
    top = int(9 / mass) + 12
    l = np.arange(top + 1)
    h, far = 0.04, 16 / mass + 10
    steps = int(far / h)
    well = lambda r: 1 - 2 * eta * np.exp(-mass * r) / r - l * (l + 1) / r**2      # u'' = -well u
    with np.errstate(all="ignore"):
        ratio = np.full(top + 1, 1e30)
        t_old = None
        for i in range(1, steps + 1):                                             # renormalised Numerov, no overflow
            t = -h * h / 12 * well(i * h)
            ratio = (2 + 10 * t) / (1 - t) - 1 / ratio
            if i == steps - 1:
                t_old = t
    r1, r2 = steps * h, (steps + 1) * h
    t1, t2 = -h * h / 12 * well(r1), -h * h / 12 * well(r2)
    up = ratio * (1 - t1) / (1 - t2)                                             # u(r2)/u(r1)
    j = lambda r: r * spherical_jn(l, r)
    y = lambda r: r * spherical_yn(l, r)
    tan = (up * j(r1) - j(r2)) / (up * y(r1) - y(r2))
    delta = np.arctan(tan)
    born = -eta * legendre_q(1 + mass**2 / 2, top)
    rest = (2 * l + 1) * ((np.exp(2j * delta) - 1) / 2j - born)
    return np.array([(rest * eval_legendre(l, math.cos(a))).sum() - eta / (1 + mass**2 / 2 - math.cos(a)) for a in angles])


def mott(eta, a, sign):
    """Two identical charges with an endless range (Mott 1930)."""
    s, c = math.sin(a / 2) ** 2, math.cos(a / 2) ** 2
    return eta**2 / 4 * (1 / s**2 + 1 / c**2 + 2 * sign / (s * c) * math.cos(eta * math.log(s / c)))


angles = [math.pi / 2, 1.2, 0.9]
mirror = [math.pi - a for a in angles]
for eta, label, masses in ((ALPHA * 10, "weak", (0.2, 0.1, 0.05)), (1.0, "strong", (0.04, 0.02, 0.01))):
    gaps, right_angle, turned = [], [], []
    for mass in masses:
        f = amplitude(eta, mass, angles + mirror)
        one, two = f[:3], f[3:]
        gaps.append(max(abs(abs(one[i] + s * two[i]) ** 2 / mott(eta, angles[i], 1) - mott(eta, angles[i], s) / mott(eta, angles[i], 1)) for i in range(3) for s in signs))
        right_angle.append((abs(one[0] - two[0]) ** 2 / mott(eta, angles[0], 1), abs(one[0] + two[0]) ** 2 / mott(eta, angles[0], 1)))
        turned.append(np.angle(one[0]))
    check(f"{label} charge: collisions of two identical charges approach the known result for endless range", gaps[0] > 1.7 * gaps[1] > 1.7**2 * gaps[2] and gaps[2] < 0.06, "off by " + ", ".join(f"{g:.4f}" for g in gaps))
    check(f"{label} charge: with a minus sign none ever leaves at a right angle, with a plus sign many do, for every range", all(m < 1e-20 and p > 0.8 for m, p in right_angle), ", ".join(f"{p:.3f}" for m, p in right_angle))
drift = [math.remainder(b - a + 2 * math.log(2), 2 * math.pi) for a, b in zip(turned, turned[1:])]
check("one thing has no limit: a common phase that grows with the logarithm of the range. It drops out of everything that can be measured", abs(drift[1]) < 0.85 * abs(drift[0]) < 0.05, "doubling the range turns it by 2 eta ln 2, up to " + ", ".join(f"{abs(d):.3f}" for d in drift))

# ---------------------------------------------------------------- E
print("\nE. Bookkeeping")
premises = ["Q", "L0", "N", "C1", "C2", "V1", "V2", "V3"]
conditions = list("wrmvkpacuehtfs")
steps = {
    1: ["Q", "N"], 2: ["L0", "N"], 3: ["Q", "L0", "N"], 4: ["V1", "V3"], 5: ["Q", "C1", "C2", "V1", "V2", "V3", "w", "v", "r", "t", "f"],
    6: ["Q", 5, "V1", "v", "r", "m"], 7: ["Q", 5, 6, "V1", "v"], 8: ["Q", 5, "V1", "v", "r", "m"], 9: [11, "C1", "V1", "V3", "v", "p", "k"], 10: ["Q", 5, 6, 7, 8, "V1", "v", "k", "r"],
    11: [10, "V1", "V3"], 12: [7, "w"], 13: [11, 12, "C1", "V1", "V3", "v", "p", "k"], 14: ["L0", "N", 7, "e", "h", "s"], 15: [6, 7], 16: ["C1", 5, 7, 11],
    17: ["C1", "C2", 7, "u"], 18: ["N", "C2", "V3"], 19: ["L0", "C2", "c"], 20: [9, 13, "a"]}


def roots(n, seen=()):
    if n in seen:
        raise ValueError(f"circular: {seen + (n,)}")
    return {n} if n not in steps else set().union(*(roots(q, seen + (n,)) for q in steps[n]))


rest = {n: roots(n) for n in steps}
check("not circular, nothing idle", set().union(*rest.values()) == set(premises) | set(conditions))
count = {p: [n for n in steps if p in rest[n]] for p in premises}
for p, ns in count.items():
    print(f"      without {p:2s}: {len(ns):2d} of {len(steps)} fall: {', '.join(map(str, ns))}")
check("the electron needs no premise that the neutron does not need, only condition (a)", rest[20] - rest[13] == {"a"})

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
