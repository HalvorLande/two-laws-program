"""Turn 27 (Opus). How strongly must gravity break B-L, and what does that decide?

A. Gemini's objection to turn 25 is right, and more general than stated: no hole made of
   matter, and no hole fed with matter, takes in more units than it emits quanta. So the
   premise "at most half as many quanta as units" of HiddenCharge.not-conserved is not met
   by holes. The argument has to rest on the emission being unbiased.
B. Unbiased emission is enough, also after the halfway point: the spread of the total needs
   only pairs of quanta to be independent.
C. Real holes: when the label must go, and how fast.
D. Vacuum: if gravity breaks a symmetry with strength exp(-X), data allow X < 45 or X > 84
   for unprotected neutrinos; an unprotected axion needs X > 200.
E. What X < 45 means for neutrinoless double beta decay.
F. A slip in the logarithm of turn 26.

Units in A-C: G = c = hbar = 1. Run:
python -B -X utf8 -W error verification/probes_opus/t027_how_strongly.py
"""
import itertools
import math

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


M_P = 2.176434e-8            # kg
E_P = 1.220890e28            # eV
M_N = 1.67492750e-27 / M_P   # neutron mass in Planck masses
M_SUN = 1.98847e30 / M_P
ZETA3 = 1.2020569031595942


# ---------------------------------------------------------------- A
print("A. Matter cannot out-count the radiation")


def packed(s, g):
    """Most fermions of g kinds inside a hole of entropy s: a degenerate gas at the horizon scale."""
    m = math.sqrt(s / (4 * math.pi))
    # N = density * k^3, energy (3/4) N k = m
    density = g * 4 * math.pi / 3 * (2 * m)**3 / (6 * math.pi**2)
    return density * (m / (0.75 * density))**0.75


sizes = (1e10, 1e40, 1e77)
power = [math.log(packed(b, 2) / packed(a, 2)) / math.log(b / a) for a, b in zip(sizes, sizes[1:])]
check("a hole made of matter holds at most a number of units that grows like S^(3/4)",
      all(abs(p - 0.75) < 1e-6 for p in power), f"{packed(1e40, 2)/1e30:.2f} S^(3/4) for two kinds")
QUANTA = 0.37                # quanta per unit of entropy, from turn 25; about 0.2 with barriers
check("which is far less than the number of quanta it emits",
      all(packed(s, 100) < 0.01 * 0.2 * s for s in sizes))


def fed(share, barrier):
    """Units taken in per quantum emitted, for a hole kept in balance by a cold dense bath.

    share: kinds of particle in the bath over kinds emitted. barrier(w): chance that a wave of
    frequency w (in units of T) gets through; the same function governs both directions."""
    out_e = quad(lambda w: w**3 / (math.exp(w) + 1) * barrier(w), 0, 80)[0]
    out_n = quad(lambda w: w**2 / (math.exp(w) + 1) * barrier(w), 0, 80)[0]
    in_e = lambda top: share * quad(lambda w: w**3 * barrier(w), 0, top)[0]
    top = brentq(lambda top: in_e(top) - out_e, 1e-6, 1e4)
    return share * quad(lambda w: w**2 * barrier(w), 0, top)[0] / out_n


barriers = {"none": lambda w: 1.0,
            "spin 1/2": lambda w: w * w / (w * w + (4 * math.pi / 2)**2),
            "steep": lambda w: w**4 / (w**4 + 6.0**4)}
worst = {k: max(fed(a, f) for a in (0.001, 0.01, 0.1, 0.5, 1.0)) for k, f in barriers.items()}
check("a hole fed by the densest possible bath takes in fewer than two units per quantum",
      all(v < 2 for v in worst.values()), ", ".join(f"{k} {v:.2f}" for k, v in worst.items()))
check("with equal kinds and no barrier the exact ratio is (4 I3)^(3/4) / (3 I2)",
      abs(fed(1.0, barriers["none"]) - (4 * 7 * math.pi**4 / 120)**0.75 / (3 * 1.5 * ZETA3)) < 1e-6,
      f"{fed(1.0, barriers['none']):.3f}")


# ---------------------------------------------------------------- B
print("\nB. Unbiased emission is enough, also when the quanta are correlated")
r = 10
seeds = np.array(list(itertools.product((0, 1), repeat=r)), dtype=np.int64)
masks = np.array([[(i >> b) & 1 for b in range(r)] for i in range(1, 2**r)], dtype=np.int64)
signs = 1 - 2 * (seeds @ masks.T % 2)            # 1024 histories of 1023 quanta, each +1 or -1
m = signs.shape[1]
gram = signs.T @ signs
check("example: 1023 quanta fixed by 10 coin tosses, every single one unbiased and every pair independent",
      (signs.sum(0) == 0).all() and (gram == 2**r * np.eye(m, dtype=np.int64)).all())
check("yet triples are locked together",
      (signs[:, 0] * signs[:, 1] * signs[:, 2] == 1).all() or (signs[:, 0] * signs[:, 1] * signs[:, 2] == -1).all())
check("and the total still has spread sqrt(m) exactly", (signs.sum(1)**2).sum() == m * 2**r)
load = lambda mass: mass / M_N
drift = lambda mass: math.sqrt(QUANTA * 4 * math.pi * mass**2)
check("a hole made of cold neutrons holds 10^18 times more units than that spread, at any mass",
      all(4e18 < load(k * M_SUN) / drift(k * M_SUN) < 8e18 for k in (3, 1e3, 1e9)),
      f"{load(M_SUN)/drift(M_SUN):.1e}")
check("holes made of any other matter also exceed it once S > 10^4, by about S^(1/4)",
      all(packed(s, 2) > 2 * math.sqrt(QUANTA * s) for s in (1e4, 1e10, 1e40)))


# ---------------------------------------------------------------- C
print("\nC. Real holes: when the label must go, and how fast")
s_sun = math.log(2 * load(3 * M_SUN))
r_ds = math.sqrt(3 / 2.846e-122)                  # Planck lengths, for the observed Lambda
biggest = r_ds / (3 * math.sqrt(3))
s_big = math.log(2 * load(biggest))
print(f"      a hole of 3 solar masses must have lost its label when S = {s_sun:.0f} "
      f"(radius {math.sqrt(s_sun/math.pi):.1f}); the largest hole our Lambda allows, S = {s_big:.0f}")
check("so the label must go at a radius of six to eight Planck lengths, for every hole made of neutrons",
      6 < math.sqrt(s_sun / math.pi) < 7 and 7 < math.sqrt(s_big / math.pi) < 8)
per_quantum = 7 * math.pi**4 / 120 / (1.5 * ZETA3)  # mean energy over T, spin 1/2, no barrier
check("from there on, each quantum must cut the number of possible labels by a factor above 20",
      math.exp(per_quantum) > 20, f"entropy falls by at least {per_quantum:.2f} per neutrino")


# ---------------------------------------------------------------- D
print("\nD. The vacuum: which strengths exp(-X) do the data allow?")


def exponent(mass_ev):
    """X with mass = exp(-X) / r, where r = sqrt(X / pi) is the radius of a hole with S = X."""
    return brentq(lambda x: math.log(E_P / mass_ev) - 0.5 * math.log(x / math.pi) - x, 0.5, 2000)


M2 = math.sqrt(7.5e-5)       # least mass of the second neutrino, eV
marks = {
    "coupling one, mass 0.05 eV": 174.1e9**2 / 0.05,
    "100 MeV": 1e8,
    "1 eV": 1.0,
    "solar limit": 2e-11 / (2 * M2),
    "one IceCube analysis": 2.2e-19 / (2 * M2),
}
X = {k: exponent(v) for k, v in marks.items()}
for k in marks:
    print(f"      right-handed mass {marks[k]:9.1e} eV ({k}): X = {X[k]:5.1f}, radius {math.sqrt(X[k]/math.pi):.2f}")
check("the gap: masses from 100 MeV down to the solar limit mean X from 45 to 84",
      44.5 < X["100 MeV"] < 45.5 and 83 < X["solar limit"] < 84)


def partner(right, light=0.05):
    """Heavy state and its share in the electroweak neutrino, for a given light mass.

    The mass matrix [[0, d], [d, right]] has eigenvalues -light and light + right."""
    heavy = light + right
    matrix = np.array([[0.0, math.sqrt(light * heavy)], [math.sqrt(light * heavy), right]])
    return heavy, light / (light + heavy), matrix


for right in (1e-3, 0.1, 10.0):
    heavy, share, matrix = partner(right)
    values, vectors = np.linalg.eigh(matrix)
    if not np.allclose(values, [-0.05, heavy]) or abs(vectors[0, 1]**2 - share) > 1e-9:
        raise AssertionError("mixing formula")
check("between 10^-9 and 1 eV the partner's share is above 4%, for a light mass of 0.05 eV",
      all(partner(r_)[1] > 0.04 for r_ in (1e-9, 1e-3, 0.1, 1.0)), f"at 1 eV {partner(1.0)[1]:.3f}")
pq = brentq(lambda x: x + 4 * 0.5 * math.log(x / math.pi) - math.log(E_P**4 / (1e-10 * 75.6e6**4)), 10, 2000)
check("an axion that solves the strong CP problem needs X above 200 if nothing protects it",
      199 < pq < 202, f"X = {pq:.1f}, radius {math.sqrt(pq/math.pi):.2f}")
charge = 52.9                # turn 25: smallest S that hides a neutron charge of 10^-21 e
table = {k: {c: math.sqrt(v / (c * math.pi)) for c in (0.5, 1, 4)} for k, v in
         (("Dirac neutrinos", X["solar limit"]), ("axion", pq))}
for k, row in table.items():
    print(f"      {k}: area rule must fail below radius " +
          ", ".join(f"{v:.1f} (X = {c} S)" for c, v in row.items()))
r_charge = math.sqrt(charge / math.pi)
check("if the area rule holds to 4.1 Planck lengths and X = S, Dirac neutrinos and the axion need protection",
      r_charge < table["Dirac neutrinos"][1] < table["axion"][1])
check("with the weakest rule in the literature, X = 4 S, this is not yet true",
      table["Dirac neutrinos"][4] < r_charge and table["axion"][4] < r_charge)
check("the turning point for Dirac neutrinos is X = 1.5 S",
      1.5 < X["solar limit"] / charge < 1.6, f"{X['solar limit']/charge:.2f}")


# ---------------------------------------------------------------- E
print("\nE. Double beta decay")


def decay_mass(right, light=0.05, momentum=1e8):
    """Effective mass seen by the decay, over the usual value, with one light and one heavy state."""
    heavy, share, _ = partner(right, light)
    seen = lambda mass: mass / (1 + (mass / momentum)**2)
    return abs(-(1 - share) * seen(light) + share * seen(heavy)) / light


check("partners far below 100 MeV cancel the decay although the neutrinos are Majorana particles",
      abs(decay_mass(1e6) / 1e-4 - 1) < 0.01, f"1 MeV: {decay_mass(1e6):.1e} of the usual amplitude")
check("partners far above it leave the usual signal", abs(decay_mass(1e11) - 1) < 1e-5)
half = brentq(lambda lg: decay_mass(10**lg) - 0.5, 6, 10)
check("the change-over is at 100 MeV, the same place where cosmology closes the gap",
      abs(10**half / 1e8 - 1) < 0.01)
s12, s13, d21, d31 = 0.307, 0.022, 7.5e-5, 2.5e-3


def mass_range(masses):
    parts = [masses[0] * (1 - s12) * (1 - s13), masses[1] * s12 * (1 - s13), masses[2] * s13]
    top = max(parts)
    return max(0.0, 2 * top - sum(parts)) * 1e3, sum(parts) * 1e3


inverted = mass_range((math.sqrt(d31 - d21), math.sqrt(d31), 0.0))
normal = mass_range((0.0, math.sqrt(d21), math.sqrt(d31)))
print(f"      lightest neutrino massless: inverted order {inverted[0]:.0f}-{inverted[1]:.0f} meV, "
      f"normal order {normal[0]:.1f}-{normal[1]:.1f} meV")
check("inverted order would be within reach of ton-scale experiments, normal order would not",
      inverted[0] > 15 and normal[1] < 5)
vanishing = min(mass_range((x, math.hypot(x, math.sqrt(d21)), math.hypot(x, math.sqrt(d31))))[0]
                for x in np.linspace(1e-3, 1e-2, 200))
check("in normal order the signal can vanish, so its absence refutes nothing", vanishing == 0)


# ---------------------------------------------------------------- F
print("\nF. The logarithm in turn 26")
# On an empty curved background the coefficient per field is proportional to 1 (scalar), 7/4 (Weyl),
# -13 (vector), 212 (graviton). A scalar gives (1/45) ln r = (1/90) ln A for a Schwarzschild hole.
euler = 64 * math.pi**2
scalar_ln_r = euler / (180 * 16 * math.pi**2)
spinor = 4 / 180 - 1 / 24                          # trace over a Dirac spinor of Riem^2/180 + Omega^2/12
check("scalar: 1/45 per ln r. A Dirac spinor counts 7/2 scalars",
      abs(scalar_ln_r - 1 / 45) < 1e-15 and abs(-spinor / (1 / 180) - 3.5) < 1e-12)
content = 4 * 1 + 48 * 7 / 4 - 12 * 13 + 212
per_ln_area = content * scalar_ln_r / 2
used = 4 / 90 + 48 * 7 / 180 - 12 * 13 / 45 + 212 / 45
check("all fields per ln A give 1.60; turn 26 has 3.16, with only the scalars per ln A",
      abs(per_ln_area - 1.6) < 1e-12 and abs(used - 3.1556) < 1e-3
      and abs((used - 4 / 90) / (per_ln_area - 4 / 90) - 2) < 1e-9)
check("the correction at S = 53 is then 6 nats, not 12.5", 6 < per_ln_area * math.log(52.9) < 6.6,
      f"{per_ln_area*math.log(52.9):.1f}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
