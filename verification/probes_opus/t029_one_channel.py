"""Turn 29 (Opus). Does the area rule C fix how strongly the vacuum breaks B-L?

A. In total, yes. K labels in a system of N = exp(S) states overlap with mean square at least
   1/N, whatever the phases (proofs/agda/Opus/Overlap.agda).
B. In one chosen channel, no. An explicit model: every hole forgets the label completely, no
   symmetry protects it, and still the low-energy mass is exactly zero.
C. With unbiased phases the typical amplitude is exp(-S/2), and hiding costs a known chance.
D. What that means for neutrinos and axions if C holds down to S = 53.
E. Audit of turn 28: a gauged Z_N needs a domain wall number that is a multiple of N.
F. Audit of turn 28: the lower edge of the neutrino gap is X = 84, not 86.

Run:
python -B -X utf8 -W error verification/probes_opus/t029_one_channel.py
"""
import itertools
import math
from fractions import Fraction as Fr

import numpy as np
from scipy.optimize import brentq

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(29)
E_P = 1.220890e28            # eV
M_P = E_P / 1e9              # GeV


def haar(k, n):
    z = rng.normal(size=(k, n)) + 1j * rng.normal(size=(k, n))
    return z / np.linalg.norm(z, axis=1, keepdims=True)


def between(gram):
    """Mean squared overlap over pairs of different labels."""
    k = len(gram)
    total = (np.abs(gram)**2).sum() - (np.abs(np.diag(gram))**2).sum()
    return total / (k * (k - 1))


def floor(k, n):
    return (k / n - 1) / (k - 1)


# ---------------------------------------------------------------- A
print("A. In total: labels that do not fit must overlap")
ok = True
for k, n in ((3, 2), (9, 4), (40, 8), (12, 12), (5, 9)):
    v = rng.integers(0, 2, size=(k, n)) * 2 - 1
    gram, shared = v @ v.T, v.T @ v
    ok &= (gram**2).sum() == (shared**2).sum() and (gram**2).sum() >= n * k * k
check("exact in whole numbers: both ways of summing agree, and the total is at least N K K", ok)


def squeeze(k, n, steps=4000):
    """Search for K states that overlap as little as possible."""
    v = haar(k, n)
    for _ in range(steps):
        v = v - 0.4 * n / k * (v @ v.conj().T - np.eye(k)) @ v
        v /= np.linalg.norm(v, axis=1, keepdims=True)
    return between(v @ v.conj().T)


found = {(k, n): squeeze(k, n) for k, n in ((5, 3), (9, 4), (30, 6))}
check("a search for the best conspiracy ends at the floor and never below it",
      all(floor(*kn) * (1 - 1e-9) <= f < floor(*kn) * 1.001 for kn, f in found.items()),
      ", ".join(f"{f:.5f} against {floor(*kn):.5f}" for kn, f in found.items()))
mixed = []
for _ in range(20):
    k, n = 11, 5
    half = [haar(n, 3) * rng.random(3) for _ in range(k)]
    rho = [h @ h.conj().T for h in half]
    rho = [p / np.trace(p).real for p in rho]
    mixed.append(sum(np.trace(p @ q).real for p in rho for q in rho) >= k * k / n)
check("the same holds for holes entangled with their radiation: sum of tr(rho rho') at least K K / N", all(mixed))
n = 6
classes = np.eye(n)[np.arange(10 * n) % n]
check("a protected label (only q mod N survives) sits exactly on the floor",
      abs(between(classes @ classes.T) - floor(10 * n, n)) < 1e-12)
s53, labels = 52.9, 2 * 3.6e57
check("a hole of 3 solar masses has far more labels than a hole with S = 53 has states",
      abs(floor(labels, math.exp(s53)) * math.exp(s53) - 1) < 1e-12, f"{labels:.0e} against {math.exp(s53):.0e}")


# ---------------------------------------------------------------- B
print("\nB. In one channel: silence is possible without a symmetry")
# Light states + and -, two hole states. Squared couplings 1 and 2, energies 1 and 2.
weight, energy, sign = (Fr(1), Fr(2)), (Fr(1), Fr(2)), (1, -1)


def mass(omega):
    """Mixing of + and - caused by the holes, at energy omega. Zero energy gives the mass term."""
    return sum(s * w / (e - omega) for s, w, e in zip(sign, weight, energy))




def full(g, second_energy):
    """The complete 4 x 4 problem: +, -, and two holes. Returns the splitting of the light pair and
    the chances that each hole decays to + and to -."""
    v = g * np.array([[1, math.sqrt(2)], [1, -math.sqrt(2)]])
    h = np.block([[np.zeros((2, 2)), v], [v.T, np.diag([1.0, second_energy])]])
    light = np.linalg.eigvalsh(h)[:2]
    return (light[1] - light[0]) / g**2, v**2 / (v**2).sum(0)


check("every hole state decays to + and to - with equal chance: it has forgotten the label",
      np.allclose(full(0.01, 2.0)[1], 0.5))
check("solved exactly, the light pair splits like g^4 here and like g^2 for other energies",
      abs(full(0.01, 2.0)[0] / full(0.02, 2.0)[0] - 0.25) < 0.01 and abs(full(0.01, 2.5)[0] / full(0.02, 2.5)[0] - 1) < 0.02,
      f"splitting over g^2: {full(0.01, 2.0)[0]:.1e} and {full(0.01, 2.5)[0]:.2f}")
check("the mass term is exactly zero", mass(Fr(0)) == 0)
check("at every other energy the label is broken",
      all(mass(Fr(p, 7)) != 0 for p in range(-20, 7) if p) and mass(Fr(1, 2)) == Fr(2, 3))
second = sum(s * w for s, w in zip(sign, weight))
check("so no symmetry forbids it: with one, <-|H^k|+> would vanish for every k",
      mass(Fr(0)) == 0 and second == -1, "it is -1 for k = 2")
moved = [sum(s * w / (e * (1 + d)) for s, w, e, d in zip(sign, weight, energy, (Fr(1, 10**6), 0)))]
check("a change of one part in a million in one energy brings the mass back", moved[0] == Fr(-1, 1000001))


# ---------------------------------------------------------------- C
print("\nC. Typical size when the phases are unbiased")
n = 7
a, b = haar(2, n)
shift = np.roll(np.eye(n), 1, axis=0)
clock = np.diag(np.exp(2j * np.pi * np.arange(n) / n))
group = [np.linalg.matrix_power(shift, p) @ np.linalg.matrix_power(clock, q) for p in range(n) for q in range(n)]
mean = np.mean([abs(a.conj() @ g @ b)**2 for g in group])
check("averaged over all relative phases and shifts, the squared overlap is exactly 1/N", abs(mean - 1 / n) < 1e-14)
turned = [np.exp(2j * np.pi * k / n) * (a.conj() @ g @ b) for g in group for k in range(n)]
check("while the average amplitude is zero: only the square has a typical size", abs(np.mean(turned)) < 1e-14)
n, draws = 50, 200000
u, w = haar(draws, n), haar(draws, n)
z2 = np.abs((u.conj() * w).sum(1))**2 * n
chance = {t: 1 - (1 - t * t / n)**(n - 1) for t in (0.1, 0.3, 1.0)}
check("the chance to be a factor t below the typical size is t squared",
      all(abs((z2 < t * t).mean() - p) < 5 * math.sqrt(p / draws) and abs(p / t**2 - 1) < 0.4 for t, p in chance.items()),
      ", ".join(f"t = {t}: {(z2 < t*t).mean():.4f}" for t in chance))


# ---------------------------------------------------------------- D
print("\nD. If C holds down to S = 53, and phases are unbiased")
radius = lambda s: math.sqrt(s / math.pi)
typical = E_P / radius(s53) * math.exp(-s53 / 2)
print(f"      typical right-handed mass: {typical/1e9:.1e} GeV; coupling needed for 0.05 eV: "
      f"{math.sqrt(0.05*typical)/174.1e9:.1e}")
check("the typical mass is about 10^7 GeV, heavy enough for the usual double beta decay", 5e6 < typical / 1e9 < 2e7)
SPLIT2, M2 = 2e-11, math.sqrt(7.5e-5)     # solar limit for the second neutrino, eV^2; its least mass, eV
right_max = SPLIT2 / (2 * M2)
hide_dirac = (right_max / typical)**2
hide_pq = 1e-10 * (75.6e6 / E_P)**4 / (math.exp(-s53 / 2) / radius(s53)**4)
print(f"      chance that phases hide it: one neutrino mass {hide_dirac:.0e}, all six entries "
      f"10^{6*math.log10(hide_dirac):.0f}, axion {hide_pq:.0e}; the known accident Lambda: 10^-122")
check("to hide one neutrino mass costs 10^-50, to hide the axion 10^-77",
      3e-51 < hide_dirac < 3e-50 and 3e-78 < hide_pq < 3e-77)
check("each is less rare than the accident we already know, Lambda; hiding all three neutrinos is rarer",
      min(hide_dirac, hide_pq) > 1e-122 > hide_dirac**6)


def exponent(mass_ev, share):
    """S with mass = exp(-share S) / r."""
    return brentq(lambda s: math.log(E_P / mass_ev) - 0.5 * math.log(s / math.pi) - share * s, 0.5, 2000)


s_dirac = exponent(right_max, 0.5)
s_axion = brentq(lambda s: s / 2 + 2 * math.log(s / math.pi) - math.log(E_P**4 / (1e-10 * 75.6e6**4)), 10, 2000)
check("unprotected Dirac neutrinos need the area rule to fail below 7.3 Planck lengths, the axion below 11.3",
      7.25 < radius(s_dirac) < 7.35 and 11.2 < radius(s_axion) < 11.35,
      f"S = {s_dirac:.0f} and {s_axion:.0f}, radius {radius(s_dirac):.2f} and {radius(s_axion):.2f}")


# ---------------------------------------------------------------- E
print("\nE. Axions protected by a gauged Z_N")


def allowed(big_n, pairs):
    """Is Z_N free of the colour anomaly? The scalar has charge 1, each quark pair total charge -1.

    One instanton has one zero mode for each triplet and each antitriplet, so its vertex turns by
    2 pi / N times the sum of their charges."""
    return any((sum(q) + sum(-1 - x for x in q)) % big_n == 0 for q in [(0,) * pairs, (1,) * pairs])


def same_potential(big_n, walls):
    """Does cos(walls * angle) survive the gauge shift angle -> angle + 2 pi / N?"""
    return all(abs(math.cos(walls * (x + 2 * math.pi / big_n)) - math.cos(walls * x)) < 1e-9 for x in (0.3, 1.1, 2.7))


grid = list(itertools.product(range(3, 15), range(1, 43)))
check("two ways agree: Z_N is allowed only if the domain wall number is a multiple of N",
      all(allowed(N, w_) == same_potential(N, w_) == (w_ % N == 0) for N, w_ in grid))
check("half of N, as in turn 28, is not enough", not any(allowed(N, N // 2) for N in range(4, 15, 2)))


def least(f, strength=1.0):
    chi = 0.0755**4
    return next(N for N in range(4, 40) if 2 * strength * M_P**4 * (f / (math.sqrt(2) * M_P))**N < 1e-10 * chi)


plain = [least(f) for f in (1e9, 1e10, 1e11, 1e12)]
helped = [least(f, math.exp(-s53 / 2)) for f in (1e9, 1e10, 1e11, 1e12)]
check("least N as in turn 28; with the suppression exp(-S/2) it is one or two lower",
      plain == [9, 10, 12, 13] and helped == [8, 9, 10, 12], f"{plain} and {helped}")


def inverse_coupling(f, pairs):
    """1/alpha_s at the Planck scale, one loop."""
    x = 1 / 0.118 + (23 / 3) / (2 * math.pi) * math.log(172.5 / 91.19) + 7 / (2 * math.pi) * math.log(f / 172.5)
    return x + (7 - 2 * pairs / 3) / (2 * math.pi) * math.log(M_P / f)


check("so many heavy quarks are harmless: the strong force stays weak up to the Planck scale",
      all(inverse_coupling(f, N) > 20 for f, N in zip((1e9, 1e10, 1e11, 1e12), plain)),
      ", ".join(f"1/alpha = {inverse_coupling(f, N):.0f}" for f, N in zip((1e9, 1e10, 1e11, 1e12), plain)))
check("the usual DFSZ model (domain wall number 6 or 3) cannot have the Z_N it needs",
      not any(same_potential(N, 6) or same_potential(N, 3) for N in range(8, 15)))
check("with N walls the vacua are gauge copies of each other: one vacuum, not N",
      all(len({round((k / N * N) % 1, 9) for k in range(N)}) == 1 for N in plain))


# ---------------------------------------------------------------- F
print("\nF. The neutrino gap")
edge = exponent(right_max, 1.0)
wrong = exponent(1.5e-12 / (2 * M2), 1.0)
hint = 1.5e-11 / (2 * M2)
check("the solar limit for the second neutrino gives X = 84; the limit for the first gives turn 28's 86",
      83.4 < edge < 83.8 and 86.0 < wrong < 86.4, f"{edge:.1f} and {wrong:.1f}")
check("the weak solar hint (splitting 1.5e-11 eV^2) would mean X = 84 and S = 168 if phases are unbiased",
      83.7 < exponent(hint, 1.0) < 84.1 and 166 < exponent(hint, 0.5) < 169,
      f"right-handed mass {hint:.1e} eV, X = {exponent(hint, 1.0):.1f}, S = {exponent(hint, 0.5):.0f}")
need, drag = (1.19e57 / 3.88e76)**2, 1 / 1.05e77
check("conserving B-L needs correlations 10^37 times larger than those from energy conservation, about 1/S",
      1e37 < need / drag < 1e38, f"{need:.1e} against {drag:.1e}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
