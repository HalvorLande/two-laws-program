"""Turn 31 (Opus). Why should the vacuum look the same to all moving observers (B7)?

A. A counterexample. In a quantum chain with a fixed grid, the vacuum is exactly thermal behind
   every cut, with a linear law like that of area. It still has a preferred frame. So C on one
   family of parallel cuts does not give boost invariance.
B. What the chain lacks: its thermal flow returns after a finite boost. A one-way flow cannot.
C. A gas with a rest frame does not violate C on fast-moving cuts either.
D. If the thermal flow of every horizon respects who can signal whom, the light cone is round.
E. Sizes: how far can boosts go in a world with a grid, or with finite room?
F. Audit of turn 30: C on one cut is blind to phases, C on two cuts is not.

Run:
python -B -X utf8 -W error verification/probes_opus/t031_one_way.py
"""
import itertools
import math

import numpy as np
from scipy.special import ellipk

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


# ---------------------------------------------------------------- A
print("A. A grid whose vacuum is exactly thermal behind every cut")
# Transverse Ising chain as a chain of Majorana modes c_1, c_2, ... with bonds h, 1, h, 1, ...
# Energy i/2 sum A_jk c_j c_k with A_{j,j+1} = bond_j. Vacuum correlations: Gamma = A (-A^2)^(-1/2).


def correlations(h, modes, points=4096):
    """Exact vacuum correlations of the infinite chain, restricted to `modes` neighbours."""
    p = 2 * np.pi * np.arange(points) / points
    symbol = (h - np.exp(-1j * p)) / np.abs(h - np.exp(-1j * p))
    g = np.fft.ifft(symbol).real                     # g[r] for a_n, b_(n-r)
    gamma = np.zeros((modes, modes))
    for j in range(modes):
        for k in range(modes):
            if j % 2 == 0 and k % 2 == 1:
                gamma[j, k] = g[(j // 2 - k // 2) % points]
                gamma[k, j] = -gamma[j, k]
    return gamma


def ladder(h, modes):
    """Sum over bonds of (distance from the cut) x (energy of the bond): the grid's boost generator."""
    b = np.zeros((modes, modes))
    for j in range(1, modes):
        b[j - 1, j] = j * (h if j % 2 else 1.0)
        b[j, j - 1] = -b[j - 1, j]
    return b


h = 1.25
size = 200
gamma, boost = correlations(h, size), ladder(h, size)
commutator = (boost @ gamma - gamma @ boost)[:size - 2, :size - 2]
wrong = boost.copy()
wrong[4, 5] *= 1.01
wrong[5, 4] *= 1.01
check("the vacuum behind a cut commutes exactly with the grid's boost generator",
      np.abs(commutator).max() < 1e-10 < 1e-3 < np.abs((wrong @ gamma - gamma @ wrong)[:size - 2, :size - 2]).max(),
      f"largest entry {np.abs(commutator).max():.0e}")


def levels(h, modes=240, count=4):
    """Pairs (level of the boost generator, level of -ln rho) for the modes nearest the cut."""
    value, vector = np.linalg.eigh(1j * ladder(h, modes))
    g = correlations(h, modes)
    near = [i for i in np.argsort(np.abs(value)) if value[i] > 1e-9 and
            (np.abs(vector[modes // 2:, i])**2).sum() < 1e-12][:count]
    out = []
    for i in near:
        u = vector[:, i]
        nu = abs((u.conj() @ (1j * g) @ u).real)
        out.append((value[i], 2 * math.atanh(nu)))
    return np.array(out)


found = levels(h)
slope = found[:, 1] / found[:, 0]
k = 1 / h
exact_slope, period = 2 / h * ellipk(1 - k * k), 2 / h * ellipk(k * k)
check("-ln rho is proportional to it: thermal, with a weight that grows linearly from the cut",
      np.ptp(slope[:3]) / slope[0] < 1e-6, f"ratio {slope[0]:.6f} for the lowest levels")
check("the ratio is the elliptic integral known from the corner transfer matrix",
      abs(slope[0] / exact_slope - 1) < 1e-8)
unruh = {x: 2 / x * ellipk(1 - 1 / x**2) * math.sqrt(x) / math.pi for x in (1.25, 1.05, 1.01, 1.001)}
check("for waves much longer than the grid step it becomes the value for boosts, 2 pi",
      abs(unruh[1.001] - 1) < 1e-6 and abs(unruh[1.25] - 1) > 1e-3,
      ", ".join(f"{x}: {v:.6f}" for x, v in unruh.items()))
plain = np.zeros((10, 10))
for j in range(9):
    plain[j, j + 1], plain[j + 1, j] = (1.0, -1.0) if j % 2 else (h, -h)
check("moving the cut by one site subtracts twice the plain energy beyond the new cut: the linear area law",
      np.allclose(ladder(h, 12)[2:, 2:] - ladder(h, 10), 2 * plain))

p = np.linspace(-np.pi, np.pi, 20001)
energy = np.sqrt(1 + h * h - 2 * h * np.cos(p))
speed = np.gradient(energy, p)
check("yet the grid has a preferred frame: energy squared is not p squared plus a constant",
      np.ptp((energy**2 - h * p**2)[np.abs(p) < 1]) > 0.05)
flux = energy * speed                                 # what boosting the energy gives
again = energy * np.gradient(flux, p)                 # boosting once more: should give the energy back
miss = again / (h * energy)
check("boosting the energy twice does not return the energy, so the boosts do not close",
      abs(miss[10000] - 1) < 1e-3 and miss[np.argmin(abs(p - 1))] < 0.6,
      f"factor {miss[10000]:.3f} at p = 0, {miss[np.argmin(abs(p-1))]:.3f} at p = 1; it is cos p")


top = np.abs(speed).max()
check("energy also flows the right way through every light-like cut", (energy * (top - np.abs(speed)) >= 0).all()
      and abs(top - 1) < 1e-4, "no wave outruns the fastest one, here 1 site per unit of time")


# ---------------------------------------------------------------- B
print("\nB. The grid's thermal flow comes back")
steps = np.diff(found[:, 0])
check("the levels of the boost generator are equally spaced", np.ptp(steps) / steps[0] < 1e-6 and abs(found[0, 0] * 2 / steps[0] - 1) < 1e-6)
check("so the flow repeats, with the period of a momentum that runs once around the grid",
      abs(2 * math.pi / steps[0] / period - 1) < 1e-6 and
      abs(np.trapezoid(1 / (2 * energy), p) / period - 1) < 1e-6, f"period {period:.4f}")
bad = 0
for n in range(1, 6):
    for f in itertools.permutations(range(n)):
        for bits in range(2**n):
            inside = {i for i in range(n) if bits >> i & 1}
            if all(f[i] in inside for i in inside) and any(f[i] in inside and i not in inside for i in range(n)):
                bad += 1
check("no reversible flow on up to 5 states is one-way for any set (the general proof is OneWay.agda)", bad == 0)


# ---------------------------------------------------------------- C
print("\nC. A gas with a rest frame, seen by fast-moving cuts")


def surplus(x):
    """eta dA minus dS for a chiral gas on a stretch of length L, in units of c/6. x = pi T L."""
    return x * x / 6 - (x + math.log1p(-math.exp(-2 * x)) - math.log(2 * x))


boosts = [surplus(0.2 * math.exp(chi)) for chi in range(0, 12)]
check("the surplus is positive for every boost, and it grows with the boost",
      all(s > 0 for s in boosts) and all(b > a for a, b in zip(boosts, boosts[1:])),
      f"{boosts[0]:.1e} to {boosts[-1]:.1e}")


# ---------------------------------------------------------------- D
print("\nD. A round light cone")
# A cone in 2+1 dimensions: rays (1, r(t) cos t, r(t) sin t).


def ray(shape, t):
    return np.array([1.0, shape(t) * math.cos(t), shape(t) * math.sin(t)])


def tangent(shape, t, d=1e-5):
    """Covector that vanishes on the plane touching the cone along ray t."""
    return np.cross(ray(shape, t), (ray(shape, t + d) - ray(shape, t - d)) / (2 * d))


def flow(shape, t1, t2, chi):
    """The only linear flow that stretches ray t1, shrinks ray t2 and fixes the edge of that horizon."""
    a, b = ray(shape, t1), ray(shape, t2)
    edge = np.cross(tangent(shape, t1), tangent(shape, t2))
    frame = np.column_stack([a, b, edge])
    return frame @ np.diag([math.exp(chi), math.exp(-chi), 1.0]) @ np.linalg.inv(frame)


def defect(shape, t1, t2, chi=0.7):
    """How far the flow carries rays of the cone off the cone."""
    worst = 0.0
    for t in np.linspace(0.05, 2 * math.pi, 60):
        x = flow(shape, t1, t2, chi) @ ray(shape, t)
        angle = math.atan2(x[2], x[1])
        worst = max(worst, abs(math.hypot(x[1], x[2]) / x[0] / shape(angle) - 1))
    return worst


def conic(q):
    """Radius of a tilted, stretched ellipse around an interior point."""
    s, off = q
    def r(t):
        c, d = math.cos(t), math.sin(t)
        a, b, e = c * c + s * d * d, -2 * off * c, off * off - 1
        return (-b + math.sqrt(b * b - 4 * a * e)) / (2 * a)
    return r


def glued(t):
    """Two different conics that meet smoothly at the rays t = 0 and t = pi."""
    return conic((1.0 if math.sin(t) >= 0 else 2.5, 0.0))(t)


def squashed(t):
    return (math.cos(t)**4 + math.sin(t)**4)**-0.25


pairs = [(0.0, math.pi), (0.4, 2.9), (1.0, 4.0), (5.0, 2.2), (0.3, 1.1)]
check("a round cone, also when squeezed and shifted, is kept by the flow of every horizon",
      all(defect(conic(q), *pr) < 1e-7 for q in ((1.0, 0.0), (2.0, 0.3)) for pr in pairs))
check("two glued conics pass for one horizon and fail for the others",
      defect(glued, *pairs[0]) < 1e-5 and all(defect(glued, *pr) > 1e-2 for pr in pairs[1:]),
      ", ".join(f"{defect(glued, *pr):.0e}" for pr in pairs))
check("a squashed cone fails for all of them", all(defect(squashed, *pr) > 1e-2 for pr in pairs))


# ---------------------------------------------------------------- E
print("\nE. Sizes")
rapidity = lambda x: 4 / math.sqrt(x) * ellipk(1 / x**2)
check("on a fine grid the flow repeats after a boost of 2 ln(8 / (mass x step))",
      all(abs(rapidity(1 + m) - 2 * math.log(8 / m)) < 3 * m * math.log(8 / m) for m in (1e-2, 1e-3, 1e-4)))
electron = 2 * math.log(8 * 1.220890e28 / 510998.95)
room = math.log(math.sqrt(3 / 2.846e-122))
proton = math.acosh(3.2e20 / 938.272e6)
print(f"      electrons on a Planck grid: repeats after {electron:.0f}; our horizon over the Planck length: {room:.0f}; "
      f"fastest cosmic ray seen: {proton:.0f}")
check("neither limit can be reached: the largest boost ever seen is 27", 26 < proton < 28 and electron > 100 and 139 < room < 142)

# ---------------------------------------------------------------- F
print("\nF. Audit of turn 30: how blind is C to phases?")
first, later_cut = ladder(h, 40), np.zeros((40, 40))
later_cut[2:, 2:] = ladder(h, 38)
_, basis = np.linalg.eigh(1j * first)
phases = basis @ np.diag(np.exp(1j * (3 * np.arange(40) % 7))) @ basis.conj().T
moved_first = phases @ first @ phases.conj().T - first
moved_later = phases @ later_cut @ phases.conj().T - later_cut
check("phases that leave the area of one cut alone do change the area of the next cut",
      np.abs(moved_first).max() < 1e-9 and np.abs(moved_later).max() > 0.1,
      f"changes {np.abs(moved_first).max():.0e} and {np.abs(moved_later).max():.1f}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
