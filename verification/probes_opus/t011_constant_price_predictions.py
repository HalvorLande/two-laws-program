"""Turn 11 (Opus): what does one universal sealing price (axiom C) forbid?

A. If DESI's w(z) is real and gravity explains the phantom part, how much must G vary,
   and how strong an extra force comes with it?
B. The same, if energy passes between dark energy and dark matter instead.
C. How long could a separate sector really have w < -1?
D. Two species with different light cones: tilted cuts, not boosts, force one cone.
E. Does Paper 2's entropy inequality already give a second law at a horizon?

Run: python -B -X utf8 verification/probes_opus/t011_constant_price_predictions.py
"""
import math

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.linalg import expm
from scipy.optimize import linprog

rng = np.random.default_rng(11)
checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))


# DESI DR2 posterior means (arXiv:2503.14738) and the recalibrated DES sample (arXiv:2511.07517).
# The Omega_m of the last entry is set by hand to a typical value.
FITS = {"DESI+CMB": (-0.42, -1.75, 0.353), "+Pantheon+": (-0.838, -0.62, 0.311), "+Union3": (-0.667, -1.09, 0.328),
        "+DESY5 (old)": (-0.752, -0.86, 0.319), "+DES recalibrated": (-0.803, -0.72, 0.315)}
H0_YR = 67.4 / 3.0857e19 * 3.15576e7


def background(w0, wa, om, zmax=2.4, n=121):
    N = np.linspace(-math.log(1 + zmax), 0, n)
    a = np.exp(N)
    de = (1 - om) * a ** (-3 * (1 + w0 + wa)) * np.exp(-3 * wa * (1 - a))
    m = om * a**-3
    E2 = m + de
    w = w0 + wa * (1 - a)
    return N, a, m / E2, de / E2, w, -1.5 * (m + (1 + w) * de) / E2      # last: d ln H / dN


# ---------------------------------------------------------------- A
print("A. Smallest change of G that turns DESI's w(z) into healthy physics")


def least_variation(w0, wa, om, cap=None, drift=None, zmax=2.4, n=121):
    """F(N) = G_today / G(N). A scalar with coupling F R / 2 needs
         Q = phi_dot^2 / H^2 = -2 F h' - rho_m / H^2 - F'' - h' F' + F' >= 0.
       It also adds a force between masses, a fraction g = F_phi^2 / (2F + 3 F_phi^2) of gravity, with
       F_phi^2 = F'^2 / Q. A cap on g means Q >= k F'^2 with k = (1 - 3g) / (2g) (F = 1 in this small term).
       That is a convex condition, imposed here by adding tangent lines until it holds.
       Minimizes max |F - 1| with F(0) = 1. drift: limit on |F'(0)|, today's change per Hubble time."""
    N, a, m, de, w, hp = background(w0, wa, om, zmax, n)
    dx, k = N[1] - N[0], 0.0 if cap is None else (1 - 3 * cap) / (2 * cap)
    rows, rhs, base, first = [], [], [], []
    for i in range(1, n - 1):
        q, d = np.zeros(n + 1), np.zeros(n + 1)
        d[i - 1:i + 2] = np.array([-1, 0, 1]) / (2 * dx)
        q[i - 1:i + 2] = -np.array([1, -2, 1]) / dx**2
        q += (1 - hp[i]) * d
        q[i] -= 2 * hp[i]
        base.append(q)
        first.append(d)
        rows.append(-q)
        rhs.append(-3 * m[i])
    base, first, m3 = np.array(base), np.array(first), 3 * m[1:-1]
    for i in range(n):
        for sgn in (1, -1):
            row = np.zeros(n + 1)
            row[i], row[n] = sgn, -1
            rows.append(row)
            rhs.append(sgn)
    if drift is not None:
        for sgn in (1, -1):
            row = np.zeros(n + 1)
            row[n - 1], row[n - 2] = sgn / dx, -sgn / dx
            rows.append(row)
            rhs.append(drift)
    eq = np.zeros((1, n + 1))
    eq[0, n - 1] = 1
    for _ in range(60):
        r = linprog(np.eye(n + 1)[n], A_ub=np.array(rows), b_ub=np.array(rhs), A_eq=eq, b_eq=[1.0],
                    bounds=[(0.2, 5)] * n + [(0, None)], method="highs")
        assert r.status == 0, r.message
        d = first @ r.x
        gap = k * d**2 - (base @ r.x - m3)
        bad = np.where(gap > 1e-6)[0]
        if k == 0 or len(bad) == 0:
            return r.x[n], r.x[:n]
        for i in bad:                                        # Q >= k (2 t F' - t^2), tangent at t = F'
            rows.append(2 * k * d[i] * first[i] - base[i])
            rhs.append(k * d[i] ** 2 - m3[i])
    raise RuntimeError("no convergence")


check("control: a cosmological constant needs no change of G", least_variation(-1.0, 0.0, 0.315)[0] < 1e-9)
check("control: ordinary w > -1 needs none either", least_variation(-0.9, 0.05, 0.315)[0] < 1e-9)
LLR = 1.5e-14 / H0_YR                                        # lunar laser ranging, per Hubble time
CAPS = (None, 0.05, 0.02, 0.01, 0.005)
print("      largest change of G needed since z = 2.4, today's drift within the lunar-laser limit;")
print("      columns: largest extra force allowed between masses")
print("      " + " " * 20 + "".join(f"{'any' if c is None else f'{100 * c:.1f}%':>8s}" for c in CAPS))
table = {}
for name, fit in FITS.items():
    table[name] = [least_variation(*fit, cap=c, drift=LLR) for c in CAPS]
    print(f"      {name:20s}" + "".join(f"{100 * t[0]:7.2f}%" for t in table[name]))
least = np.array([[t[0] for t in row] for row in table.values()])
check("some change of G is always needed", least.min() > 0.004, f"at least {100 * least.min():.1f}%")
check("but under 1% is enough: small, not several per cent", least[:, 0].max() < 0.01)
check("the weaker the extra force, the more G must change", np.all(np.diff(least, axis=1) > -1e-7))
sirens = [100 * np.max(np.abs(np.sqrt(1 / t[1]) - 1)) for row in table.values() for t in row]
print(f"      matching shift of gravitational-wave distances: {min(sirens):.2f}% to {max(sirens):.2f}%")
ref = least_variation(*FITS["+DES recalibrated"], cap=0.01, drift=LLR)[0]
fine = least_variation(*FITS["+DES recalibrated"], cap=0.01, drift=LLR, n=241)[0]
check("the result does not depend on the grid", abs(fine / ref - 1) < 0.05, f"{100 * ref:.3f}% and {100 * fine:.3f}%")


def survives(fit, g, zmax, p0=LLR):
    """Independent method. Going back in time, let F grow as fast as an extra force of at most g allows
    (Q = k F'^2 / F). No other history stays above this one, so if it collapses there is none."""
    (w0, wa, om), k = fit, (1 - 3 * g) / (2 * g)

    def rhs(x, y):
        a = math.exp(-x)
        de = (1 - om) * a ** (-3 * (1 + w0 + wa)) * math.exp(-3 * wa * (1 - a))
        m = om * a**-3
        h = -1.5 * (m + (1 + w0 + wa * (1 - a)) * de) / (m + de)
        return [y[1], -2 * y[0] * h - 3 * m / (m + de) - (1 - h) * y[1] - k * y[1] ** 2 / y[0]]

    crash = lambda x, y: y[1] + 30
    crash.terminal = True
    sol = solve_ivp(rhs, (0, math.log(1 + zmax)), [1.0, p0], method="LSODA", rtol=1e-8, atol=1e-10, events=crash)
    return sol.status == 0 and sol.y[0].min() > 0.5


def weakest_force(fit, zmax, steps=22):
    lo, hi = 1e-6, 0.33
    if survives(fit, lo, zmax):
        return 0.0
    for _ in range(steps):
        mid = math.sqrt(lo * hi)
        lo, hi = (lo, mid) if survives(fit, mid, zmax) else (mid, hi)
    return hi


def solvable(fit, g):
    try:
        least_variation(*fit, cap=g, drift=LLR, n=241)
        return True
    except AssertionError:
        return False


force = {k: (weakest_force(f, 2.4), weakest_force(f, 300)) for k, f in FITS.items()}
print("      weakest extra force that works at all, as a share of gravity (since z = 2.4 / since z = 300): "
      + ", ".join(f"{k} {100 * a:.2f}/{100 * b:.2f}%" for k, (a, b) in force.items()))
check("control: w > -1 needs no extra force", weakest_force((-0.9, 0.05, 0.315), 2.4) == 0)
check("every fit needs an extra force of at least 0.35% of gravity on all matter", min(a for a, b in force.values()) > 0.0035)
check("both methods agree on where solutions stop existing",
      all(solvable(FITS[k], 1.05 * a) and not solvable(FITS[k], 0.95 * a) for k, (a, b) in force.items()))


def fastest_drift(fit, n=121):
    """Smallest possible maximum of |F'| over the history."""
    N, a, m, de, w, hp = background(*fit, 2.4, n)
    dx = N[1] - N[0]
    A, b = [], []
    for i in range(1, n - 1):
        row = np.zeros(n + 1)
        row[i - 1:i + 2] = np.array([1, -2, 1]) / dx**2 - (1 - hp[i]) * np.array([-1, 0, 1]) / (2 * dx)
        row[i] += 2 * hp[i]
        A.append(row)
        b.append(-3 * m[i])
    for i in range(n - 1):
        for sgn in (1, -1):
            row = np.zeros(n + 1)
            row[i + 1], row[i], row[n] = sgn / dx, -sgn / dx, -1
            A.append(row)
            b.append(0)
    for sgn in (1, -1):
        row = np.zeros(n + 1)
        row[n - 1], row[n - 2] = sgn / dx, -sgn / dx
        A.append(row)
        b.append(LLR)
    eq = np.zeros((1, n + 1))
    eq[0, n - 1] = 1
    r = linprog(np.eye(n + 1)[n], A_ub=np.array(A), b_ub=np.array(b), A_eq=eq, b_eq=[1.0],
                bounds=[(0.2, 5)] * n + [(0, None)], method="highs")
    assert r.status == 0, r.message
    return r.x[n]


check("control: a cosmological constant and w > -1 need no drift",
      fastest_drift((-1.0, 0.0, 0.315)) < 1e-9 and fastest_drift((-0.9, 0.05, 0.315)) < 1e-9)
speed = {k: fastest_drift(f) / LLR for k, f in FITS.items()}
print("      fastest drift of G in the past, in units of today's limit: at least "
      + ", ".join(f"{k} {v:.0f}" for k, v in speed.items()))
check("G must once have drifted at least 20 times faster than is allowed today", min(speed.values()) > 20)
draws = rng.multivariate_normal([-0.803, -0.72], [[0.054**2, -0.9 * 0.054 * 0.21], [-0.9 * 0.054 * 0.21, 0.21**2]], 100)
need = np.array([weakest_force((w0, wa, 0.315), 2.4, 14) for w0, wa in draws])
print(f"      recalibrated DES, 100 draws (correlation -0.9 assumed): weakest force median {100 * np.median(need):.2f}%, "
      f"5% quantile {100 * np.quantile(need, 0.05):.2f}%, none needed in {np.mean(need == 0):.0%}")

# ---------------------------------------------------------------- B
print("B. Constant gravity, but dark energy and dark matter exchange energy")
low = {}
for name, fit in FITS.items():
    N, a, m, de, w, hp = background(*fit)
    dark = m * (fit[2] - 0.0493) / fit[2]                      # dark-matter part of the assumed a^-3 density
    lack = np.maximum(-(1 + w) * de, 0) / dark
    low[name] = (100 * lack.max(), 1 / a[lack.argmax()] - 1)
print("      dark matter must lie below the assumed a^-3 density by at least: " + ", ".join(f"{k} {v:.0f}% (z = {z:.1f})" for k, (v, z) in low.items()))
check("a few to fifteen per cent, largest between z = 0.5 and 1.5", all(2 < v < 20 and 0.5 < z < 1.5 for v, z in low.values()))

lacks = []
for w0, wa in draws:
    N, a, m, de, w, hp = background(w0, wa, 0.315)
    lacks.append(100 * np.max(np.maximum(-(1 + w) * de, 0) / (m * (0.315 - 0.0493) / 0.315)))
print(f"      recalibrated DES, same 100 draws: median {np.median(lacks):.1f}%, 5% quantile {np.quantile(lacks, 0.05):.1f}%")

# ---------------------------------------------------------------- C
print("C. A separate sector with w < -1 and quantum null energy condition: S'' <= (2 pi / hbar) T_kk")
HBAR, G, C = 1.054571817e-34, 6.67430e-11, 2.99792458e8
rho_c = 3 * (67.4e3 / 3.0857e22) ** 2 * C**2 / (8 * math.pi * G)
s_cmb = 2.9e9                                                  # nats per m^3, photons and neutrinos today
null_energy = 0.18 * 0.68 * rho_c
wait = 2 * s_cmb * HBAR / (2 * math.pi * null_energy)
print(f"      null energy density -{null_energy:.1e} J/m^3; with the entropy density of today's radiation: {wait:.0e} s")
check("a sector as rich in entropy as today's radiation could keep it up for under a picosecond", wait < 1e-12)

# ---------------------------------------------------------------- D
print("D. Species 2 has its own light cone, speed r < 1 (gravity and species 1: speed 1)")
r = 0.8
ks = rng.normal(size=(6, 2))
amp, phase = rng.normal(size=6), rng.uniform(0, 2 * np.pi, 6)


def stress(t, x, y):
    """Energy, momentum density and stress of a free field with speed r (sum of six waves)."""
    arg = ks[:, 0] * x + ks[:, 1] * y - r * np.hypot(*ks.T) * t + phase
    ft = (amp * r * np.hypot(*ks.T) * np.sin(arg)).sum()
    g = -(amp[:, None] * ks * np.sin(arg)[:, None]).sum(0)
    L = 0.5 * (ft**2 / r**2 - g @ g)
    return 0.5 * (ft**2 / r**2 + g @ g), -ft * g / r**2, np.outer(g, g) + L * np.eye(2)


def source(t, x, y, own_cone=True):
    e, p, s = stress(t, x, y)
    k = (1 / r, r, r) if own_cone else (1.0, 1.0, 1.0)
    M = np.zeros((3, 3))
    M[0, 0], M[0, 1:], M[1:, 0], M[1:, 1:] = k[0] * e, k[1] * p, k[1] * p, k[2] * s
    return M


def divergence(own_cone):
    h, worst = 1e-4, 0.0
    for q in rng.normal(size=(20, 3)):
        d = sum((source(*(q + h * np.eye(3)[i]), own_cone)[i] - source(*(q - h * np.eye(3)[i]), own_cone)[i]) / (2 * h) for i in range(3))
        worst = max(worst, np.abs(d).max())
    return worst


packet = lambda x, c: math.exp(-((x - c) / 0.4) ** 2)
slice_k = quad(lambda x: x * (packet(x, 3) + 0.5 * packet(x, 4)), 0, 12, limit=300)[0] / r
null_k = (quad(lambda t: t * (1 + r) ** 2 * packet((1 + r) * t, 3), 0, 12, limit=300)[0]
          + quad(lambda t: t * (1 - r) ** 2 * 0.5 * packet((1 - r) * t, 4), 0, 60, limit=600, points=[20])[0]) / r
check("its vacuum modular energy is the same on a time slice and on gravity's null plane", abs(slice_k / null_k - 1) < 1e-6)
own, plain = divergence(True), divergence(False)
check("gravity can respond consistently to species 2 through (e/r, r p, r sigma): that source is conserved", own < 1e-5, f"{own:.0e}")
check("control: the unmodified (e, p, sigma) is not conserved with gravity's light cone", plain > 1e-2, f"{plain:.1e}")
print(f"      so matter of species 2 at rest gravitates 1/r = {1 / r:.2f} times its energy")


def boost(metric, u):
    """Generator of boosts that keep the edge direction u fixed, normalized to eigenvalues +-1."""
    eps = np.zeros((3, 3, 3))
    for i, j, l in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        eps[i, j, l], eps[j, i, l] = 1, -1
    B = np.linalg.inv(metric) @ np.einsum("abc,c->ab", eps, u)
    return B / np.abs(np.linalg.eigvals(B).real).max()


cone1, cone2, k = np.diag([-1.0, 1, 1]), np.diag([-r * r, 1.0, 1]), np.array([1.0, 1, 0])
moved = expm(math.atanh(0.3) * boost(cone1, np.array([0.0, 0, 1]))) @ k            # boost with v = 0.3
check("a boost along the normal maps this horizon onto itself, so it cannot give a new condition",
      np.allclose(moved, moved[0] * k) and abs(moved[0] - 1) > 0.1, f"k is only rescaled, by {moved[0]:.3f}")
th = rng.uniform(0, 2 * np.pi, 5)
quanta = np.stack([-r * np.ones(5), np.cos(th), np.sin(th)], 1)           # momenta of species-2 quanta
modular = lambda metric, a: quanta @ boost(metric, np.array([0.0, 0, 1]) + a * k) @ k
tilts = (0.0, 0.5, 1.0, 2.0, 5.0)
ratio = np.array([modular(cone2, a) / modular(cone2, 0.0) for a in tilts])
print("      same quanta, same horizon, cut tilted by a: vacuum modular energy relative to a = 0")
print("      " + ", ".join(f"a = {a:g}: {x[0]:.3f}" for a, x in zip(tilts, ratio)))
expect = 1 / np.sqrt(1 + np.array(tilts) ** 2 * (1 - r * r))
check("it falls as 1 / sqrt(1 + a^2 (1 - r^2)), the same for every quantum", np.allclose(ratio, expect[:, None], rtol=1e-9))
check("control: for species 1 it does not depend on the tilt",
      all(np.allclose(modular(cone1, a), modular(cone1, 0.0)) for a in tilts))


def worst(f):
    """Lowest budget minus entropy for a mode with vacuum exponent f, priced as if f were 1."""
    S = lambda n: (n + 1) * math.log(n + 1) - n * math.log(n)
    n0, n1 = 1 / math.expm1(f), 1 / math.expm1(1.0)
    return (n1 - n0) - (S(n1) - S(n0))


check("so a source tuned to satisfy C on the straight cut breaks it on a tilted one", worst(1.0) == 0 and worst(expect[2]) < -1e-3,
      f"{worst(expect[2]):.1e} nats at a = 1")

# ---------------------------------------------------------------- E
print("E. Entropy under a hidden exchange: equal-weight rest state (Paper 2) and thermal rest state (horizon)")


def exchange(rest):
    """One hidden nearest-neighbour step with detailed balance for the given rest state."""
    n = len(rest)
    T = np.zeros((n, n))
    for i in range(n):
        for j in (i - 1, i + 1):
            if 0 <= j < n:
                T[i, j] = 0.5 * min(1.0, rest[j] / rest[i])
        T[i, i] = 1 - T[i].sum()
    return T


H = lambda p: -(p * np.log(p)).sum()
rel = lambda p, q: (p * np.log(p / q)).sum()
levels = np.arange(12)
thermal, flat = np.exp(-levels) / np.exp(-levels).sum(), np.ones(12) / 12
hot = np.exp(-0.3 * levels) / np.exp(-0.3 * levels).sum()
gain_flat = min(H(p @ exchange(flat)) - H(p) for p in rng.dirichlet(np.ones(12), 500))
loss = H(hot @ exchange(thermal)) - H(hot)
drop = max(rel(p @ exchange(thermal), thermal) - rel(p, thermal) for p in rng.dirichlet(np.ones(12), 500))
check("equal-weight rest state: entropy never falls, as in Paper 2", gain_flat > -1e-12)
check("thermal rest state: a hot mode loses entropy, so that inequality does not carry over", loss < -1e-3, f"{loss:.3f} nats")
check("what never rises is the distance to the rest state (energy cost minus entropy)", drop < 1e-12)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
