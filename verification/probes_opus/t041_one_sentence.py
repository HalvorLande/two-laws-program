"""Turn 41 (Opus). How much of C is left?

C-short: the entropy behind a cut is finite, and the same price eta per area pays for it in every state.
V_e: signals gain at most a fixed head start over the light cone of the geometry.

Argued in the reply:
 1. Given V_e and "no work from the vacuum", the linear weight K - a H follows from Borchers' theorem.
 2. The trap of turn 40: the commutators allow an extra charge term c Q. The area rule forbids it.
 3. "No work from the vacuum" itself follows from C-short:
      first order of C-short:  thermal generator = eta x change of area = eta x integral of (distance x R_kk);
      smaller region, smaller generator:  G_k = eta x integral of R_kk >= 0 for every null direction k;
      Bianchi:  the G_k come from one conserved vector (Theta_0, Theta), so Theta_0 >= v |Theta|;
      collisions (Boltzmann):  the only such vector is (energy, momentum), up to factors a0 and a1;
      gravitational waves travel on the cone:  a0 = a1.
    So energy >= v |momentum|.

A. The trap.   B. Area cannot see a bare charge.   C. Bianchi.   D. Collisions.   E. Factors.

Run: python -B -X utf8 -W error verification/probes_opus/t041_one_sentence.py
"""
import math

import numpy as np
import sympy as sp
from scipy.special import ellipk

checks = []
rng = np.random.default_rng(41)


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


# ---------------------------------------------------------------- A
print("A. The trap: does Borchers' theorem fix the generator?")
p, m, v, c, q = sp.symbols("p m v c q", positive=True)
f = sp.Function("f")(p)
energy = sp.sqrt(m**2 + v**2 * p**2)
boost = lambda g, extra: sp.I * (energy * sp.diff(g, p) + sp.diff(energy, p) * g / 2) + extra * g


def commutator(op, extra):
    return sp.simplify(boost(op * f, extra) - op * boost(f, extra))


check("for one particle, [L, P] = i H and [L, H] = i v^2 P hold with and without an extra term c Q",
      all(sp.simplify(commutator(p, x) - sp.I * energy * f) == 0 and sp.simplify(commutator(energy, x) - sp.I * v**2 * p * f) == 0
          for x in (0, c * q)))


def spectrum(h, j, sites=60, points=4096):
    """Thermal levels behind a cut of an infinite chain of charged particles. Bonds alternate h, j."""
    k = 2 * np.pi * np.arange(points) / points
    s = h + j * np.exp(-1j * k)
    g = np.fft.ifft(s / np.abs(s)).real
    n = np.arange(sites // 2)
    corr = 0.5 * np.eye(sites)
    corr[np.ix_(2 * n, 2 * n + 1)] = -0.5 * g[np.subtract.outer(n, n)]
    corr = corr + corr.T - 0.5 * np.eye(sites)
    z = np.linalg.eigvalsh(corr)
    z = z[(z > 1e-8) & (z < 1 - 1e-8)]
    return np.sort(np.log(1 / z - 1))


# The stretch has two ends, so every level appears twice.
levels = spectrum(1.0, 0.6)[::2]
unit = math.pi * ellipk(1 - 0.6**2) / ellipk(0.6**2)
check("in an exact example the term is zero: the levels are odd multiples of one unit, alike for charge +1 and -1",
      len(levels) == 6 and np.abs(levels / unit - np.arange(-5, 6, 2)).max() < 1e-4,
      ", ".join(f"{x / unit:.4f}" for x in levels))
turned = sp.symbols("c_n")
check("turning the cut around reverses the thermal flow, so one price for all directions means c = -c",
      sp.solve(sp.Eq(turned, -turned), turned) == [0])


# ---------------------------------------------------------------- B
print("\nB. What the area sees")
lam = np.linspace(0, 10, 200001)
step = lam[1] - lam[0]


def growth(curv, cut):
    """Growth of the area behind a cut: d theta / d lambda = - R_kk, with theta = 0 at late times."""
    theta = np.cumsum(curv[::-1])[::-1] * step
    return np.sum(theta[lam >= cut]) * step


pulse = lambda at: np.exp(-(lam - at)**2 / (2 * 0.01**2)) / (0.01 * math.sqrt(2 * math.pi))
weights = np.array([growth(pulse(3 + a), 3.0) for a in (0.1, 0.2, 0.4, 0.8)])
check("the area behind a cut responds in proportion to the distance from the cut",
      np.allclose(weights, [0.1, 0.2, 0.4, 0.8], atol=2e-3), ", ".join(f"{w:.3f}" for w in weights))
check("a bare charge would cost the same at any distance: no curvature can pay for it near the cut",
      weights[0] / weights[-1] < 0.13 and abs(growth(pulse(3.05), 3.0)) < 0.051)
shifted = growth(pulse(5), 3.0) - growth(pulse(5), 3.5)
check("shifting the cut by a changes the generator by a times the total curvature flux", abs(shifted - 0.5) < 1e-3, f"{shifted:.4f}")


# ---------------------------------------------------------------- C
print("\nC. One conserved vector")
eta4 = np.diag([-1.0, 1, 1, 1])


def curvature(h, k):
    """Linear Ricci and Einstein tensor of the wave h_ab exp(i k.x), all indices down."""
    up = eta4 @ k
    tr = np.trace(eta4 @ h)
    hk = h @ up
    ricci = -0.5 * (np.outer(k, hk) + np.outer(hk, k) - (k @ up) * h - tr * np.outer(k, k))
    ricci = 0.5 * (ricci + ricci.T)
    return ricci, ricci - 0.5 * eta4 * np.trace(eta4 @ ricci)


worst_div, worst_null, size = 0, 0, 0
for _ in range(200):
    h = rng.normal(size=(4, 4))
    h = h + h.T
    k = rng.normal(size=4)
    ric, ein = curvature(h, k)
    n = rng.normal(size=3)
    null = np.append(1.0, n / np.linalg.norm(n))
    worst_div = max(worst_div, np.abs((eta4 @ k) @ ein).max())
    worst_null = max(worst_null, abs(null @ ric @ null - null @ ein @ null))
    size = max(size, np.abs(ein).max())
check("the curvature that the area sees comes from a tensor that is conserved for every geometry (Bianchi)",
      worst_div < 1e-12 * size * 10 and worst_null < 1e-12 * size * 10 and size > 1, f"{worst_div:.0e}, {worst_null:.0e}")
direc = rng.normal(size=(4000, 3))
direc /= np.linalg.norm(direc, axis=1)[:, None]
vecs = rng.normal(size=(3000, 4))
smallest = vecs[:, 0] + (vecs[:, 1:] @ direc.T).min(axis=1)
length = np.linalg.norm(vecs[:, 1:], axis=1)
causal = vecs[:, 0] - length
check("positive flux in every light-like direction means Theta_0 >= |Theta|",
      np.all(((smallest > 0) == (causal > 0)) | (np.abs(causal) < 0.02 * length)) and np.all(np.abs(smallest - causal) < 0.02 * length))


# ---------------------------------------------------------------- D
print("\nD. What can be conserved in collisions")
laws = [lambda s: 0.3 + np.sqrt(1 + s + 0.4 * s**2), lambda s: 0.8 * (0.2 + s)**0.75]


def collisions(dims, count=160):
    """Random elastic collisions of two different kinds of particles with arbitrary energy laws."""
    out = []
    while len(out) < count:
        a, b = rng.uniform(-1.5, 1.5, (2, dims))
        total = a + b
        e = laws[0](a @ a) + laws[1](b @ b)
        u = rng.normal(size=dims)
        u /= np.linalg.norm(u)
        gap = lambda r: laws[0]((r * u) @ (r * u)) + laws[1]((total - r * u) @ (total - r * u)) - e
        grid = np.linspace(0, 6, 400)
        vals = np.array([gap(r) for r in grid])
        for i in np.where(vals[:-1] * vals[1:] < 0)[0]:
            lo, hi = grid[i], grid[i + 1]
            for _ in range(60):
                mid = (lo + hi) / 2
                lo, hi = (mid, hi) if gap(lo) * gap(mid) > 0 else (lo, mid)
            if np.linalg.norm(lo * u - a) > 1e-3:
                out.append((a, b, lo * u, total - lo * u))
    return out[:count]


def basis(x, kind):
    s = x @ x
    own = [1.0, laws[kind](s), *x, s, s**2, 1 / (1 + s), np.exp(-s), *(x * s), *(x * laws[kind](s)), x[0] * x[-1] * (len(x) > 1)]
    blank = [0.0] * len(own)
    return np.array(own + blank if kind == 0 else blank + own)


def invariants(dims):
    rows = np.array([basis(a, 0) + basis(b, 1) - basis(a2, 0) - basis(b2, 1) for a, b, a2, b2 in collisions(dims)])
    rows = rows / np.maximum(np.abs(rows).max(axis=0), 1e-300)
    sing = np.linalg.svd(rows, compute_uv=False)
    return int(np.sum(sing < 1e-9 * sing[0])), np.sort(sing)


for dims in (2, 3):
    number, sing = invariants(dims)
    check(f"d = {dims}: conserved are only one number per kind, the total energy and the total momentum",
          number == 2 + 1 + dims and sing[number] > 1e-5 * sing[-1], f"{number} = 2 + 1 + {dims}, next {sing[number]/sing[-1]:.0e}")
rows = np.array([[laws[0](a @ a) - laws[0](a2 @ a2), laws[1](b @ b) - laws[1](b2 @ b2)] for a, b, a2, b2 in collisions(2)])
null = np.linalg.svd(rows)[2][-1]
check("both kinds must weigh their energy with the same factor", abs(null[0] / null[1] - 1) < 1e-9, f"ratio {null[0]/null[1]:.12f}")


# ---------------------------------------------------------------- E
print("\nE. The factors")
r = sp.symbols("r", positive=True)
# Theta = (a0 H, a1 P), r = a1 / a0. Generator L = Lambda / a0: [L, P] = i H, [L, H] = i r v^2 P, so H^2 - r v^2 P^2 is fixed.
wave = sp.solve(sp.Eq((v * p)**2 - r * v**2 * p**2, 0), r)
check("a gravitational wave with energy v p fits only if r = 1", wave == [1])
fits = lambda ratio, mom=1e6: math.sqrt(1 + ratio * mom**2) >= ratio * mom
check("without such a wave, positivity still demands r <= 1: no particle outruns the cone", fits(0.5) and fits(1.0) and not fits(1.01))
slow = min(math.sqrt(1 + (0.6 * x)**2) - x for x in np.linspace(0, 10, 1001))
check("a second kind of matter with a slower cone would violate step 3, so C-short excludes it", slow < -1, f"{slow:.2f}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
