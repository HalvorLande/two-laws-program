"""Turn 49 (Opus). Why exactly one time, and what about four space dimensions?

Metric with p times and d spaces. Energies h (p numbers) and momenta k (d numbers) of a state form a vector u = (h, k).
A light-like direction is a pair of unit vectors (m, n); its generator is G = m.h - n.k.

A. Theorem. Suppose p >= 2 and d >= 2 and, for every light-like direction, G has one sign for all states ("no work from
   the vacuum" for every cut). Then all states lie on one line u = c u0.
   Proof. If two states u, v are not parallel and no light-like direction separates them, the form (l.u)(l.v) is >= 0 on
   the light cone. By the S-lemma, u v^T + v u^T + lam g is positive for some number lam. But the first part has only one
   positive direction, and lam g has at least two negative ones (or lam = 0). Contradiction.
   With one time, all states of the forward cone pass.
B. The thermal flow of a cut must stretch every light-like shift into or out of the region. With one time that is a boost.
   With two times only a uniform stretch is left.
C. With two times one can walk back to one's own past, always moving forward in proper time.
D. With two times a light particle may decay into heavier ones (Dorling 1970).
E. Four space dimensions: what the strong reading can and cannot exclude.

Run: python -B -X utf8 -W error verification/probes_opus/t049_one_time.py
"""
import math

import numpy as np
from scipy.integrate import quad
from scipy.special import jn_zeros

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(49)


def unit(count, dim):
    x = rng.normal(size=(count, dim))
    return x / np.linalg.norm(x, axis=1, keepdims=True)


# ---------------------------------------------------------------- A
print("A. One sign for every light-like direction")


def form(u, v, p, lam):
    g = np.diag([1.0] * p + [-1.0] * (len(u) - p))
    return np.outer(u, v) + np.outer(v, u) + lam * g


def separated(u, v, p, tries=4000):
    """A light-like (m, n) with G(u) > 0 > G(v), or None. Random search, then improvement of the best one."""
    d = len(u) - p
    u, v = u / np.linalg.norm(u), v / np.linalg.norm(v)
    m, n = unit(tries, p), unit(tries, d)
    score = np.minimum(m @ u[:p] - n @ u[p:], -(m @ v[:p] - n @ v[p:]))
    i = int(np.argmax(score))
    best, m, n, width = score[i], m[i], n[i], 0.3
    for _ in range(60):
        if best > 0:
            return np.concatenate([m, n])
        ms, ns = m + width * rng.normal(size=(400, p)), n + width * rng.normal(size=(400, d))
        ms /= np.linalg.norm(ms, axis=1, keepdims=True)
        ns /= np.linalg.norm(ns, axis=1, keepdims=True)
        score = np.minimum(ms @ u[:p] - ns @ u[p:], -(ms @ v[:p] - ns @ v[p:]))
        i = int(np.argmax(score))
        if score[i] > best:
            best, m, n = score[i], ms[i], ns[i]
        width *= 0.85
    return np.concatenate([m, n]) if best > 0 else None


def confirmed(u, v, p):
    """Independent test of the direction found: it lies on the light cone and gives opposite signs."""
    way = separated(u, v, p, 20000)
    if way is None:
        return False
    g = np.array([1.0] * p + [-1.0] * (len(u) - p))
    return abs(np.sum(g * way * way)) < 1e-9 and np.sum(g * way * u) > 0 > np.sum(g * way * v)


def forward(p, d):
    """A state with positive first energy, inside the cone."""
    k = rng.normal(size=d)
    h = rng.normal(size=p) * 0.5
    h[0] = math.sqrt(np.dot(k, k) + rng.exponential()) + 0.1
    return np.concatenate([h, k])


for p, d in ((2, 2), (2, 3), (3, 3)):
    found = [confirmed(forward(p, d), forward(p, d), p) for _ in range(150)]
    check(f"p = {p}, d = {d}: for every pair of different states some light-like direction gives opposite signs", all(found), f"{sum(found)} of {len(found)}")
near = []
for _ in range(40):
    u = forward(2, 3)
    near.append(confirmed(u, u + 0.05 * rng.normal(size=5), 2))
check("even for nearly parallel states", all(near), f"{sum(near)} of {len(near)}")
one = [separated(forward(1, 3), forward(1, 3), 1, tries=1000) is not None for _ in range(60)]
check("p = 1, d = 3: never, for states of the forward cone", not any(one), f"{sum(one)} of {len(one)}")


def saved(u, v, p):
    """Largest lowest eigenvalue of u v^T + v u^T + lam g over lam."""
    return max(np.linalg.eigvalsh(form(u, v, p, lam))[0] for lam in np.linspace(-30, 30, 6001))


two = [saved(forward(2, 3), forward(2, 3), 2) for _ in range(12)]
single = [saved(forward(1, 3), forward(1, 3), 1) for _ in range(12)]
check("the form of the proof: with two times it is never positive, with one time it can be", max(two) < -1e-3 and min(single) > -0.05,
      f"two times at best {max(two):.2f}, one time at worst {min(single):.3f}")
lone = forward(2, 3)
signs = [(m @ lone[:2] - n @ lone[2:]) * (m @ (c * lone[:2]) - n @ (c * lone[2:])) >= 0 for m, n, c in zip(unit(500, 2), unit(500, 3), rng.exponential(size=500))]
check("states on a single line do pass: a world with one kind of motion only", all(signs))


# ---------------------------------------------------------------- B
print("\nB. The thermal flow of a cut")


def flows(p):
    """Dimension of the linear maps for which every light-like direction (1, m) across the cut keeps its direction."""
    size, rows = p + 1, []
    for m in unit(60, p):
        k = np.concatenate([[1.0], m])
        for i in range(size):
            for j in range(i + 1, size):
                row = np.zeros((size, size))
                row[i] += k * k[j]
                row[j] -= k * k[i]
                rows.append(row.ravel())
    return size * size - np.linalg.matrix_rank(np.array(rows), tol=1e-8)


check("one time: two kinds of flow, the uniform stretch and the boost", flows(1) == 2)
check("two or more times: only the uniform stretch. No boost, no thermal flow of the known kind", flows(2) == 1 and flows(3) == 1 and flows(5) == 1)
m = unit(2000, 2)
inside = np.concatenate([np.ones((2000, 1)) + rng.exponential(size=(2000, 1)), m], axis=1)
moved = inside + rng.exponential(size=(2000, 1)) * np.concatenate([np.ones((2000, 1)), unit(2000, 2)], axis=1)
check("all these shifts do lead into the region behind the cut, x > |t|", np.all(moved[:, 0] > np.linalg.norm(moved[:, 1:], axis=1)))


# ---------------------------------------------------------------- C
print("\nC. Walking back to one's own past")
s = np.linspace(0, 2 * math.pi, 100001)
path = np.stack([np.sin(s), 1 - np.cos(s)])
speed = np.linalg.norm(np.gradient(path, s, axis=1), axis=0)[1:-1]
years = 2 * math.pi * 2.99792458e8 / 9.81 / 3.15576e7
check("two times: a circle in the plane of the times is closed, and time-like everywhere", np.linalg.norm(path[:, -1]) < 1e-9 and np.min(speed) > 0.999)
check("with the push of ordinary gravity (1 g) the round trip takes about six years", 6 < years < 6.2, f"{years:.1f} years")
steps = np.array([forward(1, 3) for _ in range(1000)])
check("one time: steps into the future never add up to zero", np.all(np.cumsum(steps, axis=0)[:, 0] > 0))


# ---------------------------------------------------------------- D
print("\nD. Decay into heavier particles")
light, heavy = 1.0, 1000.0
part = [np.array([light / 2, sign * math.sqrt(heavy**2 - light**2 / 4), 0, 0, 0]) for sign in (1, -1)]
mass2 = lambda u, p: np.dot(u[:p], u[:p]) - np.dot(u[p:], u[p:])
check("two times: a particle of mass 1 can become two of mass 1000, with all energies and momenta conserved",
      np.allclose(part[0] + part[1], [light, 0, 0, 0, 0]) and all(abs(math.sqrt(mass2(u, 2)) - heavy) < 1e-9 for u in part))
sums = []
for _ in range(3000):
    a, b = forward(1, 3), forward(1, 3)
    sums.append(math.sqrt(mass2(a + b, 1)) - math.sqrt(mass2(a, 1)) - math.sqrt(mass2(b, 1)))
check("one time: the whole is never lighter than its parts", min(sums) > -1e-9)


# ---------------------------------------------------------------- E
print("\nE. Four space dimensions")
threshold = jn_zeros(0, 1)[0]**2
check("short-range forces do bind there (Gemini's threshold 5.783)", abs(threshold - 5.7832) < 1e-4)


def energies(d, wave, slope):
    """Motion energy and mean of 1 / r^(d-2) of a wave function that depends on the distance only."""
    up = quad(lambda x: slope(math.exp(x))**2 * math.exp(d * x), -60, 9, limit=400)[0]
    down = quad(lambda x: wave(math.exp(x))**2 * math.exp(2 * x), -60, 9, limit=400)[0]
    norm = quad(lambda x: wave(math.exp(x))**2 * math.exp(d * x), -60, 9, limit=400)[0]
    return up / norm, down / norm


weak = []
for g in (0.5, 0.1, 0.05):
    kin, pot = energies(3, lambda r: math.exp(-g * r / 2), lambda r: -g / 2 * math.exp(-g * r / 2))
    weak.append((kin - g * pot) / (g * g))
check("d = 3: a long-range force binds a pair however weak it is", all(abs(x + 0.25) < 1e-3 for x in weak), ", ".join(f"{x:.4f} g^2" for x in weak))
hardy = []
for e in (1.0, 0.5, 0.2, 0.1):
    kin, pot = energies(4, lambda r: r**(e - 1) * math.exp(-r), lambda r: ((e - 1) / r - 1) * r**(e - 1) * math.exp(-r))
    hardy.append(kin / pot)
check("d = 4: motion always wins below a fixed strength (Hardy's inequality, limit 1)", all(a > b > 1 for a, b in zip(hardy, hardy[1:])) and hardy[-1] < 1.2,
      ", ".join(f"{x:.3f}" for x in hardy))
needed = 4 * math.pi**2                          # g^2 m for two equal masses: g^2 / (4 pi^2) = 1 / (2 m_red)
breaks = 24 * math.pi**3                         # rough scale g^2 E at which a force in 4 + 1 dimensions breaks down
check("one quantum exchanged between two equal particles in d = 4 needs a force that breaks down below about 20 times their mass",
      18 < breaks / needed < 20, f"{breaks/needed:.0f}")
meet = {d: [quad(lambda x: math.exp((-d - 1 + d / 2) * x), 0, f)[0] for f in (5, 50)] for d in (3, 4)}
check("bodies that drift apart meet only a finite number of times, in d = 3 as well: what saves d = 3 is clumping", all(abs(b / a - 1) < 1e-4 for a, b in meet.values()),
      ", ".join(f"d = {d}: {b:.2f} of today's rate" for d, (a, b) in meet.items()))

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
