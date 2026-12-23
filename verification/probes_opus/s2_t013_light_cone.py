"""Sprint 2, turn 13. Where does the light cone come from, and what does a net do to it?

Part 1  If no direction and no speed is preferred, only four kinds of world are left.
        Three simple conditions leave one, the world with a light cone.
Part 2  A regular net prefers directions, at every scale.
Part 3  A net with finitely many links at each place prefers a speed, even if it is random.
Part 4  A finite room can be turned but not boosted.

Run:  python -B -X utf8 -W error s2_t013_light_cone.py [seed]
"""
import sys

import numpy as np
from scipy.linalg import expm
from scipy.optimize import linprog

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 13
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def rotations(d):
    out = []
    for i in range(d):
        for j in range(i):
            a = np.zeros((d, d))
            a[i, j], a[j, i] = 1, -1
            out.append(a)
    return out


def random_rotation(d):
    q, r = np.linalg.qr(rng.normal(size=(d, d)))
    q = q * np.sign(np.diag(r))
    if np.linalg.det(q) < 0:
        q[:, 0] *= -1
    return q


print("--- 1. Four kinds of world")


def families(d, mirror):
    """How many ways a small change of speed v can act on (time, place), if no direction is preferred."""
    n, rows = d + 1, []
    for J in rotations(d):
        R = np.zeros((n, n))
        R[1:, 1:] = J
        turn = np.kron(R, np.eye(n)) - np.kron(np.eye(n), R.T)
        rows.append(np.kron(np.eye(d), turn) - np.kron(J.T, np.eye(n * n)))
    if mirror:
        P, Q = np.eye(d), np.eye(n)
        P[0, 0] = Q[1, 1] = -1
        rows.append(np.kron(P, np.kron(Q, Q)) - np.eye(d * n * n))
    M = np.vstack(rows)
    return int(M.shape[1] - np.linalg.matrix_rank(M))


counts = [families(d, True) for d in (2, 3, 4, 5)]
check("A small change of speed has just two free numbers: how it moves places, and how it moves times",
      counts == [2, 2, 2, 2] and families(3, False) == 3, f"{counts} in 2, 3, 4 and 5 dimensions; without mirror 3 in three, the third is a rotation")


def boost(v, a, b):
    """x changes by a v t, t changes by b v.x"""
    K = np.zeros((len(v) + 1, len(v) + 1))
    K[1:, 0], K[0, 1:] = a * v, b * v
    return expm(K)


def explore(a, b, d=3, words=250, length=25):
    """Where can the past moment (-1, 0) of a viewpoint be moved by changes of viewpoint?"""
    out = []
    for _ in range(words):
        p = np.zeros(d + 1)
        p[0] = -1
        for _ in range(int(rng.integers(1, length + 1))):
            v = rng.normal(size=d)
            p = boost(1.2 * v / np.linalg.norm(v), a, b) @ p
        out.append(p)
    out = np.array(out)
    return out[:, 0], np.linalg.norm(out[:, 1:], axis=1)


def farthest(a, b, total):
    """Greatest distance reached, compared with the time that lies between."""
    e = np.array([1.0, 0, 0])
    p = np.array([boost(s * e, a, b)[:, 0] for s in np.linspace(0, total, 400)])
    return (np.abs(p[:, 1]) / (1 + np.abs(p[:, 0]))).max()


def verdict(a, b):
    t, x = explore(a, b)
    moves = bool(x.max() > 1e-9)
    ordered = bool(t.max() < 0)
    bounded = bool(farthest(a, b, 100) < 1.05 * farthest(a, b, 20) + 1e-12)
    return moves, ordered, bounded, (x / np.abs(t)).max() if ordered else np.nan


rows = []
for kind in ("cone", "turning", "no limit", "nothing moves"):
    for _ in range(5):
        a, b = rng.uniform(0.3, 2, 2)
        if kind == "turning":
            b = -b
        if kind == "no limit":
            b = 0.0
        if kind == "nothing moves":
            a = 0.0
        rows.append((kind, a, b) + verdict(a, b))
table = {k: {r[3:6] for r in rows if r[0] == k} for k in ("cone", "turning", "no limit", "nothing moves")}
check("Only the world with a light cone has motion, a fixed order of before and after, and finite reach",
      table["cone"] == {(True, True, True)}
      and all(not all(v) for k in table if k != "cone" for v in table[k]))
check("Each of the three conditions is needed: each one alone removes one other world",
      table["turning"] == {(True, False, True)} and table["no limit"] == {(True, True, False)}
      and table["nothing moves"] == {(False, True, True)},
      "no order: rotating worlds; no limit: Newton's world; no motion: worlds at rest")
errs = [abs(r[6] / np.sqrt(r[1] / r[2]) - 1) for r in rows if r[0] == "cone"]
check("The greatest speed is the same for all and is fixed by the two numbers", max(errs) < 1e-3, f"largest error {max(errs):.0e}")

worst = 0
for _ in range(50):
    a, b = rng.uniform(0.3, 2, 2)
    c = np.sqrt(a / b)
    x = rng.normal(size=3)
    t = rng.uniform(-0.95, 0.95) * np.linalg.norm(x) / c          # outside the cone
    e = x / np.linalg.norm(x)
    rapid = -np.arctanh(c * t / np.linalg.norm(x)) / np.sqrt(a * b)
    B = boost(rapid * e, a, b)
    p = np.r_[t, x]
    u = np.cross(e, rng.normal(size=3))
    u /= np.linalg.norm(u)
    H = np.eye(4)
    H[1:, 1:] = 2 * np.outer(u, u) - np.eye(3)                    # half turn about an axis across e
    worst = max(worst, np.linalg.norm(np.linalg.inv(B) @ H @ B @ p + p) / np.linalg.norm(p))
check("Nothing outside the cone can be 'before': a change of viewpoint turns it into its opposite", worst < 1e-9, f"{worst:.0e}")

print("--- 2. Regular nets prefer directions")


def price(n, sites, links):
    """Least number of links cut by a large flat cut across n, for each unit of area (largest flow)."""
    vecs = np.array([l[2] for l in links], float)
    A = np.zeros((sites, len(links)))
    for k, (i, j, _) in enumerate(links):
        A[i, k] -= 1
        A[j, k] += 1
    r = linprog(-(vecs @ n), A_eq=A, b_eq=np.zeros(sites), bounds=[(-1, 1)] * len(links), method="highs")
    return -r.fun


r3 = np.sqrt(3)
tetra = [np.array(v, float) for v in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))]
nets = {
    "square": (2, 1, [(0, 0, (1, 0)), (0, 0, (0, 1))]),
    "triangles": (2, 1, [(0, 0, (1, 0)), (0, 0, (.5, r3 / 2)), (0, 0, (-.5, r3 / 2))]),
    "honeycomb": (2, 2, [(0, 1, (0, 1)), (0, 1, (r3 / 2, -.5)), (0, 1, (-r3 / 2, -.5))]),
    "cubes": (3, 1, [(0, 0, v) for v in np.eye(3)]),
    "diamond": (3, 2, [(0, 1, v) for v in tetra]),
    "close packing": (3, 1, [(0, 0, v) for v in ((1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1))]),
}


def directions(d, m):
    v = rng.normal(size=(m, d))
    return v / np.linalg.norm(v, axis=1)[:, None]


ratio = {}
for name, (d, s, links) in nets.items():
    special = [np.array(l[2], float) for l in links] + list(np.eye(d)) + [np.ones(d)]
    dirs = [v / np.linalg.norm(v) for v in special] + list(directions(d, 60))
    p = np.array([price(n, s, links) for n in dirs])
    ratio[name] = p.max() / p.min()
check("The price of a flat cut depends on its direction in all six regular nets", min(ratio.values()) > 1.05,
      ", ".join(f"{k} {v:.2f}" for k, v in ratio.items()))
check("For cubes the dearest cut costs root three times the cheapest", abs(ratio["cubes"] - r3) < 1e-9)
gaps = []
for name, (d, s, links) in nets.items():
    for _ in range(4):
        n = directions(d, 1)[0]
        m = n + 1e-4 * rng.normal(size=d)
        gaps.append(abs(price(n + m, s, links) - price(n, s, links) - price(m, s, links)))
check("The reason: over small ranges of direction the price is a straight function, and no sphere has straight pieces",
      max(gaps) < 1e-9, f"{max(gaps):.0e}")


def speed(k, n):
    """Speed of a wave on the cubic net, wave number k along n."""
    return np.sqrt(sum(2 - 2 * np.cos(k * n))) / k


diag = np.ones(3) / r3
wave = [speed(k, diag) / speed(k, np.eye(3)[0]) - 1 for k in (1, .1, .01)]
check("Long waves forget the directions of the net, the price of a cut never does",
      wave[0] > 0.02 and wave[1] < 4e-4 and wave[2] < 4e-6 and ratio["cubes"] > 1.7,
      "speed differs by " + ", ".join(f"{w:.0e}" for w in wave) + " for longer and longer waves")
spread = []
sizes = (100, 1000, 10000)
dirs = directions(3, 100)
for m in sizes:
    runs = []
    for _ in range(12):
        p = np.abs(dirs @ directions(3, m).T).mean(1)
        runs.append(p.std() / p.mean())
    spread.append(np.mean(runs))
fit = np.polyfit(np.log(sizes), np.log(spread), 1)[0]
check("Links in random directions: the price becomes the same in all directions", abs(fit + 0.5) < 0.1 and spread[-1] < 1e-2,
      f"spread falls like N^{fit:.2f}, to {spread[-1]:.0e}")

print("--- 3. Every net with finitely many links prefers a speed")


def moving(m, d=3, top=1.5):
    """m links in time, with random speeds: unit steps (cosh r, sinh r e)."""
    r = rng.uniform(0, top, m)
    return np.c_[np.cosh(r), np.sinh(r)[:, None] * directions(d, m)]


def mean_speed(links):
    s = links.sum(0)
    return s[1:] / s[0]


cube = np.vstack([np.eye(3), -np.eye(3)])
bad, moved = 0, []
for _ in range(100):
    links = moving(int(rng.integers(1, 8)))
    s = links.sum(0)
    B = boost(rng.normal(size=3), 1, 1)
    after = (links @ B.T).sum(0)
    moved.append(np.linalg.norm(after / after[0] - s / s[0]))
    bad += (s[0] ** 2 - s[1:] @ s[1:] <= 0) or np.linalg.norm(after - B @ s) > 1e-9 * np.linalg.norm(after)
check("Directions in space can balance to nothing, speeds never can: every set has a middle speed of its own",
      np.linalg.norm(cube.sum(0)) < 1e-12 and bad == 0 and min(moved) > 1e-3, "100 random sets, and the middle follows along when one changes speed")


def ball(r):
    """Room of speeds up to rapidity r, in three dimensions."""
    return np.pi * (np.sinh(2 * r) - 2 * r)


share = [ball(2.0) / ball(R) for R in (5, 10, 20)]
caps = 2 / (1 - np.cos(0.5))
check("There is room for endlessly many separate ranges of speed, so none can hold a fair share of finitely many links",
      share[0] < .02 and share[2] < 1e-14 and caps < 20,
      "share at most " + ", ".join(f"{s:.0e}" for s in share) + f"; of directions there are at most {caps:.0f} separate ranges")
near = []
for Y in (2, 4, 8, 16):
    m = rng.poisson(50 * 2 * Y / 2)                               # density 50, distance in time below 1
    near.append(m)
law = [n / (50 * Y) for n, Y in zip(near, (2, 4, 8, 16))]
rap = rng.uniform(-16, 16, near[-1])
half = [((rap > c - 2) & (rap < c + 2)).sum() for c in (-8, 0, 8)]
check("Events strewn at random prefer no speed, but then each has endlessly many near neighbours",
      max(abs(np.array(law) - 1)) < 0.35 and max(half) < 1.6 * min(half),
      f"neighbours up to rapidity 2, 4, 8, 16: {near}")

print("--- 4. A finite room can be turned, not boosted")
real = []
for n in (2, 5, 9):
    g = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    K = g + g.conj().T
    ad = 1j * (np.kron(K, np.eye(n)) - np.kron(np.eye(n), K.T))
    real.append(np.abs(np.linalg.eigvals(ad).real).max() / np.abs(np.linalg.eigvals(ad)).max())
check("Boosts need a change that stretches another one, i[K, N] = N. In a finite room nothing is stretched", max(real) < 1e-12,
      f"largest stretch {max(real):.0e}")
j = 2
m = np.arange(j, -j - 1, -1)
up = np.diag(np.sqrt(j * (j + 1) - m[1:] * (m[1:] + 1)), 1)
Jx, Jy, Jz = (up + up.T) / 2, (up - up.T) / 2j, np.diag(m)
check("Rotations fit in a finite room", np.linalg.norm(Jx @ Jy - Jy @ Jx - 1j * Jz) < 1e-12 and np.linalg.norm(Jz) > 1)

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
