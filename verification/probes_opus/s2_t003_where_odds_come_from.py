"""Sprint 2, turn 3. Where do degrees of openness that mix like odds come from?

1  Adding and linear mixing are bookkeeping: any other rule can be beaten for sure
2  Prices that may depend on the whole past always exist, in every world
3  Prices that depend on the situation alone do not: here is the real content
4  Finitely many alternatives is not finitely many questions
5  A lighter principle than E: the least that can be ruled out is one pure state
6  Wholes and parts: Gemini's counterexample and the repaired order
7  First look at the weaker form of D

    python -B -X utf8 -W error s2_t003_where_odds_come_from.py
"""
import itertools
import os
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.spatial import ConvexHull

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 1
RNG = np.random.default_rng(SEED)
PASS = []


def check(name, ok, note=""):
    PASS.append(bool(ok))
    print(("  ok   " if ok else "  FAIL ") + name + (f"   [{note}]" if note else ""))


# ================================================================ 1
print("1. Adding and mixing")


def sure_gain(bets):
    """bets[i, w] = gain of one unit of bet i in outcome w; stakes may be negative.
    Largest gain that is certain, with all stakes between -1 and 1."""
    n, m = bets.shape
    a = np.hstack([-bets.T, np.ones((m, 1))])
    res = linprog(np.r_[np.zeros(n), -1], A_ub=a, b_ub=np.zeros(m), bounds=[(-1, 1)] * n + [(None, None)])
    return -res.fun


def one_question(prices):
    k = len(prices)
    return np.eye(k) - np.array(prices)[:, None]


good, bad = [], []
for _ in range(60):
    p = RNG.dirichlet(np.ones(4))
    good.append(sure_gain(one_question(p)))
    q = p * RNG.choice([.8, 1.2])
    bad.append(sure_gain(one_question(q)))
check("one question: prices that add up to 1 cannot be beaten for sure, all others can",
      max(good) < 1e-9 and min(bad) > 1e-3)


def coin_then_state(lam, a, b, m):
    """Outcomes (heads, yes), (heads, no), (tails, yes), (tails, no)."""
    heads, yes = np.array([1, 1, 0, 0.]), np.array([1, 0, 1, 0.])
    return np.array([heads - lam, heads * (yes - a), (1 - heads) * (yes - b), yes - m])


rules = {
    "linear": lambda l, a, b: l * a + (1 - l) * b,
    "possibility (max-min)": lambda l, a, b: max(min(l / max(l, 1 - l), a), min((1 - l) / max(l, 1 - l), b)),
    "geometric": lambda l, a, b: a ** l * b ** (1 - l),
    "quadratic": lambda l, a, b: np.sqrt(l * a * a + (1 - l) * b * b),
}
out = {k: [] for k in rules}
for _ in range(60):
    l, a, b = RNG.uniform(.1, .9, size=3)
    if abs(a - b) < .15:
        b = a + .2 if a < .5 else a - .2
    for k, f in rules.items():
        out[k].append(sure_gain(coin_then_state(l, a, b, f(l, a, b))))
print("       smallest and largest sure gain:", {k: (round(min(v), 4), round(max(v), 4)) for k, v in out.items()})
check("a coin thrown and forgotten: only linear mixing cannot be beaten for sure",
      max(out["linear"]) < 1e-9 and all(min(v) > 1e-7 for k, v in out.items() if k != "linear"))

# ================================================================ 2
print("2. Prices that may use the whole past")
N = 1500
KERNELS = [(.05, 1), (.2, 1), (.05, -1)]


def methods(p, ps, ys):
    """Total stake of a set of betting methods, continuous in the posted price p."""
    s = 0.0
    if len(ps):
        d = ys - ps
        for w, sign in KERNELS:                       # 'near this price it came out higher'
            s += sign * np.mean(np.exp(-((ps - p) / w) ** 2) * d)
        s += .5 * (ys[-1] - .5)                       # 'the last answer comes back'
        s += ys[-20:].mean() - p                      # 'recent share against the price'
    return s


def unbeaten_price(ps, ys):
    lo, hi = 0., 1.
    if methods(0., ps, ys) <= 0:
        return 0.
    if methods(1., ps, ys) >= 0:
        return 1.
    for _ in range(50):
        mid = (lo + hi) / 2
        if methods(mid, ps, ys) > 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def play(world, price):
    ps, ys, gain, top = np.zeros(N), np.zeros(N), 0., 0.
    for n in range(N):
        p = price(ps[:n], ys[:n])
        s = methods(p, ps[:n], ys[:n])
        y = world(n, p, s)
        gain += s * (y - p)
        top = max(top, gain)
        ps[n], ys[n] = p, y
    return top, ps, ys


block = lambda n: int(np.log2(n + 1)) % 2
noise = RNG.random(N)
worlds = {
    "blocks of growing length": lambda n, p, s: block(n),
    "an opponent who sees the price": lambda n, p, s: 1 if s > 0 else 0,
    "shares that swing": lambda n, p, s: int(noise[n] < (1 / 3 if block(n) else 2 / 3)),
    "a fair coin": lambda n, p, s: int(noise[n] < .5),
}
tops = {k: play(w, unbeaten_price)[0] for k, w in worlds.items()}
fixed = {k: play(w, lambda ps, ys: .5)[0] for k, w in worlds.items()}
print("       largest gain:", {k: float(f"{v:.1e}") for k, v in tops.items()})
print("       same methods against the fixed price 1/2:", {k: round(float(v), 1) for k, v in fixed.items()})
check("in every world, even against an opponent, there are prices the methods never gain from",
      max(tops.values()) < 1e-9)
check("control: the same methods do gain against a fixed price",
      min(v for k, v in fixed.items() if k != "a fair coin") > 20)

# ================================================================ 3
print("3. Prices that depend on the situation alone")
T = 2 ** 16
EPS = np.array([.02, .05, .1, .2])


def richest(y, p):
    """Largest log-capital reached by eight simple methods with equal starting capital."""
    logs = []
    for e in EPS:
        for sign in (1, -1):
            gain = np.where(y == 1, (1 - p), -p)
            logs.append(np.cumsum(np.log1p(sign * e * gain / max(p, 1 - p))))
    logs = np.array(logs)
    return np.logaddexp.reduce(logs, axis=0).max() - np.log(len(logs))


idx = np.log2(np.arange(1, T + 1)).astype(int) % 2
u = RNG.random(T)
runs = {
    "share 0.4": (u < .4).astype(int),
    "shares that swing": (u < np.where(idx == 1, 1 / 3, 2 / 3)).astype(int),
    "blocks of growing length": idx,
}
grid = np.round(np.arange(.05, .96, .05), 2)
table = {k: np.array([richest(y, p) for p in grid]) for k, y in runs.items()}
for k, v in table.items():
    print(f"       {k:26s} smallest log-capital {v.min():8.1f} at price {grid[v.argmin()]}")
fair = table["share 0.4"]
check("a world with a steady share has exactly one price nobody gets rich at",
      fair.min() < 7 and grid[fair.argmin()] == .4 and np.sort(fair)[1] > 50)
check("in a world whose shares swing for ever, every fixed price is beaten",
      table["shares that swing"].min() > 50 and table["blocks of growing length"].min() > 50)
half = {k: np.array([richest(y[:T // 16], p) for p in grid]).min() for k, y in runs.items() if k != "share 0.4"}
check("   and the longer it goes on, the more", all(table[k].min() > 4 * half[k] for k in half),
      ", ".join(f"{half[k]:.0f} -> {table[k].min():.0f}" for k in half))
share = np.cumsum(runs["shares that swing"]) / np.arange(1, T + 1)
ends = [share[2 ** k - 2] for k in range(8, 17)]
check("   its share does not settle down", min(ends) < .46 and max(ends) > .54 and abs(ends[-1] - ends[-2]) > .08)
windows = runs["shares that swing"][2 ** 14:2 ** 15 - 1]
check("   although every stretch inside a block looks perfectly steady", richest(windows, 2 / 3) < 7)


def tries_needed(p, d, log_gain=7):
    q = p + d
    kl = p * np.log(p / q) + (1 - p) * np.log((1 - p) / (1 - q))
    return log_gain / kl


t = [tries_needed(.4, d) for d in (1e-2, 1e-3, 1e-4)]
check("two prices that differ by d need about 1/d^2 tries: no finite viewpoint sees arbitrarily small differences",
      np.allclose([t[1] / t[0], t[2] / t[1]], 100, rtol=.05), ", ".join(f"{x:.1e}" for x in t))

# ================================================================ 4
print("4. Two kinds of finite")
ok = True
for d in (2, 3, 7, 20, 60):
    v = RNG.normal(size=(80, d))
    v /= np.linalg.norm(v, axis=1)[:, None]
    # A question between 0 and 1 on the ball that is surely yes on u is (1 + u.x)/2, or closer to 1.
    f = (1 + v @ v.T) / 2
    gap = ((v[:, None] + v[None]) ** 2).sum(-1) / 4
    ok &= np.allclose(f, gap, atol=1e-12)          # so it is surely no on x only if |u + x| = 0
    ok &= np.linalg.matrix_rank(v) == d                                   # d questions are independent
check("balls of any dimension: never more than two clear alternatives, but as many questions as dimensions", ok)

# ================================================================ 5
print("5. The least that can be ruled out is one pure state (U)")
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "s2_t001_two_principles_for_quantum_theory.py"), encoding="utf-8") as handle:
    src = handle.read()
old = {"__name__": "functions"}              # only the functions of turn 1, not its checks
keep = [src[:src.index("# ================================================================ 1")],
        src[src.index("def polygon("):src.index("got = {n:")],
        src[src.index("def roots("):src.index("def orbit_alike(")],
        src[src.index("types = ["):src.index("number = {")]]
exec("\n".join(keep), old)
roots, weights, orbit, types = old["roots"], old["weights"], old["orbit"], old["types"]


def facets_and_opposites(pts, w, r):
    """Kinds of facets, and the number of corners opposite to each."""
    out = []
    for j, b in enumerate(w):
        v = pts @ b
        top = pts[v > v.max() - 1e-7]
        if np.linalg.matrix_rank(top - top[0], tol=1e-7) == r - 1:
            out.append((j, len(top), int((v < v.min() + 1e-7).sum())))
    return out


ok, seen = True, []
for kind, r in [("A", 3), ("B", 3), ("C", 3), ("D", 4), ("B", 4)]:
    s = roots(kind, r)
    w = weights(s)
    basis = np.linalg.svd(np.array(s))[2][:r]
    for sub in [(0,), (r - 1,), (0, 1), (1,)]:
        pts = orbit(s, [sum(w[i] * (1 + .3 * i) for i in sub)])
        hull = ConvexHull(pts @ basis.T)
        eq = np.unique(np.round(hull.equations, 5) + 0., axis=0)
        kinds = facets_and_opposites(pts, w, r)
        total = sum(len(orbit(s, [w[j]])) for j, _, _ in kinds)
        ok &= len(eq) == total
        seen.append(len(eq))
check("facets found through the diagram agree with a direct computation of the hull", ok, f"{seen}")
survive, tested = [], 0
for kind, r in types:
    s = roots(kind, r)
    w = weights(s)
    subsets = [c for k in range(1, r + 1) for c in itertools.combinations(range(r), k)]
    for sub in subsets if kind != "E" else [c for c in subsets if len(c) == 1]:
        pts = orbit(s, [sum(RNG.uniform(.5, 2) * w[i] for i in sub)])
        if pts is None:
            continue
        tested += 1
        if all(n == 1 for _, _, n in facets_and_opposites(pts, w, r)):
            survive.append((kind + str(r), sub))
want = {("A1", (0,))} | {("A" + str(r), (i,)) for r in range(2, 6) for i in (0, r - 1)}
check("U leaves the same bodies as E: n-level complex quantum theory only", set(survive) == want,
      f"{tested} tested, {len(survive)} left")


def u_holds(points):
    pts = np.asarray(points, float)
    if pts.shape[1] == 1:
        return True
    for e in np.unique(np.round(ConvexHull(pts).equations, 7), axis=0):
        v = pts @ e[:-1]
        if (v < v.min() + 1e-7).sum() != 1:
            return False
    return True


poly = {n: u_holds(old["polygon"](n)) for n in range(3, 10)}
tetra = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], float)
octa = np.vstack([np.eye(3), -np.eye(3)])
check("U: classical worlds and odd polygons pass, square, toy bit and cube fail",
      poly == {n: n % 2 == 1 for n in poly} and u_holds(tetra) and not u_holds(octa)
      and not u_holds(list(itertools.product([1, -1], repeat=3))))

# ================================================================ 6
print("6. Wholes and parts")
X = np.array([[0, 1], [1, 0]], complex)
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1, -1]).astype(complex)
PAULI = [X, Y, Z]


def commutant(ms):
    d = ms[0].shape[0]
    m = np.concatenate([np.kron(a, np.eye(d)) - np.kron(np.eye(d), a.T) for a in ms])
    s = np.linalg.svd(m, compute_uv=False)
    return int((s < 1e-9).sum()) + max(0, d * d - len(s))


def with_absence(a):
    out = np.zeros((3, 3), complex)
    out[:2, :2] = a
    return np.kron(out, np.eye(2))


As = [with_absence(a) for a in PAULI]
Bs = [np.kron(np.eye(3), a) for a in PAULI]
proj = (np.eye(6) + As[2]) / 2
ev = np.linalg.eigvalsh(proj)
drive = max(np.abs(As[i] @ As[j] - As[j] @ As[i] - 2j * sum(np.linalg.det(np.eye(3)[[i, j, k]]) * As[k]
            for k in range(3))).max() for i in range(3) for j in range(3))
check("Gemini's whole of dimension 6 is a real gap in my old text: it passes conditions 1 and 2",
      drive < 1e-12 and max(np.abs(a @ b - b @ a).max() for a in As for b in Bs) < 1e-12
      and np.isclose(ev.min(), 0) and np.isclose(ev.max(), 1) and np.isclose(ev, .5).sum() == 2)
check("   condition 3 excludes it: the question 'is A there at all' is independent of A and B",
      commutant(As + Bs) == 2)
dims = {}
for name, blocks in {"A x B": [(2, 2)], "A only": [(2, 1)], "B only": [(1, 2)], "neither": [(1, 1)]}.items():
    a, b = blocks[0]
    A1 = [np.kron(m if a == 2 else np.zeros((1, 1)), np.eye(b)) for m in PAULI]
    B1 = [np.kron(np.eye(a), m if b == 2 else np.zeros((1, 1))) for m in PAULI]
    clear = all(np.isclose(np.linalg.eigvalsh((np.eye(a * b) + M) / 2).max(), 1) for M in (A1[2], B1[2]))
    dims[name] = (commutant(A1 + B1), clear)
check("   the four wholes left by condition 3: condition 2 keeps A x B and removes the others",
      dims == {"A x B": (1, True), "A only": (1, False), "B only": (1, False), "neither": (1, False)})

# ================================================================ 7
print("7. The weaker form of D: every change can be seen by some question")
L = [np.array(m, float) for m in (
    [[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]],
    [[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]],
    [[0, 0, 0, -1], [0, 0, -1, 0], [0, 1, 0, 0], [1, 0, 0, 0]])]
R = [np.array(m, float) for m in (
    [[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]],
    [[0, 0, -1, 0], [0, 0, 0, -1], [1, 0, 0, 0], [0, 1, 0, 0]],
    [[0, 0, 0, -1], [0, 0, 1, 0], [0, -1, 0, 0], [1, 0, 0, 0]])]
commute = max(np.abs(a @ b - b @ a).max() for a in L for b in R)
quat = max(np.abs(a @ a + np.eye(4)).max() for a in L + R)
kap = [a @ R[0] for a in L]                       # generator a -> question a.R1, symmetric and traceless
sym = max(np.abs(k - k.T).max() + abs(np.trace(k)) for k in kap)
nat = 0
for i, j in itertools.product(range(3), repeat=2):
    br = L[i] @ L[j] - L[j] @ L[i]
    c = np.array([-np.trace(br @ a) / 4 for a in L])
    nat = max(nat, np.abs(L[i] @ kap[j] - kap[j] @ L[i] - sum(x * k for x, k in zip(c, kap))).max())
psi = RNG.normal(size=4)
psi /= np.linalg.norm(psi)
reach = np.linalg.matrix_rank(np.array([a @ psi for a in L]))
check("real quantum theory with four levels and only the left turns of S^3 as changes: each change has its question",
      commute < 1e-12 and quat < 1e-12 and sym < 1e-12 and nat < 1e-12
      and np.linalg.matrix_rank(np.array([k.ravel() for k in kap])) == 3)
check("   and every pure state can be reached from every other, little by little", reach == 3)
q = np.linalg.qr(np.column_stack([psi, RNG.normal(size=4)]))[0]
u1, u2 = q[:, 0], q[:, 1]
pair = np.linalg.matrix_rank(np.array([np.r_[a @ u1, a @ u2] for a in L]))
free = 8 - np.linalg.matrix_rank(np.array([np.r_[u1, 0 * u1], np.r_[0 * u2, u2], np.r_[u2, u1]]))
both = np.linalg.matrix_rank(np.array([np.r_[a @ u1, a @ u2] for a in L + R]))
check("   but not every clear pair from every other", (pair, both, free) == (3, 5, 5), f"{pair} of {free} directions")

print(f"{sum(PASS)}/{len(PASS)} checks passed")
sys.exit(0 if all(PASS) else 1)
