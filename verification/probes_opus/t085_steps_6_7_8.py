"""Turn 85 (Opus). Steps 6, 7 and 8 line by line. Each part tests a line of the proof.

1. Whatever can be told apart from nothing weighs something. The total curvature through a front is never negative.
2. Weight moves with its piece: the kept total of a free piece is weight x (1, velocity).
3. Light bends around everything that weighs. So everything collides gently with light.
4. Triangles: one and the same linear rule for everything.
5. Light fixes the rule: what weighs is energy and momentum.
6. E^2 = m^2 + p^2 for all. The vacuum gives no work.
7. The factor 2 pi.
8. From flat sides to single points.
9. From light directions to Einstein's equation.
   Which line uses which premise.

Run: python -B -X utf8 -W error verification/probes_opus/t085_steps_6_7_8.py
"""
import itertools
import math

import numpy as np
import sympy as sp

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(85)
FLAT4 = np.diag([-1.0, 1, 1, 1])


def direction(space=3):
    e = rng.normal(size=space)
    return e / np.linalg.norm(e)


# ---------------------------------------------------------------- 1
print("1. Everything weighs")


def log_of(r):
    w, v = np.linalg.eigh(r)
    return (v * np.log(w)) @ v.conj().T


def pure(*dims):
    a = rng.normal(size=dims) + 1j * rng.normal(size=dims)
    return a / np.linalg.norm(a)


def side(psi, keep):
    """Reduced state of the listed factors."""
    rest = [i for i in range(psi.ndim) if i not in keep]
    m = psi.transpose(list(keep) + rest).reshape(math.prod(psi.shape[i] for i in keep), -1)
    return m @ m.conj().T


apart = lambda r, s: float(np.trace(r @ (log_of(r) - log_of(s))).real)
both, larger = [], []
for _ in range(40):
    vacuum, psi = pure(4, 4), pure(4, 4)
    generator = [-log_of(side(vacuum, [i])) for i in (0, 1)]
    two_sided = sum(sign * np.trace((side(psi, [i]) - side(vacuum, [i])) @ generator[i]).real for i, sign in ((1, 1), (0, -1)))
    both.append(abs(two_sided - (apart(side(psi, [1]), side(vacuum, [1])) - apart(side(psi, [0]), side(vacuum, [0])))))
    vacuum, psi = pure(3, 2, 3, 18), pure(3, 2, 3, 18)                         # mixed states; the middle factor changes sides when the cut moves
    gain = lambda keep: apart(side(psi, keep), side(vacuum, keep))
    larger.append(gain([1, 2]) - gain([2]) + gain([0, 1]) - gain([0]))
check("for a pure state the two-sided generator is 'how well can the right side tell it from the vacuum' minus the same for the left side", max(both) < 1e-9)
check("so it only falls when the cut moves to the right: the total curvature through a front is never negative", min(larger) > 0, f"smallest fall {min(larger):.2f} in 40 pairs of states")
click = lambda p, q: p * math.log(p / q) + (1 - p) * math.log((1 - p) / (1 - q))
vacuum = pure(4, 4)
right_only = np.linalg.qr(rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4)))[0]
moved = vacuum @ right_only.T
values, modes = np.linalg.eigh(side(moved, [1]) - side(vacuum, [1]))
detector = modes[:, values > 0]                                                # clicks more often for the piece than for the vacuum
prob = lambda psi: float(np.trace(detector.conj().T @ side(psi, [1]) @ detector).real)
told = apart(side(moved, [1]), side(vacuum, [1]))
check("a piece that sits on the right and makes any detector there click differently has a positive value, and one on the left a negative value", told >= click(prob(moved), prob(vacuum)) > 0.01 and np.max(np.abs(side(moved, [0]) - side(vacuum, [0]))) < 1e-12)

# ---------------------------------------------------------------- 2
print("\n2. Weight moves with its piece")
X = sp.symbols("t x y z", real=True)
FLAT = sp.diag(-1, 1, 1, 1)


def bent(h):
    """The part of Einstein's combination that is linear in the ripple h, lower indices."""
    trace = sum(FLAT[a, a] * h[a, a] for a in range(4))
    box = lambda f: sum(FLAT[a, a] * sp.diff(f, X[a], 2) for a in range(4))
    div = [sum(FLAT[a, a] * sp.diff(h[a, b], X[a]) for a in range(4)) for b in range(4)]
    ricci = sp.Matrix(4, 4, lambda a, b: (sp.diff(div[b], X[a]) + sp.diff(div[a], X[b]) - box(h[a, b]) - sp.diff(trace, X[a], X[b])) / 2)
    scalar = sum(FLAT[a, a] * ricci[a, a] for a in range(4))
    return (ricci - FLAT * scalar / 2).applyfunc(sp.expand)


entries = {}
for a, b in itertools.combinations_with_replacement(range(4), 2):
    entries[a, b] = sum(int(rng.integers(1, 4)) * math.prod(X[int(i)] for i in rng.integers(0, 4, size=n)) for n in (2, 3, 4) for _ in range(3))
einstein = bent(sp.Matrix(4, 4, lambda a, b: entries[min(a, b), max(a, b)]))
flow = [sp.expand(sum(FLAT[a, a] * sp.diff(einstein[a, b], X[a]) for a in range(4))) for b in range(4)]
check("its linear part is symmetric and kept for every ripple of space, however large, and without any equation for it", einstein == einstein.T and all(f == 0 for f in flow) and any(e != 0 for e in einstein))


def through_front(sign, lump, velocity, t0, b, width=0.3):
    """Distance x curvature, summed over the front through the cut (t0, b), to the right (sign +1) or to the left (-1). A lump of weight moves with `velocity`;
    `lump` = its density, flow and pressure."""
    lam = np.linspace(-60, 60, 120001)                                         # the front runs along (1, sign)
    t, x = t0 + lam, b + sign * lam
    shape = np.exp(-((x - velocity * t) ** 2) / (2 * width**2)) / math.sqrt(2 * math.pi) / width
    density, flow_, pressure = lump
    return float(np.sum(sign * lam * shape * (density - 2 * sign * flow_ + pressure)) * (lam[1] - lam[0]))


worst, wrong = 0.0, []
for _ in range(20):
    w, v, t0, b = rng.uniform(0.5, 2), rng.uniform(-0.8, 0.8), *rng.uniform(-4, 4, size=2)
    right = lambda lump: (through_front(1, lump, v, t0, b), through_front(-1, lump, v, t0, b))
    first, second = right((w, w * v, w * v * v))
    worst = max(worst, abs(first - second), abs(first - w * (v * t0 - b)))
    first, second = right((w, 0.8 * w * v, w * v * v))
    wrong.append(abs(first - second) / abs(v * (abs(b) + abs(t0))))
check("both fronts through a cut give the same value only if the flow is weight x velocity. The value is then weight x distance to the path", worst < 1e-6 and np.median(wrong) > 0.05, f"error {worst:.0e}")
slopes_ok = []
for _ in range(20):
    c, v = rng.uniform(0.1, 3), rng.uniform(-1, 1)
    value = lambda t0, b: c * (v * t0 - b)                                     # linear in the place of the cut, positive exactly when the piece is on the right
    along_k, along_l = -(value(1, 1) - value(0, 0)), value(1, -1) - value(0, 0)
    slopes_ok.append(abs((along_k + along_l) / 2 - c) + abs((along_l - along_k) / 2 - c * v) + (min(along_k, along_l) < 0))
check("the sign alone is enough: linear in the cut and zero on the path gives total = weight x (1, velocity), and both slopes are never negative", max(slopes_ok) < 1e-12)

# ---------------------------------------------------------------- 3
print("\n3. Light bends around everything")
places, weights = rng.normal(size=(6, 2)), rng.uniform(0.1, 1, size=6)         # weight spread over the plane across the beam
angle = np.linspace(0, 2 * math.pi, 2001)[:-1]


def bending(at):
    away = at[:, None, :] - places[None]
    return -np.sum(weights[None, :, None] * away / np.sum(away**2, axis=2)[..., None], axis=1) / (2 * math.pi)


inward = []
for radius in (5.0, 20.0, 80.0):
    ring = radius * np.stack([np.cos(angle), np.sin(angle)], axis=1)
    inward.append(-np.mean(np.sum(bending(ring) * ring, axis=1)) * 2 * math.pi / np.sum(weights))
spread = np.linalg.svd(bending(20.0 * np.stack([np.cos(angle), np.sin(angle)], axis=1)), compute_uv=False)
check("focusing fixes the bending on a wide ring: on average inward, by the total curvature. Light on different sides is bent to every side", max(abs(i - 1) for i in inward) < 1e-9 and spread[1] > 0.5 * spread[0])


def light_law(q):
    """An odd energy law for light that still has speed one in every direction: shifted in momentum and energy."""
    return np.linalg.norm(q - np.array([0.4, -0.2, 0.3])) + 0.7


def slope(f, p, h=1e-5):
    return np.array([(f(p + h * e) - f(p - h * e)) / (2 * h) for e in np.eye(len(p))])


ranks = []
for _ in range(20):
    q, v = rng.normal(size=3), direction() * rng.uniform(0, 0.95)
    n = slope(light_law, q)
    kicks = np.linalg.svd((n - v)[None])[2][1:]                                # gentle kicks that keep the energy
    turned = np.array([(slope(light_law, q + 1e-3 * k) - slope(light_law, q - 1e-3 * k)) / 2e-3 for k in kicks])
    ranks.append(np.linalg.svd(turned, compute_uv=False)[1] * np.linalg.norm(q - np.array([0.4, -0.2, 0.3])))
check("bending to every side needs a kick in every direction that keeps the energy, whatever the energy law of light", min(ranks) > 1e-3)

# ---------------------------------------------------------------- 4
print("\n4. Triangles")


def freedom(points):
    """In how many ways can the sides of a triangle be stretched, each by its own factor, so that it still closes?"""
    x, y, z = points
    size = np.linalg.svd(np.array([x - y, y - z, z - x]).T, compute_uv=False)
    return 3 - int(np.sum(size > 1e-9 * size[0]))


general = {freedom(rng.normal(size=(3, d))) for d in (2, 3, 4) for _ in range(20)}
line = {freedom(np.outer(rng.normal(size=3), direction()) + direction()) for _ in range(20)}
check("a triangle with stretched sides closes only if all three factors agree. Three velocities on one line do not suffice", general == {1} and line == {2})


def laws(space):
    """Strange energy laws of three kinds, the first one 'light': speed one in every direction. Returned as velocities."""
    tilt = rng.normal(size=space) * 0.1
    return [
        lambda p: p / np.linalg.norm(p),
        lambda p: 0.7 * p / math.sqrt(1 + 0.7 * p @ p) + tilt,
        lambda p: 0.2 * p * (1 + p @ p) / (1 + 0.4 * (p @ p) ** 1.5),
    ]


def kept_rules(space, pairs, samples=500):
    """How many rules 'number of (kind, momentum)' are kept in all gentle collisions? Trial functions: energy and all powers of momentum up to three.
    Third answer: how badly the total energy, with one common factor, is kept."""
    kinds = laws(space)
    powers = [t for t in itertools.product(range(4), repeat=space) if 1 <= sum(t) <= 3]
    width = 1 + len(powers)

    def slopes(kind, p):
        out = [kinds[kind](p)]
        for t in powers:
            out.append(np.array([t[i] * p[i] ** max(t[i] - 1, 0) * math.prod(p[j] ** t[j] for j in range(space) if j != i) for i in range(space)]))
        return np.array(out)

    rows = []
    for _ in range(samples):
        a, b = pairs[rng.integers(len(pairs))]
        p, q = rng.uniform(-1.5, 1.5, size=(2, space))
        for kick in np.linalg.svd((kinds[a](p) - kinds[b](q))[None])[2][1:]:
            row = np.zeros((3, width))
            row[a] += slopes(a, p) @ kick
            row[b] -= slopes(b, q) @ kick
            rows.append(row.reshape(-1))
    if not rows:
        return 3 * width, 3 * width, 0.0
    size = np.linalg.svd(np.array(rows), compute_uv=False)
    energy = np.tile(np.eye(width)[0], 3)
    return 3 * width - int(np.sum(size > 1e-9 * size[0])), 3 * width, float(np.max(np.abs(np.array(rows) @ energy)))


with_light = [(0, 0), (0, 1), (0, 2)]
search = {d: kept_rules(d, with_light) for d in (2, 3)}
kept = {d: search[d][0] for d in search}
check("a direct search finds the same: gentle collisions with light keep only energy and momentum, with one common factor for all kinds", kept == {2: 3, 3: 4} and max(search[d][2] for d in search) < 1e-12, f"{kept[2]} rules in two dimensions, {kept[3]} in three. A constant per kind comes on top")
split, one = kept_rules(2, [(0, 0), (1, 1), (2, 2)])[0], kept_rules(1, with_light)
check("kinds that never meet, or a single space dimension, allow more", split == 9 and one[0] == one[1], f"{split} rules, and in one dimension every rule")

# ---------------------------------------------------------------- 5
print("\n5. Light fixes the rule")


def rules_for_light(rays):
    """Linear rules L (4 x 4) such that every light ray in the list is an eigenvector of the transposed rule."""
    rows = []
    for n in rays:
        ray = np.concatenate([[1.0], n])
        cross = np.linalg.svd(ray[None])[2][1:]                                # what is square to the ray
        rows += [np.outer(c, ray).reshape(-1) for c in cross]
    size = np.linalg.svd(np.array(rows), compute_uv=False)
    return 16 - int(np.sum(size > 1e-9 * size[0]))


few = rules_for_light([direction() for _ in range(4)])
check("if every light ray is an eigenvector, the rule is one common factor. Four rays do not suffice, five do", few == 4 and rules_for_light([direction() for _ in range(5)]) == 1)
kappa = 2.3
derived = []
for _ in range(10):
    q, dq = rng.normal(size=3), rng.normal(size=3)
    offset = np.array([-0.7, 0.4, -0.2, 0.3])                                  # charge of light under the odd law above
    total = lambda q: kappa * (np.concatenate([[light_law(q)], q]) - np.array([0.7, 0.4, -0.2, 0.3]))
    n = slope(light_law, q)
    derived.append(max(np.max(np.abs(total(q)[1:] - total(q)[0] * n)), abs(total(q) @ FLAT4 @ total(q))))
check("the odd law for light obeys it too: total = factor x (energy, momentum) + a constant, and it is lightlike", max(derived) < 1e-8)

# ---------------------------------------------------------------- 6
print("\n6. One energy law, and no work from the vacuum")


def follow(total, start, end, energy, steps=400):
    """Integrate velocity = flow / weight from one momentum to another."""
    dp = (end - start) / steps
    rate = lambda e, p: (lambda th: th[1:] @ dp / th[0])(total(e, p))
    for i in range(steps):
        p = start + i * dp
        a = rate(energy, p)
        b = rate(energy + a / 2, p + dp / 2)
        c = rate(energy + b / 2, p + dp / 2)
        d = rate(energy + c, p + dp)
        energy += (a + 2 * b + 2 * c + d) / 6
    return energy


gap = []
for _ in range(10):
    s, start, end, e0 = 0.3 * rng.normal(size=4), rng.normal(size=3), rng.normal(size=3), 6.0
    law = lambda e, p: kappa * np.concatenate([[e], p]) + s
    mass2 = lambda e, p: (e + s[0] / kappa) ** 2 - np.sum((p + s[1:] / kappa) ** 2)
    gap.append(abs(mass2(follow(law, start, end, e0), end) - mass2(e0, start)))
check("flow = weight x velocity then forces (E + a)^2 - (p + b)^2 = m^2, where a and b belong to the charge", max(gap) < 1e-8)


def imbalance(top):
    """Light bends around matter with its own top speed. Momentum and energy are kept exactly. How much does the total weight change, per unit of kick?
    Such matter weighs energy / top and has the flow top x momentum, light weighs its energy."""
    p, q = np.array([0.4, -0.3, 0.9]), np.array([1.2, 0.0, 1.6])
    energy = lambda p: math.sqrt(top**2 * p @ p + 1)
    weight = lambda p, q: np.concatenate([[energy(p) / top + np.linalg.norm(q)], top * p + q])
    sideways = 1e-3 * np.array([0.0, 1.0, 0.0])
    excess = lambda s: energy(p + sideways + s * q) + np.linalg.norm(q - sideways - s * q) - energy(p) - np.linalg.norm(q)
    low, high = -0.1, 0.1                                                      # the part of the kick along the ray follows from the energy
    for _ in range(80):
        middle = (low + high) / 2
        low, high = (middle, high) if excess(middle) * excess(0.1) < 0 else (low, middle)
    kick = sideways + low * q
    change = weight(p + kick, q - kick) - weight(p, q)
    alone = top * p - energy(p) / top * slope(energy, p)                       # by itself such matter is fine: its flow is weight x velocity
    return abs(change[0]) / np.linalg.norm(kick), abs(excess(low)) + (np.max(np.abs(alone)) > 1e-9)


off = {top: imbalance(top) for top in (1.0, 0.99, 0.8)}
check("slower matter would be fine by itself. But when light bends around it, the total weight would change, and that cannot be", max(o[1] for o in off.values()) < 1e-13 and off[1.0][0] < 1e-11 and off[0.8][0] > 0.02 > off[0.99][0] > 1e-4, f"change per kick: {off[0.8][0]:.3f} for top speed 0.8, {off[0.99][0]:.4f} for 0.99, {off[1.0][0]:.0e} for 1")
momenta = rng.normal(size=(2000, 3)) * 10 ** rng.uniform(-3, 3, size=(2000, 1))
work = lambda square, factor=1.0: np.array([factor * (math.sqrt(q @ q + square) - q @ direction()) for q in momenta if q @ q + square > 0])
fast = [np.linalg.norm(q) / math.sqrt(q @ q - 1e-4) for q in momenta if q @ q > 2e-4]
check("energy minus momentum along a light ray is never negative. A negative m^2 would be faster than light, a negative factor a negative weight", np.min(work(1.0)) > 0 and np.min(work(0.0)) >= 0 and min(fast) > 1 and np.max(work(1.0, -1.0)) < 0)

# ---------------------------------------------------------------- 7
print("\n7. The factor 2 pi")


def vacuum_correlation(turn, a=1.0, b=2.0, mass=0.7):
    """Correlation of a free field between a point at distance a and one at distance b, moved by a boost with a complex parameter."""
    s = np.sqrt(a * a + b * b - 2 * a * b * np.cosh(turn) + 0j)
    k = np.linspace(0, 12, 24001)
    f = np.exp(-mass * s * np.cosh(k))
    return np.sum((f[1:] + f[:-1]) / 2) * (k[1] - k[0]) / (2 * math.pi)


def thermal(period):
    """How well moving one point by i x period swaps the order, as it must for the generator of the vacuum. Tested at real boost 0.4."""
    first = vacuum_correlation(0.4 + 1j * (period - 0.9))
    second = vacuum_correlation(-0.4 + 1j * 0.9)
    return abs(first - second) / abs(second)


check("a free field confirms the theorem: the vacuum is thermal for boosts with period 2 pi and no other", thermal(2 * math.pi) < 1e-9 and min(thermal(2 * math.pi * f) for f in (0.9, 1.05, 1.1)) > 1e-2, f"off by {thermal(2 * math.pi * 1.1):.2f} for a period 10% longer")

# ---------------------------------------------------------------- 8
print("\n8. From flat sides to single points")
found = []
for kind in ("space", "time", "light"):
    for _ in range(30):
        wave = np.concatenate([[{"space": 0.3, "time": 1.7, "light": 1.0}[kind]], direction()])
        ray = np.concatenate([[1.0], direction()])
        other = wave - (wave @ FLAT4 @ wave) / (2 * wave @ FLAT4 @ ray) * ray
        found.append(abs(other @ FLAT4 @ other) + np.linalg.matrix_rank(np.array([ray, other, wave]), tol=1e-9) - 2)
check("for every wave and every light ray there is a flat cut that sees this wave along this ray. So the flat cuts fix the curvature along every ray at every point", max(np.abs(found)) < 1e-9)
f = sp.Function("f")(*X)
improved = [[sp.diff(f, X[a], X[b]) - FLAT[a, b] * sum(FLAT[c, c] * sp.diff(f, X[c], 2) for c in range(4)) for b in range(4)] for a in range(4)]
along = sum(improved[a][b] for a in (0, 1) for b in (0, 1))
check("totals alone would not do: two densities can be kept, have the same totals and still differ along a ray", all(sp.simplify(sum(FLAT[a, a] * sp.diff(improved[a][b], X[a]) for a in range(4))) == 0 for b in range(4)) and sp.simplify(along) != 0)

# ---------------------------------------------------------------- 9
print("\n9. Einstein's equation")
pairs4 = list(itertools.combinations_with_replacement(range(4), 2))
rays = [np.concatenate([[1.0], direction()]) for _ in range(30)]
rows = np.array([[k[a] * k[b] * (1 if a == b else 2) for a, b in pairs4] for k in rays])
metric = np.array([FLAT4[a, b] for a, b in pairs4])
rest = [sp.simplify(sum(FLAT[a, a] * sp.diff(f * FLAT[a, b], X[a]) for a in range(4))) for b in range(4)]
check("light rays leave open only a multiple of the metric. Since both sides are kept, it is a constant: dark energy", np.linalg.matrix_rank(rows) == 9 and np.max(np.abs(rows @ metric)) < 1e-12 and all(sp.simplify(rest[b] - sp.diff(f, X[b])) == 0 for b in range(4)))
eta, hbar, G = sp.symbols("eta hbar G", positive=True)
check("eta x curvature = 2 pi / hbar x energy gives G = 1 / (4 hbar eta)", sp.solve(sp.Eq(eta * 8 * sp.pi * G, 2 * sp.pi / hbar), G) == [1 / (4 * hbar * eta)])

# ---------------------------------------------------------------- bookkeeping
print("\n   Which line uses which premise")
lines = {
    1: ("everything weighs, and curvature through a front is never negative", ["Q", 5], [6, 7, 8]),
    2: ("the total of a free piece is weight x (1, velocity)", [5, "pieces"], [6, 8]),
    3: ("light bends around everything, so everything collides with light", ["V1", "vac", "room"], [6, 8]),
    4: ("one linear rule for everything", ["Q", "pieces"], [6, 8]),
    5: ("the rule is a common factor", ["V1"], [6, 8]),
    6: ("E^2 = m^2 + p^2, and the vacuum gives no work", ["V1", "pieces"], [6, 8]),
    7: ("the factor is 2 pi / (hbar eta)", [5, 6, "V1", "vac"], [7]),
    8: ("point by point", [5], [7]),
    9: ("Einstein's equation", ["V1"], [7]),
}
table = {6: {"Q", 5, "V1", "vac", "room", "pieces"}, 7: {"Q", 5, 6, "V1", "vac"}, 8: {"Q", 5, "V1", "vac", "room", "pieces"}}
got = {s: set().union(*(set(v[1]) for v in lines.values() if s in v[2])) for s in table}
for number, (what, needs, steps) in lines.items():
    print(f"      {number}. {what}: {', '.join(map(str, needs))}   [steps {', '.join(map(str, steps))}]")
check("the lines use exactly what the two pages list for steps 6, 7 and 8. Steps 6 and 8 do not use step 7", got == table and all(7 not in table[s] for s in (6, 8)))

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
