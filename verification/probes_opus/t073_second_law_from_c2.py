"""Turn 73 (Opus). Does the rule for the full entropy (C2) contain the second law (C3)?

For small changes and FLAT cuts: yes, if C2 is taken to the letter and space has at least two dimensions. That is enough for gravity.
For WAVY cuts: no. A world with matter slower than light obeys C2 and breaks C3 (section C).
The reason is not that both sides of a cut have the same full entropy (that fails for a ball). It is that a true entropy
answers small changes in proportion: opposite changes give opposite answers. A "largest of smallest values" does so only if nothing can dip.

A. Equal sides: a counterexample.   B. Cuts of a light front if they all cost the same in empty space.   C. Matter slower than light.
D. From flat cuts to gravity and one top speed.   E. Second order.   F. If C2 is only good up to about a bit.   G. Bookkeeping, two routes.

Run: python -B -X utf8 -W error verification/probes_opus/t073_second_law_from_c2.py
"""
import itertools
import math

import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(73)

# ---------------------------------------------------------------- A
print("A. Do both sides have the same full entropy?")
radii = np.linspace(0, 3, 301)                                                 # spheres in empty, flat space at one moment
edge = 1.0
ball = min(r * r for r in radii if r >= edge - 1e-12)                          # cuts that enclose the ball, area in units of 4 pi
outside = min(r * r for r in radii if r <= edge + 1e-12)                       # cuts that enclose the outside
check("no: in empty space a ball has its area, and its outside has zero", ball == edge**2 and outside == 0)
BASE, HEIGHT, LENGTH = 2.0, 1.0, 10.0                                          # half-plane with a triangular bulge
with_bulge = LENGTH - BASE + 2 * math.hypot(BASE / 2, HEIGHT)
check("no: the same for half a space with a bulge", with_bulge > LENGTH, f"bulging side {with_bulge:.2f}, other side {LENGTH:.2f}")


def entropy(rho):
    w = np.linalg.eigvalsh(rho)
    return float(-np.sum(w * np.log(w)))


raw = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
rho = raw @ raw.conj().T + 0.3 * np.eye(4)
rho /= np.trace(rho).real
push = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
push = push + push.conj().T
push -= np.trace(push).real / 4 * np.eye(4)
uneven = lambda size: abs(entropy(rho + size * push) + entropy(rho - size * push) - 2 * entropy(rho)) / size
check("but every entropy with no probability zero answers small opposite changes oppositely", 5 < uneven(1e-3) / uneven(1e-4) < 20, f"{uneven(1e-3):.1e}, {uneven(1e-4):.1e}")

# ---------------------------------------------------------------- B
print("\nB. Cuts of a light front, if they all cost the same in empty space")
# Three light rays in a ring. A cut sits at height f on each ray. Cuts that enclose this side: on each ray go i steps back along the front and
# j steps along the other light direction. A snapshot is one monotone path (i, j) per ray. Area of flat space: -2 x sum over neighbours of
# (difference of front heights) x (difference of steps w), exact for small slopes.
REACH, RAYS = 3, 3


def paths():
    for moves in itertools.product((0, 1), repeat=2 * REACH - 1):
        i = j = 0
        track = [(0, 0)]
        for m in moves:
            if i == REACH or j == REACH:
                break
            i, j = i + (m == 0), j + (m == 1)
            track.append((i, j))
        yield tuple(track)


tracks = sorted(set(paths()))
longest = max(map(len, tracks))
code = lambda ij: ij[0] * (REACH + 1) + ij[1]
padded = np.array([[code(t[min(k, len(t) - 1)]) for k in range(longest)] for t in tracks])
CODES = (REACH + 1) ** 2
back, side = np.divmod(np.arange(CODES), REACH + 1)


def bend_cost(front_step, other_step, slow=0.0):
    """Second-order cost of a difference between neighbouring rays. slow > 0: part of the matter is slower than light and dislikes bends in time less."""
    return -2.0 * front_step * other_step + slow * (front_step + other_step) ** 2


def full(front, along, across, rays=RAYS, soft=None, slow=0.0):
    """Largest over all snapshots of the smallest value over all enclosing cuts. along[ray, i], across[ray, j]: response of the state."""
    table = np.zeros((CODES,) * rays)
    shape = lambda ray: tuple(-1 if k == ray else 1 for k in range(rays))
    height = [(front[r] - back).reshape(shape(r)) for r in range(rays)]
    step = [side.reshape(shape(r)) for r in range(rays)]
    for r in range(rays):
        table = table + (along[r][back] + across[r][side]).reshape(shape(r))
        if rays > 1:
            table = table + bend_cost(height[r] - height[(r + 1) % rays], step[r] - step[(r + 1) % rays], slow)
    best = table[tuple(padded.reshape((len(tracks),) + (1,) * (rays - 1) + (longest,) + (1,) * (rays - 1)) if r == 0 else
                       padded.reshape((1,) * r + (len(tracks),) + (1,) * (rays - 1 - r) + (1,) * r + (longest,) + (1,) * (rays - 1 - r)) for r in range(rays))]
    flat = best.reshape(best.shape[:rays] + (-1,))
    if soft is None:
        return float(flat.min(axis=-1).max())
    smallest = -soft * np.log(np.mean(np.exp(-flat / soft), axis=-1))
    return float(soft * np.log(np.mean(np.exp(smallest / soft))))


def response(front, share, share_across, rays=RAYS, only_behind=False):
    """First-order response of eta x area + visible entropy when the area answers with this share, for a random flow of energy along the rays."""
    grid = np.arange(-REACH - 1, 9)
    out = []
    for s in (share, share_across):
        energy = rng.normal(size=(rays, len(grid)))
        out.append((1 - s) * energy)
    if only_behind:                                                            # energy on the front, but only where the enclosing cuts sweep
        out[0] = out[0] * (grid[None, :] < np.array(front)[:, None])
    ramp = lambda e, p: float(np.sum(np.where(grid >= p, grid - p, 0) * e))
    along = np.array([[ramp(out[0][r], front[r] - i) - ramp(out[0][r], front[r]) for i in range(REACH + 1)] for r in range(rays)])
    across = np.array([[ramp(out[1][r], -j) - ramp(out[1][r], 0) for j in range(REACH + 1)] for r in range(rays)])
    return along, across


nothing = np.zeros((RAYS, REACH + 1))
wavy = [(2, 0, 1), (0, 2, 0), (1, 1, 0), (2, 1, 2)]
check("empty space: the full entropy of every cut of a light front is its area, whatever its shape", all(abs(full(f, nothing, nothing)) < 1e-12 for f in wavy + [(1, 1, 1)]))


def unevenness(front, share, share_across, size, tries=12, rays=RAYS, soft=None, slow=0.0):
    """How far the full entropy is from answering opposite changes oppositely, per size of the change: smallest and largest over random changes."""
    found = []
    for _ in range(tries):
        a, b = response(front, share, share_across, rays)
        values = [full(front, sign * size * a, sign * size * b, rays, soft, slow) for sign in (1, -1, 0)]
        found.append(-(values[0] + values[1] - 2 * values[2]) / size)
    return min(found), max(found)


wrong = {s: min(unevenness(f, s, s, 1e-4)[0] for f in wavy) for s in (0.0, 0.5, 0.9, 1.1, 2.0)}
check("if the area does not answer with exactly the right strength, every change breaks proportionality", all(v > 1e-3 for v in wrong.values()), ", ".join(f"{s}: {v:.3f}" for s, v in wrong.items()))
check("with the right strength nothing breaks", max(abs(x) for f in wavy for x in unevenness(f, 1.0, 1.0, 1e-4)) < 1e-12)
state = rng.bit_generator.state
large = unevenness((2, 0, 1), 0.0, 0.0, 1e-3)[0]
rng.bit_generator.state = state
tiny = unevenness((2, 0, 1), 0.0, 0.0, 1e-5)[0]
check("the violation is of first order: per size of the change it does not shrink", abs(large / tiny - 1) < 0.02, f"{large:.4f}, {tiny:.4f}")
one_front = min(unevenness(f, 0.9, 1.0, 1e-4)[0] for f in wavy)
flat_one = unevenness((1, 1, 1), 0.9, 1.0, 1e-4)
check("wavy cuts also see a wrong strength along one front only, flat cuts do not", one_front > 1e-3 and max(map(abs, flat_one)) < 1e-12, f"wavy {one_front:.4f}")
rising = np.array([[0.1 * k for k in range(REACH + 1)]] * RAYS)                   # a response that grows with every step, the same on each ray


def flat_gap(along, across, front=(1, 1, 1), size=1e-3, slow=0.0):
    return -(full(front, size * along, size * across, slow=slow) + full(front, -size * along, -size * across, slow=slow) - 2 * full(front, nothing, nothing, slow=slow)) / size


check("flat cuts miss a wrong strength on both fronts if the two responses have opposite signs, wavy cuts do not",
      abs(flat_gap(rising, -0.7 * rising)) < 1e-12 and flat_gap(rising, 0.7 * rising) > 1e-3 and flat_gap(rising, -0.7 * rising, (2, 0, 1)) > 1e-3)
check("in one space dimension there are no wavy cuts, and one wrong front goes unnoticed", max(map(abs, unevenness((1,), 0.0, 1.0, 1e-4, rays=1))) < 1e-12)

a, b = response((1, 1, 1), 0.0, 1.0, only_behind=True)
check("energy one step behind the cut is felt by cuts that enclose it, in proportion to the distance", np.all(np.abs(a[:, 2]) > 1e-3) and np.all(a[:, :2] == 0) and np.all(b == 0))
# The argument itself, without a lattice of steps: shave a peak of the front. Metric -du dv + dx^2, cut at v = height(x), u = step(x).
# Outside the peak the old edge is kept, step zero. Inside, the snapshot may take any step that no signal from the edge can bridge:
# step x (height difference) <= distance^2. So the step has to shrink to zero towards the rim of the peak.
x = np.linspace(0, 1, 401)[:-1]
dx = x[1] - x[0]
turn = lambda q: np.roll(q, -1) - q
length = lambda h, w: float(np.sum(np.sqrt(dx**2 - turn(h) * turn(w))))
apart = np.abs(x[:, None] - x[None, :])
apart = np.minimum(apart, 1 - apart)
gains, forced = [], []
for _ in range(200):
    f = 0.03 * np.cos(2 * np.pi * (x - rng.random())) + 0.01 * np.cos(4 * np.pi * (x - rng.random()))
    level = f.max() - rng.uniform(0.1, 0.5) * (f.max() - f.min())
    peak = f > level
    cap = np.where(peak, level + 0.2 * (f - level), f)                         # a low, rounded cap instead of a flat top
    drop = cap[:, None] - f[None, :]
    allowed = np.min(np.where(~peak[None, :] & (drop > 0), apart**2 / np.where(drop > 0, drop, 1), np.inf), axis=1)
    bump = sum(rng.normal() * np.cos(2 * np.pi * k * (x - rng.random())) for k in range(1, 4))
    step = np.where(peak, allowed * 10 ** rng.uniform(-4, 0) * (1.05 + bump / np.abs(bump).max()) / 2.05, 0)
    while np.any(dx**2 < turn(cap) * turn(step)):                              # neighbours on the cut must not reach each other either
        step = step / 2
    gains.append(length(np.where(peak, level, f), step) - length(f, 0 * f))
    if np.all(np.diff(cap[peak], 2) < 0) and np.all(np.diff(np.flatnonzero(peak)) == 1):
        forced.append((length(cap, step) - length(f, 0 * f)) / (np.sum(step) * dx))
check("shaving a peak never makes a cut longer, on any snapshot; with a rounded cap every step off the front makes it shorter",
      np.max(gains) < 1e-12 and len(forced) > 20 and max(forced) < -1e-3, f"{len(forced)} rounded caps, at best {max(forced):.3f} per unit of step")

# ---------------------------------------------------------------- C
print("\nC. Some matter is slower than light")
SLOW = 0.2                                                                     # 1/2 x (its share of the price) x (1 - speed^2), always below 1/2
edge_cost = lambda f: sum(bend_cost(f[r] - f[(r + 1) % RAYS], 0, SLOW) for r in range(RAYS))
worst = 0.0
for _ in range(50):                                                            # exact lengths: the share 0.8 of the price belongs to matter of speed^2 = 1/2
    dh, dw = 1e-3 * rng.normal(size=2)
    exact = sum(share * (math.sqrt(1 + (dh - dw) ** 2 - speed2 * (dh + dw) ** 2) - 1) for share, speed2 in ((0.2, 1.0), (0.8, 0.5)))
    worst = max(worst, abs(exact - bend_cost(dh, dw, 0.5 * 0.8 * (1 - 0.5))))
check("the cost of small bends used here agrees with exact lengths in the two light cones", worst < 1e-10 and SLOW == 0.5 * 0.8 * (1 - 0.5), f"error {worst:.0e} for bends of 1e-3")
check("then a wavy cut of a light front costs more than a flat one, already in empty space, so pushing it outward to a flat one breaks C3", all(edge_cost(f) > 0.1 for f in wavy) and edge_cost((2, 2, 2)) == 0)
check("the rule C2 does not mind: the full entropy of the wavy side is that of a flat one", all(abs(full(f, nothing, nothing, slow=SLOW)) < 1e-12 for f in wavy + [(1, 1, 1)]))
bend = rng.normal(size=(200, 12))
bent = lambda t, speed: np.sum(np.sqrt(1 - speed**2 * 1e-2 * (np.roll(t, -1, axis=-1) - t) ** 2), axis=-1) - t.shape[-1]
check("bending a flat cut in time never makes it dearer, for light and for slower matter", np.max(bent(bend, 1.0)) < 0 and np.max(bent(bend, 0.6)) < 0 and np.all(bent(bend, 0.6) > bent(bend, 1.0)))
missed = max(abs(x) for f in wavy for x in unevenness(f, 0.9, 1.0, 1e-4, slow=SLOW))
check("my first argument fails here: wavy cuts no longer notice a wrong strength along one front", missed < 1e-9, f"{missed:.0e}")
check("flat cuts still notice when both responses have the same sign", flat_gap(rising, 0.7 * rising, slow=SLOW) > 1e-3 and flat_gap(rising, rising, slow=SLOW) > 1e-3)

# ---------------------------------------------------------------- D
print("\nD. From flat cuts to gravity and one top speed")
# C2 forbids any small change for which both slopes (back along the front, along the other light direction) have the same sign.
tilt = rng.normal(size=(300, 2, 6))
clash = [np.linalg.lstsq(m, np.ones(2), rcond=None)[0] for m in tilt]
check("two independent slopes always allow a change where both have the same sign, so C2 makes them proportional, with opposite signs", all(np.all(m @ d > 0.5) for m, d in zip(tilt, clash)))
u, v = np.meshgrid(np.linspace(-6, 6, 121), np.linspace(-6, 6, 121), indexing="ij")
gap = []
for mu in (0.0, 0.3, 1.0, 4.0):                                                # cost depends on one combination only: constant along an outward direction
    cost = np.tanh(u - mu * (-v)) if mu else np.tanh(u)
    along_front, other = -(np.roll(cost, -1, 1) - cost)[:-1, :-1], (np.roll(cost, -1, 0) - cost)[:-1, :-1]
    gap.append(np.max(along_front * other))
check("such a cost is constant along an outward direction, so it is zero everywhere if it is zero far away", max(gap) <= 1e-15)
def rides_along(dimensions, mass, t):                                          # share of a packet that is still within distance 1 behind the front after time t
    momentum = np.random.default_rng(1).normal(size=(20000, dimensions)) * 0.5
    momentum[:, 0] = np.abs(momentum[:, 0]) + 0.5
    return np.mean(t * (1 - momentum[:, 0] / np.sqrt(np.sum(momentum**2, axis=1) + mass**2)) < 1)


check("the exception, matter riding along one front for ever, needs one space dimension and no mass", rides_along(1, 0.0, 1e6) == 1 and max(rides_along(2, 0.0, 1e6), rides_along(3, 0.0, 1e6), rides_along(1, 0.5, 1e6)) < 0.01 < 0.1 < rides_along(2, 0.0, 10.0))
# planes to points: the sum of curvature over every flat cut, in every direction, fixes X_kk for every light direction k at every wave vector
ks = [np.concatenate([[1.0], n / np.linalg.norm(n)]) for n in rng.normal(size=(40, 3))]
pairs = [(a, b) for a in range(4) for b in range(a, 4)]
light_rows = np.array([[k[a] * k[b] * (1 if a == b else 2) for a, b in pairs] for k in ks])
flat_metric = np.array([(-1.0 if a == 0 else 1.0) if a == b else 0.0 for a, b in pairs])
check("flat cuts in all directions fix the curvature at every point, up to a multiple of the metric (dark energy)", np.linalg.matrix_rank(light_rows) == 9 and np.max(np.abs(light_rows @ flat_metric)) < 1e-12)
# one top speed. Curvature is symmetric and conserved, so every particle carries e = al E + be.p, k_i = a_i E + M_ij p_j, with k = e x velocity. Light: speed 1.
rows = []
for k in ks:
    n = k[1:]
    for i3 in range(3):
        row = np.zeros(1 + 3 + 3 + 9)
        row[0], row[1:4], row[4 + i3] = n[i3], n * n[i3], -1.0
        row[7 + 3 * i3 : 10 + 3 * i3] = -n
        rows.append(row)
_, size_, basis = np.linalg.svd(np.array(rows))
only = basis[-1] / basis[-1][0]
check("light fixes what curvature counts: energy and momentum with one common factor", size_[-1] < 1e-12 < 1e-3 < size_[-2] and np.allclose(only[1:7], 0) and np.allclose(only[7:].reshape(3, 3), np.eye(3)))
dispersion = lambda speed: lambda p, mass: math.sqrt(speed**2 * p @ p + mass**2)
p = np.array([0.3, -0.2, 0.5])
off = {}
for speed in (1.0, 0.9):
    e = dispersion(speed)
    velocity = np.array([(e(p + h, 0.7) - e(p - h, 0.7)) / 2e-5 for h in 1e-5 * np.eye(3)])
    off[speed] = np.linalg.norm(e(p, 0.7) * velocity - p)
check("then energy x velocity = momentum for everything that exchanges energy with light: E^2 = p^2 + m^2, and no slower matter", off[1.0] < 1e-9 and off[0.9] > 0.05, f"slower matter misses by {off[0.9]:.2f}")

# ---------------------------------------------------------------- E
print("\nE. Second order")


def second_order(front, change):
    """Minus the relative entropies: what is left once the first order is paid. change[ray, height], squared."""
    grid = np.arange(-REACH - 1, 9)
    along = np.array([[-float(np.sum(change[0][r][grid >= front[r] - i] ** 2)) for i in range(REACH + 1)] for r in range(RAYS)])
    across = np.array([[float(np.sum(change[1][r][: j] ** 2)) for j in range(REACH + 1)] for r in range(RAYS)])
    lowest = -float(sum(np.sum(change[0][r][grid >= min(front)] ** 2) for r in range(RAYS)))
    return along, across, lowest


worst = 0.0
for front in wavy + [(1, 1, 1)]:
    for _ in range(10):
        change = 1e-2 * rng.normal(size=(2, RAYS, 13))
        along, across, lowest = second_order(front, change)
        worst = max(worst, abs(full(front, along, across) / lowest - 1))
check("in a world with gravity the full entropy of a wavy side is that of the flat side that just encloses it", worst < 1e-9, "a square in the change, so again a possible entropy")

# ---------------------------------------------------------------- F
print("\nF. If C2 is only good up to about a bit")
hard = unevenness((2, 0, 1), 0.0, 0.0, 1e-4)[1]
softened = [unevenness((2, 0, 1), 0.0, 0.0, size, tries=6, soft=1.0)[1] for size in (1e-2, 1e-4)]
check("a rule that blurs competing cuts over one unit of entropy proves nothing", hard > 0.1 and abs(softened[1]) < 1e-2 * hard, f"exact rule {hard:.2f}, blurred rule {abs(softened[1]):.0e}")

# ---------------------------------------------------------------- G
print("\nG. Bookkeeping")
premises = ["Q", "L0", "N", "C1", "C2", "C3", "V1", "V2", "V3"]
main = {                                                                       # as in turn 71: step 5 from C3
    1: (["Q", "N"], "theorem"), 2: (["L0", "N"], "Agda"), 3: (["Q", "L0", "N"], "Agda"), 4: (["L0", "V1"], "Agda"),
    5: (["Q", "C1", "C3", "V1", "V2", "V3", "weak", "vac"], "paper"), 6: ([5, "mix"], "paper"), 7: ([5], "paper"), 8: ([6, "V1", "V2", "room"], "paper"),
    9: ([11, "V3", "short"], "theorem"), 10: ([5, 8, "V1", "vac"], "paper"), 11: ([10, "V1", "V3"], "paper"),
    12: ([7, 8], "estimate"), 13: ([11, 12, "C1", "V3", "short"], "theorem"), 14: (["L0", 7, "on", "mass"], "estimate"), 15: ([6, 7], "paper"), 16: (["C1", 8], "paper"),
    17: (["C1", "C2", "fair"], "estimate"), 18: (["N", "C2", "V3"], "paper"), 19: (["L0", "C2", "closed"], "Agda"), 20: ([13, "V3", "alpha"], "estimate"),
}
steps = main
second = dict(main)                                                            # step 5 for flat cuts from C2; wavy cuts are needed from step 10 on and still take C3
second[5] = (["Q", "C1", "C2", "V1", "V2", "V3", "weak", "vac", "two", "bend"], "paper")
second[7] = ([5, 6], "paper")
second[10] = ([5, 8, "V1", "vac", "C3"], "paper")


def roots(k, table, seen=()):
    if k in seen:
        raise ValueError(f"circular: {seen + (k,)}")
    return {k} if k not in table else set().union(*(roots(x, table, seen + (k,)) for x in table[k][0]))


routes = [{k: roots(k, table) for k in table} for table in (main, second)]
check("neither route is circular, and no premise is idle", all(set(premises) <= set().union(*r.values()) for r in routes))
falls = lambda *gone: [k for k in main if all(set(gone) & r[k] for r in routes)]
for name in premises:
    ks_ = falls(name)
    print(f"      without {name:2s}: {len(ks_):2d} of {len(main)} fall: {', '.join(map(str, ks_))}")
check("without C3 eight steps now survive, gravity and one top speed among them; without C2 only 17 to 19 fall", falls("C3") == [9, 10, 11, 13, 20] and falls("C2") == [17, 18, 19])
check("without both, all of them fall", falls("C2", "C3") == list(range(5, 21)))

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
