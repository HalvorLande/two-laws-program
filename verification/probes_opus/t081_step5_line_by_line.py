"""Turn 81 (Opus). Step 5 on the route without C3, line by line. Each part tests one line of the proof.

1. Small changes that have an exact opposite: act on the other side.
3. From the rule for full entropy to "no dip along every snapshot".
4. Rim, blur and weak gravity against many changes side by side.
5. Bent snapshots gain only at second order.
6. No dip along every snapshot means: the value is an average of the values one step further out. How errors add up.
7. Far away nothing is left, for all but a few tilts, and tilts are continuous. Why one space dimension is not enough.
8. Only the bend matters: distance from the cut times curvature.
9. From small changes of the vacuum to all states, and flat cuts of all tilts.
   Which line uses which premise.

Run: python -B -X utf8 -W error verification/probes_opus/t081_step5_line_by_line.py
"""
import itertools
import math

import numpy as np
from scipy.optimize import linprog

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(81)
hermitian = lambda n: (lambda a: (a + a.conj().T) / 2)(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))


def log_of(r):
    w, v = np.linalg.eigh(r)
    return (v * np.log(w)) @ v.conj().T


entropy = lambda r: float(-np.trace(r @ log_of(r)).real)

# ---------------------------------------------------------------- 1
print("1. Changes that have an exact opposite")
DIM = 5
omega = rng.normal(size=(DIM, DIM)) + 1j * rng.normal(size=(DIM, DIM))          # vacuum: rows = this side, columns = other side
omega /= np.linalg.norm(omega)
vac = omega @ omega.conj().T
generator = -log_of(vac)


def act_on_other_side(b, step):
    """This side after the other side was weakly acted on with 1 + step * b."""
    push = np.eye(DIM) + step * (b - np.trace(omega @ b.T @ omega.conj().T).real * np.eye(DIM))
    return omega @ push.T @ omega.conj().T


kick = hermitian(DIM)
plus, minus = act_on_other_side(kick, 1e-3), act_on_other_side(kick, -1e-3)
check("acting on the other side gives a change and its exact opposite, both true states", np.allclose(plus + minus, 2 * vac) and min(np.linalg.eigvalsh(plus)[0], np.linalg.eigvalsh(minus)[0]) > 0 and np.linalg.norm(plus - vac) > 1e-5)
reach = np.array([(act_on_other_side(b, 1.0) - vac).reshape(-1) for b in (hermitian(DIM) for _ in range(DIM**2 + 5))])
check("every small change of this side can be made in this way", np.linalg.matrix_rank(np.hstack([reach.real, reach.imag]), tol=1e-9) == DIM**2 - 1)
relative = lambda r: float(np.trace(r @ (log_of(r) - log_of(vac))).real)
loss = [relative(act_on_other_side(kick, s)) for s in (2e-3, 1e-3)]
law = float(np.trace((plus - vac) @ generator).real) / 1e-3
check("the entropy follows the generator, and what is missing is of second order", abs(loss[0] / loss[1] - 4) < 0.05 and abs((entropy(plus) - entropy(minus)) / 2e-3 - law) < 1e-3 and abs(law) > 1e-3, f"missing share falls by {loss[0] / loss[1]:.2f} when the change is halved")
anywhere = [(lambda a: a @ a.conj().T / np.linalg.norm(a) ** 2)(rng.normal(size=(DIM, DIM)) + 1j * rng.normal(size=(DIM, DIM))) for _ in range(100)]
room_left = [entropy(vac) + float(np.trace((r - vac) @ generator).real) - entropy(r) for r in anywhere + [act_on_other_side(kick, s) for s in (-0.1, 0.1)]]
check("the entropy is never above what the generator says, near or far from the vacuum", min(room_left) > 0, f"smallest distance {min(room_left):.3f}")

# ---------------------------------------------------------------- 3
print("\n3. From full entropy to 'no dip along every snapshot'")
SNAPSHOTS, CUTS = 6, 8
tight = []
for _ in range(400):
    slope = rng.normal(size=(SNAPSHOTS, CUTS))
    slope[:, 0] = rng.normal()                                                 # column 0: the edge itself, on every snapshot
    size = 1e-4
    full = lambda sign: np.max(np.min(1.0 + sign * size * slope, axis=1))      # in the vacuum all these cuts tie at 1
    tight.append((full(1) + full(-1) - 2.0, np.max(np.min(slope, axis=1)) - slope[0, 0]))
tight = np.array(tight)
check("if some cut on every snapshot lies lower than the edge, a change and its opposite do not add up to zero", np.all(tight[tight[:, 1] < -1e-9, 0] < 0) and np.sum(tight[:, 1] < -1e-9) > 50, f"{np.sum(tight[:, 1] < -1e-9)} of 400 random worlds excluded")

# ---------------------------------------------------------------- 4
print("\n4. Rim, blur and weak gravity")


def rim_cost(edge, size, points=4000):
    """Smallest extra area (half the squared slope, summed) if the cut is shifted by 1 within radius 1 and not at all beyond `size`.
    The edge of a side has `edge` dimensions, one less than space."""
    r = np.geomspace(1, size, points)
    middle, width = np.sqrt(r[1:] * r[:-1]), np.diff(r)
    sphere = 2 * math.pi ** (edge / 2) / math.gamma(edge / 2)
    return 0.5 / np.sum(width / (sphere * middle ** (edge - 1)))               # springs in a row: the softest path


costs = {edge: [rim_cost(edge, size) for size in (1e2, 1e4, 1e8)] for edge in (1, 2, 3)}
check("one small change: in two and three space dimensions the rim can be made as cheap as one likes, in four it cannot", costs[1][2] < 1e-6 and costs[2][0] > 1.9 * costs[2][1] > 3.7 * costs[2][2] and costs[3][2] > 0.99 * 2 * math.pi, f"three: {', '.join(f'{v:.2f}' for v in costs[2])}. Four: {costs[3][2]:.2f} at any size")


def hidden(space, room, reach, blur=1.0, rim=1.0, second=1.0, mass=None, order=2):
    """Largest first-order dip per change that rim, blur and second order can hide, for the best size of the changes.
    Lengths in units of the blur width, price of area 1. The changes sit at distance `reach` from the cut and from each other."""
    copies = (room / reach) ** (space - 1)
    cover = blur * math.sqrt(room ** (space - 1)) + rim * room ** (space - 2) * reach
    size = np.geomspace(1e-30, 1, 6001)
    if mass is not None:                                                       # weak field: all changes together stay far from a black hole
        size = size[size**order * copies * mass / room ** (space - 2) < 0.01]
    return float(np.min(cover / (copies * size) + second * size))


slopes = {d: math.log(hidden(d, 1e24, 10) / hidden(d, 1e20, 10)) / math.log(1e4) for d in (2, 3, 4)}
check("many small changes side by side: with more room the hidden dip goes to zero, in two, three and four dimensions", all(v < -0.2 for v in slopes.values()), ", ".join(f"{d}: room^{v:.2f}" for d, v in slopes.items()))
rooms = (1e12, 1e16, 1e20)
weak, floor = [[hidden(3, room, 1e3, mass=1e-3, order=o) for room in rooms] for o in (2, 1)]
check("this still holds if gravity is kept weak, because small changes of the vacuum carry energy only at second order", weak[0] > 50 * weak[1] > 2500 * weak[2] and weak[2] < 1e-4, ", ".join(f"{v:.0e}" for v in weak))
check("if they carried it at first order, as I assumed in turn 75, a floor would remain", floor[2] > 0.9 * floor[1] and floor[2] > 1e3 * weak[2], ", ".join(f"{v:.0e}" for v in floor))
SIZE = 40
levels = np.concatenate([[0], rng.uniform(0.5, 3, size=SIZE - 1)])
turn, _ = np.linalg.qr(rng.normal(size=(SIZE, SIZE)) + 1j * rng.normal(size=(SIZE, SIZE)))
energy, lowest, push = (turn * levels) @ turn.conj().T, turn[:, 0], hermitian(SIZE) / SIZE


def after(step, what):
    state = lowest + step * push @ lowest
    return (state.conj() @ what @ state).real / (state.conj() @ state).real


probe = hermitian(SIZE)
answer = [(after(s, energy) - after(0, energy), after(s, probe) - after(0, probe)) for s in (1e-3, 5e-4)]
check("that is so: halving a change halves what it does to other measurements, but divides the energy it costs by four", answer[1][0] > 0 and abs(answer[0][0] / answer[1][0] - 4) < 0.01 and abs(answer[0][1] / answer[1][1] - 2) < 0.05)

# ---------------------------------------------------------------- 5
print("\n5. Bent snapshots")
PLACES, HEIGHTS = 60, 81
heights = np.linspace(-1, 1, HEIGHTS)
phases = rng.uniform(-1, 1, size=(PLACES, 3))
gain = np.array([a * heights + b * np.sin(2 * heights) + 0.3 * c for a, b, c in phases])
gain -= gain.mean(axis=0)[None, :] - (-1.0 + 0.2 * np.cos(heights))[None, :]    # every unbent snapshot dips by at least 0.8


def best_snapshot(size, stiff):
    """The snapshot that hides the dip best. Bending in time costs area: `stiff` times half the squared step."""
    value = size * gain[0]
    for place in range(1, PLACES):
        value = np.max(value[:, None] - 0.5 * stiff * (heights[:, None] - heights[None, :]) ** 2, axis=0) + size * gain[place]
    return float(np.max(value)) / (size * PLACES)


straight = float(np.max(gain.mean(axis=0)))
bent = [best_snapshot(s, 1.0) for s in (1e-1, 1e-3, 1e-5)]
check("small changes: bending the snapshot does not hide a dip, since it costs area at zeroth order", abs(bent[2] - straight) < 1e-9 and straight < -0.7 and bent[0] > straight + 0.01, ", ".join(f"{v:.3f}" for v in bent))
check("if bending cost nothing, it could hide the dip better at any size", best_snapshot(1e-5, 0.0) > straight + 0.1, f"{best_snapshot(1e-5, 0.0):.3f}")

# ---------------------------------------------------------------- 6
print("\n6. The value is an average of the values one step further out")
STEP = np.linspace(-1, 1, 41)                                                  # one step out: distance 1, moment between -1 and 1


def dip_and_average(rows):
    """rows[s, i]: how much change i raises the value at step s compared with here.
    Returns the deepest dip along every snapshot, and weights of the steps whose average is zero for all changes, if there are any."""
    many, kinds = rows.shape
    best = linprog(np.append(np.zeros(kinds), -1.0), A_ub=np.hstack([rows, np.ones((many, 1))]), b_ub=np.zeros(many), bounds=[(-1, 1)] * kinds + [(0, None)])
    found = linprog(np.zeros(many), A_eq=np.vstack([rows.T, np.ones(many)]), b_eq=np.append(np.zeros(kinds), 1.0), bounds=[(0, None)] * many)
    return -best.fun, found.x if found.status == 0 else None


def world(direction, kinds=8):
    """A world in which the value does not change along (moment, distance) = (direction, 1)."""
    waves = rng.uniform(0.5, 2, size=kinds), rng.uniform(0, 6, size=kinds)
    return np.sin(np.outer(STEP - direction, waves[0]) + waves[1]) - np.sin(waves[1])


results = [(d, *dip_and_average(world(d))) for d in (-1.0, -0.3, 0.0, 0.5, 1.0)]
check("if nothing dips along every snapshot, one and the same average serves all changes", all(dip < 1e-9 and w is not None and abs(w @ STEP - d) < 1e-6 for d, dip, w in results), "directions " + ", ".join(f"{w @ STEP:.1f}" for _, _, w in results if w is not None))
mixed = np.hstack([world(-0.5), world(0.5)])
dip, weights = dip_and_average(mixed)
check("if two sorts of matter want different directions, some change dips along every snapshot", dip > 1e-3 and weights is None, f"{dip:.3f}")


def walk(steps, error, weights):
    """Largest value here, if each average may be wrong by `error` in the worst way and the value is zero after `steps` steps."""
    value = np.zeros(steps * (len(weights) - 1) + 1)
    for _ in range(steps):
        value = np.convolve(value, weights, mode="valid") + error
    return value.item()


weights = rng.dirichlet(np.ones(41))
sums = [walk(n, 1e-6, weights) for n in (10, 100)]
check("small errors only add up: a hundred steps give a hundred times the error of one", abs(sums[0] - 1e-5) < 1e-12 and abs(sums[1] - 1e-4) < 1e-12)

# ---------------------------------------------------------------- 7
print("\n7. Far away")


def deepest(strength, angles, reach=0.05):
    """Packets of matter with energy 1, place x and direction angle. Behind a cut at (t, x) each contributes its distance from the cut,
    and gravity pays back the share strength(angle)."""
    angle, place = [v.reshape(-1) for v in np.meshgrid(angles, np.linspace(-0.9, 1, 6))]
    value = lambda t, x_: (1 - strength(angle)) * np.maximum(place + t * np.cos(angle) - x_, 0)
    return dip_and_average(np.array([value(reach * f, -reach) - value(0.0, 0.0) for f in STEP]))[0]


two_ways, all_ways = np.array([0.0, math.pi]), np.linspace(0, math.pi, 25)
wrong = {"right": lambda a: np.ones_like(a), "too weak": lambda a: 0.9 * np.ones_like(a), "too strong": lambda a: 1.1 * np.ones_like(a), "depends on direction": lambda a: 1 + 0.1 * np.cos(a), "wrong in one oblique direction": lambda a: 1 - 0.1 * (np.abs(a - all_ways[8]) < 1e-9)}
found = {name: deepest(f, all_ways) for name, f in wrong.items()}
check("right gravity gives no dip, wrong gravity does, even if only one oblique direction is wrong", found["right"] < 1e-12 and min(v for k, v in found.items() if k != "right") > 1e-3, ", ".join(f"{k}: {v:.3f}" for k, v in found.items()))
one_way = lambda a: np.where(a < 1e-9, 0.5, 1.0)
check("only matter that rides exactly along the light front escapes, so in one space dimension wrong gravity slips through", deepest(one_way, two_ways) < 1e-9 and deepest(one_way, all_ways) < 1e-9 and deepest(lambda a: 0.5 * np.ones_like(a), two_ways) > 1e-3)


def riding(velocities, tilt, time):
    """Share of the matter that is still within distance 1 of a light front moving in the direction `tilt`."""
    return float(np.mean(time * (1 - velocities @ np.array([math.cos(tilt), math.sin(tilt)])) < 1))


k = np.column_stack([5 + rng.normal(size=200_000), rng.normal(size=200_000)])
ordinary = k / np.linalg.norm(k, axis=1)[:, None]
wires = np.tile([1.0, 0.0], (1000, 1))                                         # strange matter that only runs along x and never spreads
shares = [riding(ordinary, 0.0, t) for t in (1e2, 1e4, 1e6)]
check("ordinary matter spreads and leaves every front", shares[0] > 5 * shares[1] > 25 * shares[2], ", ".join(f"{v:.4f}" for v in shares))
check("matter that never spreads rides along one front for ever, but not along a slightly tilted one", riding(wires, 0.0, 1e9) == 1 and all(riding(wires, t, 1e9) == 0 for t in (1e-4, -1e-4, 1e-2, 1.0)))
speed, heading = np.sqrt(rng.uniform(size=100_000)), rng.uniform(0, 2 * math.pi, size=100_000)
speed[:50_000] = 1.0
velocity = np.column_stack([speed * np.cos(heading), speed * np.sin(heading)])
apart = 0.02
lag = [1 - velocity @ np.array([math.cos(a), math.sin(a)]) for a in (0.0, apart)]
check("nothing can ride along two different fronts, so only a few tilts can be exceptions", np.min(np.maximum(*lag)) >= (1 - math.cos(apart / 2)) * (1 - 1e-9) and np.min(np.maximum(*lag)) < 1.5 * (1 - math.cos(apart / 2)))

# ---------------------------------------------------------------- 8
print("\n8. Only the bend matters")
cuts = np.arange(0, 400)
curvature = np.zeros(400)
curvature[rng.integers(50, 300, size=30)] = rng.normal(size=30)
visible = np.array([np.sum(np.maximum(cuts - c, 0) * curvature) for c in cuts])
area = -visible + 7.3 - 0.21 * cuts                                            # a leftover from far away: a constant and a slope
bend = lambda f: f[2:] - 2 * f[1:-1] + f[:-2]


def from_bend(bends, start=399):
    """Rebuild the visible part from the bend of the area alone, knowing only that nothing visible is left behind the last cut."""
    out = np.zeros(start + 1)
    for c in range(start - 2, -1, -1):
        out[c] = 2 * out[c + 1] - out[c + 2] - bends[c]
    return out


check("the bend of the area gives the visible part back, whatever constant and slope are left over from far away", np.max(np.abs(from_bend(bend(area)) - visible)) < 1e-8 and np.max(np.abs(area + visible)) > 5)
check("and it is distance from the cut times curvature", np.allclose(bend(visible), curvature[1:-1]) and np.any(curvature != 0))

# ---------------------------------------------------------------- 9
print("\n9. From small changes to all states, and to every point")


def rank_on_vacuum(shape):
    """How many independent measurements of one side can be told apart by what they do to the vacuum."""
    units = []
    for i, j in itertools.product(range(DIM), repeat=2):
        unit = np.zeros((DIM, DIM))
        unit[i, j] = 1
        units.append((unit @ shape).reshape(-1))
    return np.linalg.matrix_rank(np.array(units))


check("a measurement on one side is fixed by what it does to the vacuum, if nothing has probability zero", rank_on_vacuum(omega) == DIM**2 and rank_on_vacuum(omega @ np.diag([0, 1, 1, 1, 0])) < DIM**2)
other = -log_of(omega.T @ omega.conj())
both = lambda shape: generator @ shape - shape @ other.T
excited = hermitian(DIM) @ omega
check("for both sides together that fails: their difference gives zero on the vacuum, and not elsewhere", np.linalg.norm(both(omega)) < 1e-10 and np.linalg.norm(both(excited)) > 0.1)
N = 128
grid = (np.arange(N) - N // 2) * 0.125
lam, y = np.meshgrid(grid, grid, indexing="ij")
bumps = [(rng.uniform(-2, 2), rng.uniform(-2, 2), rng.normal()) for _ in range(5)]
surface = lambda a, b: sum(h * np.exp(-((a - p) ** 2) - (b - q) ** 2) for p, q, h in bumps)


def from_cuts(q, c):
    """Fourier component (q, -q c) of the curvature on a light front, from flat cuts lam = c y + p only."""
    sums = np.array([np.sum(surface(c * grid + p, grid)) * 0.125 for p in grid * 2])
    return np.sum(sums * np.exp(-1j * q * grid * 2)) * 0.25


miss = max(abs(from_cuts(q, c) - np.sum(surface(lam, y) * np.exp(-1j * (q * lam - q * c * y))) * 0.125**2) for q in (0.3, 1.0, 2.0) for c in (-1.0, 0.0, 0.5))
check("sums over flat cuts of all tilts fix the curvature on a light front at every point", miss < 1e-6, f"{miss:.0e}")

print("\n   Which line uses which premise")
lines = {
    1: ("small changes with an exact opposite", ["Q", "V3", "vac"]),
    2: ("in empty space the flat cut is the cheapest, and all shifted flat cuts tie", ["C1", "C2", "vac", "cheap"]),
    3: ("no change dips along every snapshot, up to rim, blur and second order", ["Q", "C2"]),
    4: ("many changes side by side beat rim, blur and second order", ["V2", "V3", "weak", "room"]),
    5: ("bent snapshots do not help", ["V1", "cheap"]),
    6: ("the value here is an average of the values further out", ["vac"]),
    7: ("far away nothing is left that depends on the cut", ["V1", "V3", "vac", "weak", "two"]),
    8: ("so the generator is distance times curvature", ["C1", "V1", "V2", "weak"]),
    9: ("for all states and both sides", ["Q", "V3", "vac"]),
}
step5 = {"Q", "C1", "C2", "V1", "V2", "V3", "weak", "vac", "room", "two", "cheap"}
used = set().union(*(set(v[1]) for v in lines.values()))
for number, (what, needs) in lines.items():
    print(f"      {number}. {what}: {', '.join(needs)}")
check("the nine lines use exactly what the table lists for step 5, and neither C3 nor Law 0 nor N", used == step5 and not used & {"C3", "L0", "N"})

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
