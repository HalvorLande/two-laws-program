"""Turn 83 (Opus). Steps 10 and 11 line by line, on the route without C3. Each part tests lines of the proof.

2.  The seam behind a passing body, and what is left over at finite distance. Other long-range pulls fade.
3.  The body does not notice in which state the matter was.
4.  The kick on the body depends only on what gravitates along the light front. It is the first moment of step 5.
5.  Which flat sides lie wholly on one side of the seam. Turn 79 used all of them, and that was wrong.
6.  What one front teaches, and what all fronts together teach.
7.  From flat sides on one front to all flat sides.
8.  First order in gravity is enough for an exact symmetry.
    The sideways world fails, and where.
    Which line uses which premise.

Run: python -B -X utf8 -W error verification/probes_opus/t083_steps_10_and_11.py
"""
import itertools
import math

import numpy as np
import sympy as sp

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(83)


# ---------------------------------------------------------------- motions of flat space
def flat(space):
    return np.diag([-1.0] + [1.0] * space)


def lorentz(a, b):
    """The motion x -> a (b.x) - b (a.x)."""
    g = flat(len(a) - 1)
    return np.outer(a, g @ b) - np.outer(b, g @ a)


def motion(turn, shift):
    out = np.zeros((len(shift) + 1,) * 2)
    out[:-1, :-1], out[:-1, -1] = turn, shift
    return out


def exp(m):
    """Exponential by repeated squaring of a short series."""
    small, out, term = m / 2**12, np.eye(len(m)), np.eye(len(m))
    for i in range(1, 12):
        term = term @ small / i
        out = out + term
    for _ in range(12):
        out = out @ out
    return out


def direction(space):
    e = rng.normal(size=space)
    return e / np.linalg.norm(e)


ray = lambda e: np.concatenate([[1.0], e])

# ---------------------------------------------------------------- 2
print("2. The seam behind a passing body")
space = 3
k = ray(np.array([1.0, 0, 0]))
theta = 0.05
tilt = lorentz(k, np.array([0, 0, 1.0, 0]))                                    # moves along k in proportion to the height y, and back
seam = exp(theta * tilt)
g = flat(3)
on_front = rng.normal(size=(50, 1)) * k + rng.normal(size=(50, 2)) @ np.eye(4)[2:]
moved = on_front @ seam.T
check("a tilt keeps all distances and keeps the front", np.allclose(seam.T @ g @ seam, g) and np.allclose(moved @ g @ k, 0))
check("on the front it is a shift along the rays that grows with the height", np.allclose(moved - on_front, theta * (on_front @ np.eye(4)[2])[:, None] * k) or np.allclose(moved - on_front, -theta * (on_front @ np.eye(4)[2])[:, None] * k))


def left_over(b, lab=1.0):
    """Shift along the rays behind a body at distance b, minus its constant and its slope, in units of the slope."""
    y = np.stack(np.meshgrid(np.linspace(-lab, lab, 21), np.linspace(-lab, lab, 21)), -1).reshape(-1, 2)
    shift = -b * np.log(np.linalg.norm(y - np.array([b, 0.0]), axis=1) / b)
    return np.max(np.abs(shift - y[:, 0]))


rest = [left_over(b) for b in (1e2, 1e3, 1e4)]
check("what is left over besides the tilt falls like 1 / distance", all(abs(a / b - 10) < 0.3 for a, b in zip(rest, rest[1:])), ", ".join(f"{r:.1e}" for r in rest))


def pull(gamma, b, scalar):
    """Sideways pull on resting matter while a body of fixed energy passes, summed over time.
    The field of the body is that of a body at rest with mass = energy / gamma, seen in motion."""
    v, mass = math.sqrt(1 - gamma**-2), 1 / gamma
    t = np.sinh(np.linspace(-22, 22, 40001)) * b / gamma
    r = np.sqrt((gamma * v * t) ** 2 + b**2)
    slope = mass * b / r**3
    if not scalar:
        slope = slope * gamma**2 * (1 + v**2)
    return float(np.sum(0.5 * (slope[1:] + slope[:-1]) * np.diff(t)))


grav, scal = [[pull(gm, 10.0, s) for gm in (10, 100, 1000)] for s in (False, True)]
check("gravity of a body of fixed energy stays the same as it gets faster, the pull of a light scalar field fades with the square", abs(grav[2] / grav[1] - 1) < 1e-3 and all(abs(a / b - 100) < 2 for a, b in zip(scal, scal[1:])) and abs(grav[2] - 0.4) < 1e-3, f"gravity {grav[2]:.3f} = 4 / b, scalar {', '.join(f'{s:.0e}' for s in scal)}")

# ---------------------------------------------------------------- 3
print("\n3. The body does not learn anything")
places = np.linspace(-8, 8, 4001)


def memory(b, moment=3.0):
    """Overlap of the body after passing matter with first moment +moment and -moment. The tilt depends on where exactly the body is."""
    wave = np.exp(-(places**2) / 4)
    wave = wave / np.linalg.norm(wave)
    tilt_there = 1.0 - places / b
    return abs(np.sum(wave**2 * np.exp(1j * tilt_there * 2 * moment)))


keeps = [1 - memory(b) for b in (1e2, 1e3, 1e4)]
check("for a distant body the states of the matter stay in superposition", all(abs(a / b - 100) < 5 for a, b in zip(keeps, keeps[1:])) and memory(3.0) < 0.5, f"loss {', '.join(f'{v:.0e}' for v in keeps)}")
size = 6
gen = (lambda a: (a + a.conj().T) / 2)(rng.normal(size=(size, size)) + 1j * rng.normal(size=(size, size)))
w, u = np.linalg.eigh(gen)
cross = lambda b: (u * np.exp(1j * w / b)) @ u.conj().T
h = 1e-5
kick = -1j * cross(3.0).conj().T @ (cross(3.0 + h) - cross(3.0 - h)) / (2 * h)
check("in quantum theory the kick on the body fixes how the matter is changed", np.allclose(kick, -gen / 9, atol=1e-8))

# ---------------------------------------------------------------- 4
print("\n4. The kick on the body")


def measured_kick(place, momentum, b):
    """Sideways kick on a light ray of energy 1 along k at height b, in the linear field of one free particle. Units G = 1."""
    mass2 = -(momentum @ g @ momentum)
    lam = np.sinh(np.linspace(-16, 16, 200001))
    b4 = np.array([0, 0, b[0], b[1]])
    x = lam[:, None] * k + b4 - place
    along = x @ g @ momentum
    r2 = np.einsum("ij,jk,ik->i", x, g, x) * mass2 + along**2                   # (mass x distance in the rest frame) squared
    grad = -(mass2 * x[:, 2:] + along[:, None] * momentum[None, 2:]) / r2[:, None] ** 1.5
    source = 2 * (momentum @ g @ k) ** 2 * 2                                     # h_kk = 4 G (p.k)^2 / (mass x distance)
    f = 0.5 * source * grad
    return np.sum(0.5 * (f[1:] + f[:-1]) * np.diff(lam)[:, None], axis=0)


def from_front(place, momentum, b):
    """The same from the front alone: weight E - p along k, at the point where the particle crosses the front."""
    weight = -(momentum @ g @ k)
    crossing = place + momentum * (place @ g @ k) / weight
    away = b - crossing[2:]
    return -4 * weight * away / (away @ away)


worst = 0.0
for _ in range(20):
    e, m = direction(3) * rng.uniform(0.1, 2), rng.uniform(0.3, 1)
    if e[0] > 0.8 * np.linalg.norm(e):
        e[0] = -e[0]
    p = np.concatenate([[math.sqrt(m**2 + e @ e)], e])
    place, b = rng.normal(size=4), 6 * np.array([math.cos(a := rng.uniform(0, 6)), math.sin(a)])
    want = from_front(place, p, b)
    worst = max(worst, np.linalg.norm(measured_kick(place, p, b) - want) / np.linalg.norm(want))
check("whatever matter does, the kick on the body depends only on what crosses the front, and where", worst < 1e-3, f"20 particles, largest deviation {worst:.0e}")
parts = [(rng.uniform(0.5, 2), rng.normal(size=2) + np.array([1, 0])) for _ in range(6)]
total, first = sum(q for q, _ in parts), sum(q * y for q, y in parts)


def expansion(b):
    exact = sum(q * math.log(np.linalg.norm(np.array([b, 0]) - y)) for q, y in parts)
    return abs(exact - total * math.log(b) + first[0] / b) * b


tail = [expansion(b) for b in (1e2, 1e3, 1e4)]
check("far away only a common shift and the first moment are left, the very sum of step 5", all(t * b < 0.6 * sum(q * (y @ y) for q, y in parts) for t, b in zip(tail, (1e2, 1e3, 1e4))) and tail[2] < 0.01 * abs(first[0]), ", ".join(f"{t:.0e}" for t in tail))

# ---------------------------------------------------------------- 5
print("\n5. Which flat sides lie on one side of the seam")
points = rng.uniform(-1, 1, size=(200_000, 4)) * np.array([1, 3, 3, 3])


def inside(kk, ll, x):
    """Side of the flat cut with light directions kk and ll: the points between the two fronts."""
    return (x @ g @ kk < 0) & (x @ g @ ll > 0)


above = points @ g @ k < 0                                                     # later than the seam
sides = [(k, ray(direction(3))) for _ in range(5)] + [(ray(direction(3)), k) for _ in range(5)]
clean = [np.mean(above[inside(a, b, points)]) for a, b in sides]
check("every flat side with the seam's own light direction lies wholly before or behind it, and its other side opposite", all(c in (0.0, 1.0) for c in clean) and all(np.mean(above[inside(b, a, points)]) == 1 - c for (a, b), c in zip(sides, clean)))
other = [np.mean(above[inside(ray(direction(3)), ray(direction(3)), points)]) for _ in range(5)]
check("all other flat sides are cut in two by the seam", all(0.01 < c < 0.99 for c in other), ", ".join(f"{c:.2f}" for c in other))
up, down = ray(np.array([0, 1.0, 0])), ray(np.array([0, -1.0, 0]))
start = np.array([0.0, 1.0, 0.5, 0.0])
leaves = start + 0.3 * down
check("in such a side a signal can leave before it meets the seam, so the part behind the seam does not know everything", (inside(down, up, start[None]) | inside(up, down, start[None]))[0] and start @ g @ k > 0 and leaves @ g @ k > 0 and not (inside(down, up, leaves[None]) | inside(up, down, leaves[None]))[0])

# ---------------------------------------------------------------- 6
print("\n6. What one front teaches, and what all fronts teach")


def basis(space):
    e = np.eye(space + 1)
    out = [motion(lorentz(e[a], e[b]), np.zeros(space + 1)) for a, b in itertools.combinations(range(space + 1), 2)]
    return out + [motion(np.zeros((space + 1, space + 1)), e[a]) for a in range(space + 1)]


def coordinates(m, base):
    return np.linalg.lstsq(np.array([b.reshape(-1) for b in base]).T, m.reshape(-1), rcond=None)[0]


def learned(space, fronts, bodies=True):
    """All pairs of motions whose commutator is known: a tilt along k with every flat side that has the light direction k,
    and shifts with flat sides (Borchers)."""
    base = basis(space)
    pairs = []
    wedge = lambda a, b: a[:, None] * b[None, :] - b[:, None] * a[None, :]
    for _ in range(fronts):
        kk = ray(direction(space))
        sideways = np.linalg.svd(np.vstack([flat(space) @ kk, kk]))[2][2:]
        tilts = [coordinates(motion(lorentz(kk, s), np.zeros(space + 1)), base) for s in sideways]
        boosts = []
        for _ in range(space + 2):
            ll = ray(direction(space))
            turn = lorentz(kk, ll)
            boosts.append(coordinates(motion(turn, turn @ rng.normal(size=space + 1)), base))
        shifts = [coordinates(motion(np.zeros((space + 1, space + 1)), e), base) for e in np.eye(space + 1)]
        pairs += [wedge(b, s) for b in boosts for s in shifts]
        if bodies:
            pairs += [wedge(t, x) for t in tilts for x in boosts + tilts + shifts]
    upper = np.triu_indices(len(base), 1)
    return np.array([p[upper] for p in pairs]), base, upper


table, enough = {}, {}
for d in (2, 3, 4):
    table[d] = [np.linalg.matrix_rank(learned(d, n)[0], tol=1e-8) for n in range(1, 9)]
    enough[d] = next((n for n, r in enumerate(table[d], 1) if r == math.comb(len(basis(d)), 2)), None)
check("fronts in a few directions already fix every commutator, in two, three and four dimensions", all(1 < (enough[d] or 0) for d in enough), ", ".join(f"{d}: {enough[d]} fronts fix all {table[d][-1]}" for d in table))
without = np.linalg.matrix_rank(learned(3, 12, bodies=False)[0], tol=1e-8)
check("one front teaches only the 21 commutators among its own seven motions, and shifts without a passing body do not suffice", table[3][0] == math.comb(7, 2) and without < 45, f"one front {table[3][0]}, no passing body {without} of 45")


def pair(a, b):
    m = np.outer(a, b) - np.outer(b, a)
    return m[np.triu_indices(len(a), 1)]


e4 = np.eye(4)
base = basis(3)
turn_of = lambda a, b: coordinates(motion(lorentz(a, b), np.zeros(4)), base)
boost = lambda i: turn_of(e4[0], e4[i])
only_two = []
for sign in (1, -1):                                                           # fronts of one flat cut only: along axis 1, both ways
    kk = e4[0] + sign * e4[1]
    only_two += [pair(turn_of(kk, e4[2]), boost(1)), pair(turn_of(kk, e4[3]), boost(1))]
only_two = np.array(only_two)
in_span = lambda v, m: np.linalg.norm(v - m.T @ np.linalg.lstsq(m.T, v, rcond=None)[0]) < 1e-9
check("that two boosts make a rotation already follows from the two fronts of one flat cut", in_span(pair(boost(1), boost(2)), only_two) and not in_span(pair(boost(1), boost(2)), only_two[:2]))

# ---------------------------------------------------------------- 7
print("\n7. From one front to all flat sides")


def tilt_taking(k1, start_ray, end_ray):
    """The tilt along k1 that takes the light ray start_ray to end_ray."""
    return exp(lorentz(k1, end_ray / -(end_ray @ g @ k1) - start_ray / -(start_ray @ g @ k1)))


same_ray = lambda a, b: np.linalg.norm(a / a[0] - b / b[0]) < 1e-7
ok = True
for _ in range(200):
    while True:
        k0, k1, k2, k3 = (ray(direction(3)) for _ in range(4))
        if max(k0 @ g @ k1, k1 @ g @ k2, k0 @ g @ k3) < -0.02:                   # rays that nearly coincide need huge tilts
            break
    g1 = tilt_taking(k1, k0, k2)
    h_ = tilt_taking(k0, k1, k3)
    moved_tilt = h_ @ g1 @ np.linalg.inv(h_)
    ok &= same_ray(g1 @ k1, k1) and same_ray(g1 @ k0, k2) and same_ray(h_ @ k0, k0)
    ok &= same_ray(moved_tilt @ (h_ @ k1), h_ @ k1) and same_ray(moved_tilt @ k0, h_ @ k2)
check("every flat side is reached from the front of the body by a tilt along its own front, and the body moves that tilt along", ok, "200 random flat sides")

# ---------------------------------------------------------------- 8
print("\n8. First order is enough")
wrong = rng.normal(size=(4, 4))
target = exp(0.7 * lorentz(k, e4[2]))


def many_small(n):
    step = np.eye(4) + 0.7 / n * lorentz(k, e4[2]) + (0.7 / n) ** 2 * wrong     # right at first order, wrong at second
    return np.linalg.norm(np.linalg.matrix_power(step, n) - target)


errors = [many_small(n) for n in (100, 1000, 10000)]
check("many small tilts, each right only at first order, make an exact large one", all(abs(a / b - 10) < 1 for a, b in zip(errors, errors[1:])), ", ".join(f"{v:.0e}" for v in errors))
half = exp(math.pi * lorentz(e4[1], e4[2]))
spin = np.array([[0, 1], [-1, 0]])                                             # half a turn for spin one half
check("whether a full turn is one or minus one stays open here", np.allclose(half @ half, np.eye(4)) and np.array_equal(spin @ spin, -np.eye(2)))

# ---------------------------------------------------------------- sideways world
print("\n   The sideways world")
x1, x2, p1, p2, m, lam = sp.symbols("x1 x2 p1 p2 m lam", real=True)
energy = sp.sqrt(p1**2 + p2**2 + m**2)
bracket = lambda a, b: sp.simplify(sum(sp.diff(a, x) * sp.diff(b, p) - sp.diff(a, p) * sp.diff(b, x) for x, p in ((x1, p1), (x2, p2))))
B1, B2, turn = x1 * energy + lam * p2, x2 * energy - lam * p1, x1 * p2 - x2 * p1 + lam * energy
fits = {}
for name, value in (("ordinary", 0), ("sideways", lam)):
    fits[name] = []
    for sign in (1, -1):
        along = (B2 + sign * turn).subs(lam, value)                            # the charge of a tilt on one of the two fronts of B1
        result = bracket(B1.subs(lam, value), along)
        fits[name].append(any(sp.simplify(result - s * along) == 0 for s in (1, -1)))
check("ordinary matter obeys the relation that one front teaches, the sideways world breaks it on a single front", all(fits["ordinary"]) and not any(fits["sideways"]))
check("shifts alone do not see it, although its boosts push matter sideways", all(sp.simplify(bracket(a, b) - bracket(a.subs(lam, 0), b)) == 0 for a in (B1, B2, turn) for b in (p1, p2, energy)) and sp.simplify(sp.diff(B1, p2) - sp.diff(B1, p2).subs(lam, 0)) == lam)

# ---------------------------------------------------------------- bookkeeping
print("\n   Which line uses which premise")
lines = {
    1: ("ten charges, one for each motion of flat space, all zero for the vacuum", [5, 7]),
    2: ("a passing body leaves flat space with a tilt", [7, "room"]),
    3: ("the crossing is a quantum change of the matter alone", [6, 8, "room"]),
    4: ("this change is made by the charge that belongs to the tilt", ["Q", 5, 8, "V1"]),
    5: ("it takes flat sides on its own front to tilted ones", [5, 8, "V1", "parts"]),
    6: ("so the charges on one front fit together, and all fronts together give relativity", [5, "vac"]),
    7: ("every flat side goes where it should", []),
    8: ("group, positive energy and all regions", ["V1", "V3"]),
}
step10 = set().union(*(set(lines[i][1]) for i in range(1, 8)))
for number, (what, needs) in lines.items():
    print(f"      {number}. {what}: {', '.join(map(str, needs)) or 'lines before'}")
check("lines 1 to 7 use exactly what the table lists for step 10, and neither C3 nor step 11", step10 == {"Q", 5, 6, 7, 8, "V1", "vac", "parts", "room"})

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
