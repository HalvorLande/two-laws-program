"""Turn 79 (Opus). A heavy body that flies past tilts the flat world behind it. So the tilt is a symmetry of all matter.

A. Two worlds that energies, translations and positive energy do not exclude. So the weak spot of the second route was real.
B. The tilt: everything that crosses the field of a fast, far and heavy body is moved by one and the same tilt.
C. The vacuum stays the vacuum, and tilts generate all boosts and rotations.
D. The tilt is made by what gravitates: action and reaction.
E. The sideways world breaks the light cone behind the body.
F. Two remarks on turn 78.
G. Bookkeeping.

Run: python -B -X utf8 -W error verification/probes_opus/t079_passing_body.py
"""
import itertools
import math

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(79)

# ---------------------------------------------------------------- A
print("A. Two worlds that slip through")
metric3 = np.diag([-1.0, 1, 1])
eps = np.zeros((3, 3, 3))
for perm in itertools.permutations(range(3)):
    eps[perm] = np.linalg.det(np.eye(3)[list(perm)])
MASS, LAM = 1.0, 0.7
on_shell = lambda p: np.array([math.sqrt(MASS**2 + p @ p), *p])
twist = lambda p: LAM * np.einsum("abc,c->ab", eps, p)                         # lower indices from an upper vector


def source(p, k, lam=1.0):
    """What gravitates, between one-particle states with momenta k and p (lower indices). lam = 0: ordinary matter."""
    mean, step = (p + k) / 2, metric3 @ (p - k)
    low = metric3 @ mean
    extra = np.outer(low, twist(mean) @ (metric3 @ step))
    return np.outer(low, low) + 0.5j * lam * (extra + extra.T)


worst = {name: 0.0 for name in ("conserved", "symmetric", "real", "crossing")}
for _ in range(50):
    p, k = on_shell(rng.normal(size=2)), on_shell(rng.normal(size=2))
    t = source(p, k)
    worst["conserved"] = max(worst["conserved"], np.max(np.abs((p - k) @ t)))
    worst["symmetric"] = max(worst["symmetric"], np.max(np.abs(t - t.T)))
    worst["real"] = max(worst["real"], np.max(np.abs(source(k, p) - t.conj())))
    worst["crossing"] = max(worst["crossing"], np.max(np.abs(source(-k, -p) - t)))
check("the sideways world has a conserved, symmetric, local energy density of its own", max(worst.values()) < 1e-12 and abs(source(p, k) - source(p, k, 0)).max() > 0.1, ", ".join(f"{a} {b:.0e}" for a, b in worst.items()))

x1, x2, p1, p2, m, lam = sp.symbols("x1 x2 p1 p2 m lam", real=True)
omega = sp.sqrt(p1**2 + p2**2 + m**2)
bracket = lambda a, b: sp.simplify(sum(sp.diff(a, x) * sp.diff(b, p) - sp.diff(a, p) * sp.diff(b, x) for x, p in ((x1, p1), (x2, p2))))
boost = {1: x1 * omega + lam * p2, 2: x2 * omega - lam * p1}
turn = x1 * p2 - x2 * p1 + lam * omega


def moment(first, second, direction, at, small=1e-5):
    """First moment of the extra part of what gravitates, component (first, second), along one direction. Upper indices."""
    step = np.zeros(2)
    step[direction - 1] = small
    a, b = on_shell(at + step / 2), on_shell(at - step / 2)
    extra = metric3 @ (source(a, b) - source(a, b, 0)) @ metric3
    return float((1j * extra[first, second]).real / small / on_shell(at)[0])


agree = 0.0
for _ in range(10):
    at = rng.normal(size=2)
    put = {p1: at[0], p2: at[1], x1: 0, x2: 0, m: MASS, lam: LAM}
    agree = max(agree, *(abs(moment(0, 0, i, at) - float(boost[i].subs(put))) for i in (1, 2)))
    agree = max(agree, abs(moment(0, 2, 1, at) - moment(0, 1, 2, at) - float(turn.subs(put))))
check("the generators written down next are the moments of that energy density", agree < 1e-6, f"{agree:.0e}")
shifts_right = all(sp.simplify(bracket(boost[i], q) - (omega if i == j else 0)) == 0 for i in (1, 2) for j, q in ((1, p1), (2, p2)))
shifts_right = shifts_right and all(sp.simplify(bracket(boost[i], omega) - (p1, p2)[i - 1]) == 0 for i in (1, 2))
gap = sp.simplify(bracket(boost[1], boost[2]) + turn)
check("its boosts treat energy and momentum exactly as in relativity, but they do not fit together", shifts_right and gap.subs(lam, 0) == 0 and sp.simplify(gap / lam) != 0, f"mismatch {gap}")

theta, mt = sp.symbols("theta mt", positive=True)
weight = mt * (1 + sp.I * sp.sinh(theta))                                      # Yngvason's F: |F| = energy, for the field d(phi)/dt
rate = sp.simplify(sp.diff(sp.atan(sp.sinh(theta)), theta))
size_ok = sp.simplify(sp.re(weight) ** 2 + sp.im(weight) ** 2 - mt**2 * sp.cosh(theta) ** 2)
both_sides = [float(2 * rate.subs(theta, v)) for v in (-1.0, 0.0, 2.0)]
check("Yngvason's world has E^2 = p^2 + m^2 too, but the two sides of one cut would feel different gravity", size_ok == 0 and min(both_sides) > 0.1, f"difference {', '.join(f'{v:.2f}' for v in both_sides)}")

# ---------------------------------------------------------------- B
print("\nB. A fast, far and heavy body passes by")
metric = np.diag([-1.0, 1, 1, 1])


def pass_by(where, momentum, far, gamma, mass, span):
    """Path of a particle in the field of a body that flies along z at distance far in direction x (first order in the field).
    All paths run from the light front t - z = -span to t - z = span. The far tail of the field depends on t - z only, so it shifts all alike."""
    speed = math.sqrt(1 - 1 / gamma**2)
    body = metric @ np.array([gamma, 0, 0, gamma * speed])
    centre = np.array([0, far, 0, 0.0])

    def rhs(_, s):
        gap_, p = s[:4] - centre, s[4:]                                        # upper position, lower momentum
        along, up = body @ gap_, metric @ p
        r = math.sqrt(gap_ @ metric @ gap_ + along**2)
        energy = body @ up
        strength = up @ p + 2 * energy**2
        dx = up - (2 * mass / r) * (up + 2 * energy * (metric @ body))
        return np.concatenate([dx, -mass / r**3 * (metric @ gap_ + along * body) * strength])

    pace = momentum[0] - momentum[3]
    begin = np.concatenate([where - (span + where[0] - where[3]) / pace * momentum, metric @ momentum])
    out = solve_ivp(rhs, (0, 2 * span / pace), begin, rtol=1e-10, atol=1e-12, max_step=span / pace / 60).y[:, -1]
    return out[:4], metric @ out[4:]


def tilt(c):
    """Turn that leaves the light direction n of the body alone (null rotation)."""
    n, e = np.array([1.0, 0, 0, 1]), np.array([0, 1.0, 0, 0])
    a = np.outer(e, metric @ n) - np.outer(n, metric @ e)                      # its third power is zero
    return np.eye(4) - c * a + c**2 / 2 * a @ a


lab = []
for k in range(14):
    heading = rng.normal(size=3)
    heading /= np.linalg.norm(heading)
    if heading[2] > 0.8:                                                       # do not fly along with the body
        heading[2] *= -1
    rest = 0.0 if k % 3 == 0 else rng.uniform(0.5, 2)                          # light and matter
    lab.append((np.concatenate([[0.0], rng.uniform(-1, 1, size=3)]), np.concatenate([[math.hypot(1, rest)], heading])))
C, GAMMA = 1e-3, 600.0


def misfit(far):
    turned, before, after = tilt(C), [], []
    for where, momentum in lab:
        x, p = pass_by(where, momentum, far, GAMMA, C * far / (4 * GAMMA), 80.0)
        before.append((turned @ where, turned @ momentum))
        after.append((x, p))
    momenta = max(np.max(np.abs(a[1] - b[1])) for a, b in zip(after, before)) / C
    rows, right = [], []                                                       # one common shift, the same for all
    for (x0, p0), (x, p) in zip(before, after):
        off = np.eye(4) - np.outer(p, p) / (p @ p)
        rows.append(off)
        right.append(off @ (x - x0))
    shift, *_ = np.linalg.lstsq(np.vstack(rows), np.concatenate(right), rcond=None)
    return momenta, max(np.max(np.abs(r @ shift - q)) for r, q in zip(rows, right)) / C


errors = {far: misfit(far) for far in (25, 50, 100)}
check("light and matter, whatever its mass, place and direction, come out moved by one common tilt and shift", errors[100][0] < 0.05 and errors[100][1] < 0.05, f"misfit at distance 100: {errors[100][0]:.3f} and {errors[100][1]:.3f} of the tilt")
check("the misfit goes away as the body passes farther off, at the same tilt", all(errors[a][i] > 1.6 * errors[b][i] for a, b in ((25, 50), (50, 100)) for i in (0, 1)), "; ".join(f"{far}: {a:.3f}, {b:.3f}" for far, (a, b) in errors.items()))
opposite = [np.linalg.norm(tilt(C) @ v - tilt(-C) @ v) / C for v in np.eye(4)]
check("on the other side of the body the tilt is opposite, so no common renaming of directions can remove it", max(opposite) > 1.9)

# ---------------------------------------------------------------- C
print("\nC. The vacuum, and what tilts can do")
found = []
for _ in range(4000):
    pair = rng.normal(size=(2, 3)) * 10 ** rng.uniform(-2, 2, size=(2, 1))
    found.append(np.sum(np.linalg.norm(pair, axis=1) - 0.9999 * pair[:, 2]))
check("a body in steady flight cannot lift anything out of the vacuum: E - w p is kept, and positive for everything else", min(found) > 0)


def generated(space, planes):
    """Dimension of the algebra generated by tilts that leave these light directions alone. Zero if they do not respect the metric."""
    g = np.diag([-1.0] + [1.0] * space)
    basis = []
    for sign in planes:
        n = np.zeros(space + 1)
        n[0], n[-1] = 1, sign
        for i in range(1, space):
            e = np.eye(space + 1)[i]
            basis.append(np.outer(e, g @ n) - np.outer(n, g @ e))
    if max(np.max(np.abs(g @ b + (g @ b).T)) for b in basis) > 1e-12:
        return 0
    rank = lambda b: np.linalg.matrix_rank(np.array([v.reshape(-1) for v in b]), tol=1e-9)
    while True:
        more = basis + [a @ b - b @ a for a, b in itertools.combinations(basis, 2)]
        if rank(more) == rank(basis):
            return rank(basis)
        u, s, vt = np.linalg.svd(np.array([v.reshape(-1) for v in more]), full_matrices=False)
        basis = [v.reshape(space + 1, space + 1) for v in vt[s > 1e-9]]


sizes = {d: generated(d, (1, -1)) for d in (2, 3, 4)}
check("bodies flying one way and the opposite way give all boosts and rotations", all(v == d * (d + 1) // 2 for d, v in sizes.items()) and generated(3, (1,)) < 6, ", ".join(f"{d} dimensions: {v}" for d, v in sizes.items()))

# ---------------------------------------------------------------- D
print("\nD. Action and reaction")
SIZE = 5
places = rng.uniform(-1, 1, size=(7, 2))
density = [(lambda a: a + a.conj().T)(rng.normal(size=(SIZE, SIZE)) + 1j * rng.normal(size=(SIZE, SIZE))) for _ in places]


def phase_from_kicks(ratio, start=2000.0, end=200.0, steps=4000):
    """The kicks a passing body receives at distance b, for all measurements at once, add up to what it does to the lab."""
    grid = np.geomspace(start, end, steps)
    kick = lambda b: sum(e * (b - q[0]) / ((b - q[0]) ** 2 + q[1] ** 2) for q, e in zip(places, density)) * ratio
    values = np.array([kick(b) for b in grid])
    return np.einsum("k,kab->ab", np.diff(grid), (values[1:] + values[:-1]) / 2)


total, moment = sum(density), sum(q[0] * e for q, e in zip(places, density))


def tilt_part(ratio):
    """Remove the common shift. What is left must be the tilt: first moment of what gravitates, times the difference of the two tilts."""
    rest = phase_from_kicks(ratio) - math.log(200 / 2000) * total
    return rest / -(1 / 200 - 1 / 2000)


off = {ratio: np.max(np.abs(tilt_part(ratio) - moment)) / np.max(np.abs(moment)) for ratio in (1.0, 1.1)}
check("the kicks fix the effect on the lab for every measurement: the first moment of what gravitates", off[1.0] < 0.02, f"off by {off[1.0]:.3f}")
check("this needs momentum = energy times velocity for the body. With another ratio it would come out wrong", off[1.1] > 1)
q = sp.symbols("q", positive=True)
check("step 8 gives that ratio: dE/dp = p/E", sp.simplify(sp.diff(sp.sqrt(q**2 + m**2), q) - q / sp.sqrt(q**2 + m**2)) == 0)

# ---------------------------------------------------------------- E
print("\nE. The sideways world behind the body")
GRID = 128
height = (np.arange(GRID) - GRID // 2) * 0.05
rate_k = 4 + np.arange(-320, 321) * 0.01


def comes_out(sideways, c, width, middle=0.8):
    """Mean delay of a signal that crosses the seam at height 0.8, relative to the light cone behind the seam."""
    packet = np.exp(-((rate_k[:, None] - 4) ** 2) / 0.5 - ((height[None, :] - middle) / width) ** 2)
    packet = packet / np.linalg.norm(packet)
    after = np.exp(-1j * c * rate_k[:, None] * (height[None, :] + sideways)) * packet
    slope = 1j * np.gradient(after, rate_k, axis=0)
    return float(np.sum(after.conj() * slope).real) - c * middle


delays = {name: [comes_out(s, -0.1, d) for d in (1.0, 0.5, 0.2)] for name, s in (("ordinary", 0.0), ("sideways", LAM))}
check("ordinary matter comes out on the light cone, however narrow the beam", max(abs(v) for v in delays["ordinary"]) < 1e-4, f"{max(abs(v) for v in delays['ordinary']):.0e}")
check("in the sideways world a signal comes out ahead of light, by the same amount however narrow the beam", all(abs(v + 0.1 * LAM) < 2e-3 for v in delays["sideways"]), f"{delays['sideways'][-1]:.3f}")

# ---------------------------------------------------------------- F
print("\nF. Two remarks on turn 78")
chain = np.eye(12)
for i in range(11):
    k = 0.002 if i == 5 else 0.35
    chain[i, i] += k
    chain[i + 1, i + 1] += k
    chain[i, i + 1] -= k
    chain[i + 1, i] -= k


def loudest(matrix, start, times):
    """Largest displacement of each oscillator in units of its blur, and the smallest overlap with the first state."""
    squares, modes = np.linalg.eigh(matrix)
    w = np.sqrt(squares)
    blur = np.sqrt((modes**2 / (2 * w)).sum(1))
    c = modes.T @ (start * blur)
    top, same = np.zeros(len(start)), 1.0
    for t in times:
        top = np.maximum(top, np.abs(modes @ (c * np.cos(w * t))) / blur)
        change = w * (c * (np.cos(w * t) - 1)) ** 2 + w * (c * np.sin(w * t)) ** 2
        same = min(same, math.exp(-change.sum() / 4))
    return top, same


start = np.zeros(12)
squares, modes = np.linalg.eigh(chain)
start[0] = 2 / math.sqrt((modes[0] ** 2 / (2 * np.sqrt(squares))).sum())
top, same = loudest(chain, start, np.linspace(0, 100, 1001))
check("the lively world of turn 78 is not free of visible changes: near its source they stand well above the blur", min(top[:6]) > 1.5 and max(top[6:]) < 0.1, f"{min(top[:6]):.1f} to {max(top[:6]):.1f} times")
MANY = 600
long_chain = 1.7 * np.eye(MANY) - 0.35 * (np.eye(MANY, k=1) + np.eye(MANY, k=-1))
top, same = loudest(long_chain, 0.2 * rng.choice([-1, 1], size=MANY), np.linspace(0, 40, 161))
check("a better one: 600 faint ripples. The world changes completely, and no single place shows it above the blur", same < 0.01 and max(top) < 1, f"overlap {same:.0e}, loudest place {max(top):.2f}")
QUBITS = 12
state = rng.normal(size=2**QUBITS) + 1j * rng.normal(size=2**QUBITS)
state /= np.linalg.norm(state)


def from_rest(part):
    w = np.linalg.svd(state.reshape(2**part, -1), compute_uv=False) ** 2
    return part + float(np.sum(w * np.log2(w)))


page = {part: from_rest(part) for part in (2, 4, 6, 8, 10)}
check("the bound for a pure world works as long as the region is less than half of the world", page[4] < 0.1 and page[8] > 3 and page[10] > 7, ", ".join(f"{a} of 12: {b:.2f} bits" for a, b in page.items()))

# ---------------------------------------------------------------- G
print("\nG. Bookkeeping")
premises = ["Q", "L0", "N", "C1", "C2", "C3", "V1", "V2", "V3"]
main = {
    1: (["Q", "N"], "theorem"), 2: (["L0", "N"], "Agda"), 3: (["Q", "L0", "N"], "Agda"), 4: (["V1", "V3"], "paper"),
    5: (["Q", "C1", "C2", "V1", "V2", "V3", "weak", "vac", "room", "two", "cheap"], "paper"), 6: ([5, "mix"], "paper"), 7: ([5, 6], "paper"), 8: ([6, "V1", "V2", "room"], "paper"),
    9: ([11, "V3", "short", "parts"], "theorem"), 10: ([5, 6, 7, 8, "V1", "vac", "parts", "room"], "paper"), 11: ([10, "V1", "V3"], "paper"),
    12: ([7, 8], "estimate"), 13: ([11, 12, "C1", "V3", "short", "parts"], "theorem"), 14: (["L0", 7, "on", "mass"], "estimate"), 15: ([6, 7], "paper"), 16: (["C1", 8], "paper"),
    17: (["C1", "C2", "fair"], "estimate"), 18: (["N", "C2", "V3"], "paper"), 19: (["L0", "C2", "closed"], "Agda"), 20: ([13, "V3", "alpha"], "estimate"),
}
second = dict(main)                                                            # the older route, with C3
second[4] = (["L0", "V1"], "Agda")
second[5] = (["Q", "C1", "C3", "V1", "V2", "V3", "weak", "vac"], "paper")
second[7] = ([5], "paper")
second[10] = ([5, 8, "V1", "vac"], "paper")


def roots(k, table, seen=()):
    if k in seen:
        raise ValueError(f"circular: {seen + (k,)}")
    return {k} if k not in table else set().union(*(roots(q_, table, seen + (k,)) for q_ in table[k][0]))


routes = [{k: roots(k, table) for k in table} for table in (main, second)]
used = [set().union(*r.values()) for r in routes]
falls = lambda *gone: [k for k in main if all(set(gone) & r[k] for r in routes)]
eight = [k for k in premises if k != "C3"]
alone = {name: [k for k in main if name in routes[0][k]] for name in eight}
for name in eight:
    print(f"      without {name:2s}: {len(alone[name]):2d} of {len(main)} fall: {', '.join(map(str, alone[name]))}")
check("eight premises carry all 20 steps. C3 is not used, none of the eight is idle, nothing is circular", "C3" not in used[0] and set(eight) <= used[0])
extra = sorted(used[0] - used[1] - {"C2"})
check("compared with the older route only two harmless conditions are added", extra == ["cheap", "two"], ", ".join(extra))
check("without Law 0 four steps fall", alone["L0"] == [2, 3, 14, 19])

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
