"""Seq 91: can the eight premises be true together, in one and the same world?

Candidate: free matter with weak, quantised gravity in flat space, at first order in G.
A  A finite quantum world that obeys Q, N, C1 and C2 exactly (but not V1)
B  V3 next to gravity: what the outside can see of a body
C  V1 next to quantum theory: how much the light cone trembles, and whether the blur of V2 covers it
D  Law 0 next to weak gravity: gravity alone records where a body is, while space stays as flat as we like
E  Condition (w), and what it says about two space dimensions
F  Which conditions exclude each other, and bookkeeping for the two pages
Units: hbar = c = 1 unless SI is mentioned. Tests of single lines in small models.
"""
import itertools
import math

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

rng = np.random.default_rng(91)
checks = []


def check(name, ok, note=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({note})" if note else ""))


# ---------------------------------------------------------------- A
print("A. A finite quantum world with a price of area")
PRIME = 32749


def reduce_mod(m):
    """Row-reduced form modulo PRIME, and the pivot columns."""
    m = np.array(m, dtype=np.int64) % PRIME
    pivots, r = [], 0
    for c in range(m.shape[1]):
        hit = np.flatnonzero(m[r:, c]) if r < len(m) else []
        if len(hit) == 0:
            continue
        m[[r, r + hit[0]]] = m[[r + hit[0], r]]
        m[r] = m[r] * pow(int(m[r, c]), -1, PRIME) % PRIME
        others = np.flatnonzero(m[:, c])
        others = others[others != r]
        m[others] = (m[others] - m[others, c][:, None] * m[r]) % PRIME
        pivots.append(c)
        r += 1
    return m[:r], pivots


def kernel(m, n):
    red, piv = reduce_mod(m)
    free = [c for c in range(n) if c not in piv]
    out = np.zeros((n, len(free)), dtype=np.int64)
    for j, f in enumerate(free):
        out[f, j] = 1
        out[piv, j] = -red[:, f] % PRIME
    return out


class Network:
    """Space as a net. Every place holds a random quantum state of its legs, neighbouring legs are glued. 'glue' lists (place, place, number of legs)."""

    def __init__(self, places, glue, ends):
        self.places, self.glue, self.ends = places, glue, ends                    # ends: {name: [(place, legs)]}
        legs = {p: 0 for p in range(places)}
        slots = []
        for a, b, n in glue:
            slots.append((a, legs[a], b, legs[b], n))
            legs[a] += n
            legs[b] += n
        outer = {}
        for name, items in ends.items():
            outer[name] = []
            for p, n in items:
                outer[name].append((p, legs[p], n))
                legs[p] += n
        start, blocks, total = {}, {}, 0
        for p in range(places):
            k_p = legs[p] // 2
            blocks[p] = rng.integers(0, PRIME, (legs[p], k_p))
            start[p] = total
            total += k_p
        full = lambda p, at, n: np.hstack([np.zeros((n, start[p]), dtype=np.int64), blocks[p][at:at + n], np.zeros((n, total - start[p] - blocks[p].shape[1]), dtype=np.int64)])
        rule = np.vstack([full(a, i, n) - full(b, j, n) for a, i, b, j, n in slots])
        free = kernel(rule, total)
        assert not (rule @ free % PRIME).any()
        self.legs = {name: np.vstack([full(p, at, n) for p, at, n in items]) @ free % PRIME for name, items in outer.items()}

    def entropy(self, side):
        """True von Neumann entropy of some ends, in units of ln PRIME."""
        rank = lambda names: len(reduce_mod(np.vstack([self.legs[n] for n in names]))[1]) if names else 0
        rest = [n for n in self.ends if n not in side]
        return rank(list(side)) + rank(rest) - rank(list(self.ends))

    def cheapest(self, side):
        """Smallest number of glued legs cut by any surface that encloses these ends. Islands are allowed."""
        s, t = self.places, self.places + 1
        cap = np.zeros((self.places + 2, self.places + 2), dtype=np.int32)
        for a, b, n in self.glue:
            cap[a, b] += n
            cap[b, a] += n
        for name, items in self.ends.items():
            for p, n in items:
                node = s if name in side else t
                cap[node, p] += n
                cap[p, node] += n
        return maximum_flow(csr_matrix(cap), s, t).flow_value


W = 4
at = lambda i, j: W * i + j
square = [(at(i, j), at(i + di, j + dj), 2) for i in range(W) for j in range(W) for di, dj in ((0, 1), (1, 0)) if i + di < W and j + dj < W]
edge = [(i, j) for i in range(W) for j in range(W) if i in (0, W - 1) or j in (0, W - 1)]
agree, tried = 0, 0
for _ in range(6):
    world = Network(W * W, square, {f"e{q}": [(at(*p), 2)] for q, p in enumerate(edge)})
    for _ in range(12):
        side = [n for n in world.ends if rng.random() < 0.5]
        tried += 1
        agree += world.entropy(side) == world.cheapest(side)
check("the entropy of any side is the price of the cheapest surface that encloses it, exactly", agree == tried, f"{agree} of {tried} random sides")
page = []
for quanta in range(0, 14, 2):
    inside = [at(1, 1), at(1, 2), at(2, 1), at(2, 2)]
    radiation = [(p, quanta // 2) for p in inside] if quanta else []
    ring = {f"e{q}": [(at(*p), 2)] for q, p in enumerate(edge)}
    world = Network(W * W, square, {**ring, "far": radiation}) if quanta else None
    page.append((world.entropy(["far"]), world.cheapest(["far"]), 2 * quanta) if quanta else (0, 0, 0))
check("radiation that has left: its full entropy first grows, then stops at the area of an island. So C2 fits quantum theory", all(a == b for a, b, c in page) and page[2][0] == page[2][2] and page[-1][0] < page[-1][2] and page[-1][0] == page[-2][0], "full entropy " + ", ".join(str(a) for a, b, c in page) + "; without the island " + ", ".join(str(c) for a, b, c in page))

# ---------------------------------------------------------------- B
print("\nB. What the outside sees of a body")
GRID = 4001
x = np.linspace(-10, 10, GRID)
step = x[1] - x[0]
bump = lambda c, w=0.7: np.where(np.abs(x - c) < w, np.cos(np.pi * (x - c) / (2 * w)) ** 4, 0) / (0.75 * w)


def hidden(rho):
    """Try to hide a change of matter: solve sigma'' = rho with sigma = 0 on the left. Returns what is left on the right. (The weak-field law asks for a field with d_i d_j sigma_ij = rho.)"""
    sigma = np.cumsum(np.cumsum(rho)) * step**2
    return np.abs(sigma[x > 6]).max(), sigma


split = (bump(-2) + bump(2)) / 2 - bump(0)
moved = bump(1) - bump(0)
heavier = 0.1 * bump(0)
check("one lump or two half lumps, same energy and same centre of mass: outside, the field can be made exactly the same", hidden(split)[0] < 1e-10 and hidden(split)[1].max() > 0.5)
check("a change of the total energy cannot be hidden", hidden(heavier)[0] > 0.1)
check("a shift of the centre of mass cannot be hidden either, although energy, momentum and spin stay the same. V3 has to name it", hidden(moved)[0] > 0.5 and abs(moved.sum() * step) < 1e-12)
dims = 6
vac = np.zeros(dims)
vac[0] = 1
h = np.diag(np.arange(dims, dtype=float))
other = rng.normal(size=dims)
slopes = [((vac + e * other) @ h @ (vac + e * other)) / ((vac + e * other) @ (vac + e * other)) / e for e in (1e-2, 1e-3, 1e-4)]
check("a small change of empty space carries no energy at first order. So step 5, which uses only such changes, is not touched", slopes[0] > 9 * slopes[1] > 80 * slopes[2])

# ---------------------------------------------------------------- C
print("\nC. How much the light cone trembles")


def tremble(X):
    """<(change of light travel distance)^2> in Planck units for a path of X blur widths: all gravity waves in the vacuum, half a quantum each."""
    def far(s):                                                                   # the same integral in closed form, for large s: 4/3 minus a small wave
        u = lambda t: (2 - t / s) ** 2 * math.sin(t) - 2 / s * (2 - t / s) * math.cos(t) - 2 / s**2 * math.sin(t)
        return 4 / 3 - (u(2 * s) - u(0)) / (2 * s)
    near = lambda s: quad(lambda m: (1 + m) ** 2 * math.sin(s * (1 - m) / 2) ** 2, -1, 1, limit=200)[0]
    assert abs(near(30.0) - far(30.0)) < 1e-9
    inner = lambda s: near(s) if s < 40 else far(s)
    return 2 / math.pi * quad(lambda q: inner(math.exp(q)), math.log(1e-3), math.log(X), limit=600)[0]


grow = [(tremble(10.0**b) - tremble(10.0**a)) / ((b - a) * math.log(10)) for a, b in ((2, 3), (3, 4))]
LAW = 8 / (3 * math.pi)
check("the tremble squared grows only with the logarithm of the distance", all(abs(g / LAW - 1) < 0.01 for g in grow), f"{grow[1]:.4f} Planck lengths squared per e-fold, 8/(3 pi) = {LAW:.4f}")
PLANCK = 1.616e-35
need = lambda length: brentq(lambda e: e**2 - LAW * math.log(length / PLANCK / e), 1.5, 1e3)
blur = {name: need(length) for name, length in (("1 metre", 1.0), ("visible universe", 4.4e26))}
check("so a blur of about eleven Planck lengths hides it, even for light that crosses the visible universe", 10 < blur["visible universe"] < 12 and blur["1 metre"] < blur["visible universe"], ", ".join(f"{k}: {v:.1f}" for k, v in blur.items()))
check("there is a wide window for the blur: above this, and far below everything measured", 1e-19 / (blur["visible universe"] * PLANCK) > 1e14, f"a factor of {1e-19 / (blur['visible universe'] * PLANCK):.0e} up to the smallest distances tested")

# ---------------------------------------------------------------- D
print("\nD. Law 0 next to weak gravity")
G, HBAR, C = 6.674e-11, 1.0546e-34, 2.998e8
PLANCK_MASS = math.sqrt(HBAR * C / G)


def situation(mass, size, apart, passing, speed, g=G):
    """A body in two places at once, and an equal body that flies past. Returns how far the witness is kicked in units of its own blur, and how much space deviates from flat."""
    width = passing / 3
    kick = 2 * g * mass**2 * apart / (passing**2 * speed)                         # difference between the two places
    return kick * width / HBAR * 2, g * mass / (size * C**2)


marks, curved = situation(1e-12, 1e-5, 3e-5, 1e-4, 1e-3)
check("a body of a nanogram in two places: one slow witness of the same kind sees by gravity alone where it is", marks > 100, f"{marks:.0f} times its own blur")
check("and space deviates from flat by less than one part in 10^33", curved < 1e-33, f"{curved:.0e}")
series = [situation(1e-12 * f**-0.5, 1e-5, 3e-5, 1e-4, 1e-3, G * f) for f in (1, 1e-4, 1e-8)]
check("make gravity weaker and the body heavier, with G M^2 fixed: the record stays as clear, and space gets as flat as we like", max(m for m, _ in series) / min(m for m, _ in series) < 1 + 1e-9 and all(abs(b[1] / a[1] - 1e-2) < 1e-9 for a, b in zip(series, series[1:])))


def overlap(shift_in_blurs):
    """How alike the two final states of the witness are."""
    p = np.linspace(-40, 40, 8001)
    a = np.exp(-(p**2) / 4)
    b = np.exp(-((p - shift_in_blurs) ** 2) / 4)
    return (a @ b) / (a @ a)


check("a kick of ten blurs is a clear record, a kick of a tenth is none", overlap(10) < 1e-5 and overlap(0.1) > 0.998)
cones = lambda mass, ratio: 2 * mass / PLANCK_MASS * ratio                       # difference of light travel distance in Planck lengths
heavy = brentq(lambda m: cones(m, 0.3) - blur["1 metre"], 1e-12, 1)
check("two places mean two light cones. They differ by more than the blur only for bodies so heavy that gravity records them at once", situation(heavy, 1e-3, 3e-3, 1e-2, 1.0)[0] > 1e6, f"above {heavy * 1e9:.0f} micrograms: {situation(heavy, 1e-3, 3e-3, 1e-2, 1.0)[0]:.0e} blurs for a witness at 1 m/s")

# ---------------------------------------------------------------- E
print("\nE. Condition (w), and two space dimensions")


def area_slope(dim, D, masses=((1.0, 0.0),), h=1e-3):
    """How the area of a flat cut at distance D changes with D, per G. Weak field of bodies at places on the axis."""
    pull = (lambda a, r: a / (a * a + r * r) ** 1.5) if dim == 3 else (lambda a, r: a / (a * a + r * r))
    total = 0
    for m, place in masses:
        a = D - place
        if dim == 3:
            total -= m * 2 * quad(lambda r: 2 * math.pi * r * pull(a, r), 0, np.inf)[0]
        else:
            total -= m * 4 * 2 * quad(lambda r: pull(a, r), 0, np.inf)[0]
    return total


body = {d: [area_slope(d, D) for D in (5.0, 50.0)] for d in (2, 3)}
check("a body with energy: the area of a far flat cut changes in proportion to the distance, in two dimensions and in three", all(abs(s / (-4 * math.pi) - 1) < 1e-6 for d in body for s in body[d]), "-4 pi G M per unit of distance in both")
quiet = ((1.0, -1.0), (-2.0, 0.0), (1.0, 1.0))
check("a small change of empty space, without energy: the area far away changes at most by a constant, in two dimensions and in three", all(abs(area_slope(d, D, quiet)) < 1e-6 for d in (2, 3) for D in (5.0, 50.0)))
def rays(dim, b):
    """Angle by which a body bends two light rays together that pass on either side at distance b, per G M."""
    pull = (lambda z: b / (z * z + b * b) ** 1.5) if dim == 3 else (lambda z: b / (z * z + b * b))
    return 2 * {3: 2, 2: 4}[dim] * quad(pull, -np.inf, np.inf)[0]


check("so (w) does not exclude two dimensions. The real difference: in two, two light rays on either side of a body are bent together by the same angle at any distance", abs(rays(3, 7.0) - 8 / 7) < 1e-6 and all(abs(rays(2, b) - 8 * math.pi) < 1e-6 for b in (1.0, 7.0, 50.0)), "8 pi G M against 8 G M / distance")

# ---------------------------------------------------------------- F
print("\nF. Conditions that exclude each other, and bookkeeping")
premises = ["Q", "L0", "N", "C1", "C2", "V1", "V2", "V3"]
conditions = list("wrmvkpacuehtfsg")
steps = {
    1: ["Q", "N"], 2: ["L0", "N"], 3: ["Q", "L0", "N"], 4: ["V1", "V3"], 5: ["Q", "C1", "C2", "V1", "V2", "V3", "w", "v", "r", "t", "f"],
    6: ["Q", 5, "V1", "v", "r", "m"], 7: ["Q", 5, 6, "V1", "v"], 8: ["Q", 5, "V1", "v", "r", "m"], 9: [11, "C1", "V1", "V3", "v", "p", "k"], 10: ["Q", 5, 6, 7, 8, "V1", "v", "k", "r"],
    11: [10, "V1", "V3"], 12: [7, "g"], 13: [11, 12, "C1", "V1", "V3", "v", "p", "k"], 14: ["L0", "N", 7, "e", "h", "s"], 15: [6, 7], 16: ["C1", 5, 7, 11],
    17: ["C1", "C2", 7, "u"], 18: ["N", "C2", "V3"], 19: ["L0", "C2", "c"], 20: [9, 13, "a"]}


def roots(n, seen=()):
    if n in seen:
        raise ValueError(f"circular: {seen + (n,)}")
    return {n} if n not in steps else set().union(*(roots(q, seen + (n,)) for q in steps[n]))


rest = {n: roots(n) for n in steps}
check("not circular, nothing idle", set().union(*rest.values()) == set(premises) | set(conditions))
clash = [("c", "r")]                                                             # a closed world has no unlimited room
check("a closed world and unlimited room exclude each other, but no step uses both", all(not {a, b} <= rest[n] for a, b in clash for n in steps) and {"c", "r"} <= set().union(*rest.values()))
candidate = set("wrmvkptfhg")                                                    # hold in the candidate world
whole = {"e": "history of the whole world", "s": "history of the whole world", "c": "closed world", "u": "black holes", "a": "comparison with a neighbouring world"}
inside = [n for n in steps if rest[n] <= set(premises) | candidate and n != 18]   # step 18 speaks of black holes, which the candidate does not contain
check("the candidate world satisfies everything that 15 of the 20 steps use", len(inside) == 15 and not candidate & set(whole) and candidate | set(whole) == set(conditions), "not covered: " + ", ".join(f"{n} ({', '.join(sorted(rest[n] - set(premises) - candidate))})" for n in steps if n not in inside and n != 18) + ", 18 (black holes)")
for p in premises:
    ns = [n for n in steps if p in rest[n]]
    print(f"      without {p:2s}: {len(ns):2d} of {len(steps)} fall: {', '.join(map(str, ns))}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
