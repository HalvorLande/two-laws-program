"""Sprint 3, turn 19. One geometry that carries the edges of all rooms at once.

Part 1  Something has to give: areas, clocks or empty space. An exact geometry exists, but not with empty space in it.
Part 2  A ring with four places and endlessly many rooms. The error counts the variables of the geometry, not the rooms.
Part 3  The world with three dimensions: one variable for each pattern of the energy density carries all rooms of one moment.

Run:  python -B -X utf8 -W error s3_t019_one_geometry.py [seed]
"""
import sys
from pathlib import Path

import numpy as np
from scipy.linalg import expm

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 49
rng = np.random.default_rng(SEED)
results = []
pi, norm = np.pi, np.linalg.norm


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


few = lambda xs: ", ".join(f"{x:.1e}" for x in xs)
dag = lambda m: m.conj().T
com = lambda x, y: x @ y - y @ x

print("--- 1. Something has to give")
sea = np.array([[.5, .3, 0, -.4], [.3, .5, .4, 0], [0, .4, .5, .3], [-.4, 0, .3, .5]])


def site(i):
    out = np.eye(1)
    for k in range(4):
        out = np.kron(out, np.array([[0, 1], [0, 0]]) if k == i else np.diag([1, -1]) if k < i else np.eye(2))
    return out


a = [site(i) for i in range(4)]
make = lambda v: sum(v[i] * a[i].T for i in range(4))                  # puts a quantum into the wave v
many = lambda k: sum(k[i, j] * a[i].T @ a[j] for i in range(4) for j in range(4))
full, void = np.linalg.eigh(sea)[1][:, 2:].astype(complex), np.linalg.eigh(sea)[1][:, :2].astype(complex)


def fill(u):
    """The empty state after every wave has been moved by u."""
    out = np.eye(16)[0].astype(complex)
    for v in (u @ full).T:
        out = make(v) @ out
    return out


def pair(i, j):
    """Room of two places: its cheap wave, its dear wave, and what it costs, in steps."""
    e, s = np.eye(4), np.sign(sea[i, j])
    low, high = (e[i] + s * e[j]) / 2 ** .5, (e[i] - s * e[j]) / 2 ** .5
    return low, high, np.outer(high, high) - np.outer(low, low)


rooms = [pair(0, 1), pair(1, 2)]
K, M = many(rooms[0][2]), many(rooms[1][2])
empty = fill(np.eye(4))
both = np.eye(16).reshape(-1) / 4                                      # matter and its mirror image, as closely tied as can be
on_matter, on_mirror = lambda m: np.kron(m, np.eye(16)), lambda m: np.kron(np.eye(16), m)
A, B = -K.T, -M.T                                                      # areas that live in the mirror image
exact = max(norm((on_matter(K) + on_mirror(A)) @ both), norm((on_matter(M) + on_mirror(B)) @ both))
check("There is a geometry in which both crossing areas follow their rooms exactly: a mirror image of matter", exact < 1e-12)
swap = norm(on_mirror(com(A, B)) @ both + on_matter(com(K, M)) @ both)
check("There the areas fail to commute, by exactly what the rooms fail to commute, with the opposite sign", swap < 1e-12 and norm(on_mirror(com(A, B)) @ both) > .5, f"size {norm(on_mirror(com(A, B)) @ both):.2f}")
rho = both.reshape(16, 16) @ dag(both.reshape(16, 16))
check("But then matter is not empty space at all. It is as open as it can be: 4 bits, where empty space has none", abs(-np.log2(np.linalg.eigvalsh(rho)).sum() / 16 - 4) < 1e-9)
var = float(np.real(empty.conj() @ K @ K @ empty - (empty.conj() @ K @ empty) ** 2))
check("In empty space the cost of a room is open. So an area that follows it exactly must be tied to matter, and matter cannot be in a state of its own", var > .3, f"spread^2 {var:.2f}")
x = np.linspace(-60, 60, 24001)
bell = lambda D, d: np.exp(-(x - d) ** 2 / (2 * D * D)) / (2 * pi * D * D) ** .5
meet = [(np.sqrt(bell(D, 0) * bell(D, d)).sum() * (x[1] - x[0]), np.exp(-d * d / 8 / D ** 2)) for D in (1, 3) for d in (1, 2)]
check("Two contents that move an area by d can stay in step by at most exp(-d^2/8 spread^2), whatever the geometry is made of", max(abs(u - v) for u, v in meet) < 1e-9)

print("--- 2. Endlessly many rooms in a ring with four places")
turn = lambda v: v @ np.diag([.5, -.5]) @ dag(v)
mix = lambda: np.linalg.qr(rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)))[0]
G = turn(full @ mix()) + turn(void @ mix())
move = lambda t: expm(1j * t * G)
check("There is a move that leaves the empty state alone and takes each room to endlessly many others", norm(com(G, sea)) < 1e-12 and norm(com(G, rooms[0][2])) > .1)


def parts(k):
    """k moved by t is  c + cos(t) x + sin(t) y."""
    f = lambda t: move(t) @ k @ dag(move(t))
    c = (f(0) + f(pi)) / 2
    return [c, f(0) - c, f(pi / 2) - c]


variables = parts(rooms[0][2]) + parts(rooms[1][2])


def viewpoint(kind, t):
    low, high, k = rooms[kind]
    u = move(t)
    r = np.zeros(6)
    r[3 * kind:3 * kind + 3] = 1, np.cos(t), np.sin(t)
    return u @ low, u @ high, u @ k @ dag(u), r


some = [viewpoint(kind, t) for kind in (0, 1) for t in rng.uniform(0, 2 * pi, 5)]
check("Six variables are enough for the cost of every one of these rooms", max(norm(sum(q * v for q, v in zip(r, variables)) - k) for _, _, k, r in some) < 1e-12)
nodes, weights = np.polynomial.hermite.hermgauss(9)


own_part = lambda D: nodes * 2 ** .5 / (2 * D)                          # what is paired with the area of a room, when the area has the spread D


def table(view, states):
    """The room with the reading of its area, as a square root of its table of odds. states: one state for each value of what is paired with the area."""
    return np.concatenate([[w ** .5 * dag(m) @ psi for m in puts(view)] for w, psi in zip(weights / pi ** .5, states)])


def puts(view):
    low, high = make(view[0]), make(view[1])
    none = (np.eye(16) - low @ dag(low)) @ (np.eye(16) - high @ dag(high))
    return [none, low @ none, high @ none, low @ high @ none]


def ideal(view, D):
    """All alternatives alike for each reading of the clock: only this room has an area, and nothing else has touched matter."""
    right = table(view, [fill(expm(1j * q * view[2])) for q in own_part(D)])
    return right @ dag(right)


apart = lambda x, y: abs(np.linalg.eigvalsh(x - y)).sum() / 2


def shared(view, D, draws=0):
    """One geometry with six variables. Each has the spread that gives every area the spread D. The other five directions are summed over."""
    k, r = view[2], view[3]
    side = np.linalg.svd(r[None])[2][1:]                               # the five directions that do not belong to this area
    assert norm(side @ r) < 1e-12 and np.allclose(side @ side.T, np.eye(5))
    sigma = norm(r) / (2 * D)
    points = np.vstack([5 ** .5 * np.eye(5), -5 ** .5 * np.eye(5)])
    if draws:
        points = rng.normal(size=(draws, 5))
        points = np.vstack([points, -points])
    rho = 0
    for g in points:
        p = sigma * sum(q * v for q, v in zip(g @ side, variables))
        t = table(view, [fill(expm(1j * (q * k + p))) for q in own_part(D)])
        rho = rho + t @ dag(t) / len(points)
    return apart(rho, ideal(view, D))


def separate(view, D, others):
    """Every other room has an area with a variable of its own. Exact, for variables that take two values."""
    psi = np.array([fill(expm(1j * q * view[2])) for q in own_part(D)]) * (weights / pi ** .5)[:, None] ** .5
    rho = np.einsum("ax,by->abxy", psi, psi.conj())
    for o in others:
        u = expm(1j / (2 * D) * many(o[2]))
        rho = (u @ rho @ dag(u) + dag(u) @ rho @ u) / 2
    m = np.array([dag(q) for q in puts(view)])
    seen = np.einsum("uix,abxy,viy->aubv", m, rho, m.conj(), optimize=True)
    return apart(seen.reshape(36, 36), ideal(view, D))


D = 8
angles = rng.uniform(0, 2 * pi, 32)
crowd = [viewpoint(n % 2, t) for n, t in enumerate(angles)]
one = np.array([shared(v, D) for v in crowd])
lonely = [viewpoint(n % 2, t) for n, t in enumerate(rng.uniform(0, 2 * pi, 129))]
own = [separate(lonely[0], 16, lonely[1:1 + k]) for k in (2, 8, 32, 128)]
fair = shared(lonely[0], 16)
check("One geometry carries them all. The error is the same for 4 rooms as for 32, and would be for endlessly many", one.max() < 1.6 * one[:4].max() and one.max() < 1.5e-2, few([one[:4].max(), one[:12].max(), one.max()]))
check("With a separate variable for each room the error grows with their number", all(q > 2 * p for p, q in zip(own, own[1:])) and own[3] > 8 * fair, few(own) + f" for 3, 9, 33 and 129 rooms, against {fair:.1e} with one geometry")
less = [shared(crowd[1], D) for D in (4, 8, 16)]
spread = [(weights / pi ** .5 @ own_part(d) ** 2) ** .5 * 2 * d for d in (4, 16)]
drawn = shared(crowd[1], D, draws=300)
check("Ten well chosen moves of the geometry do the same as six hundred drawn at random, and the spread is the one that was asked for", abs(drawn / less[1] - 1) < .25 and np.allclose(spread, 1), f"{drawn:.1e} and {less[1]:.1e}")
check("The error still falls like 1/spread^2", all(3.6 < p / q < 4.4 for p, q in zip(less, less[1:])), few(less))
wrong = variables[1]
variables[1] = variables[2]
check("With the wrong variables it does not work", not max(norm(sum(q * v for q, v in zip(r, variables)) - k) for _, _, k, r in some) < 1e-2)
variables[1] = wrong

print("--- 3. All rooms of one moment, in three dimensions")
text = (Path(__file__).resolve().parent / "s3_t013_one_world.py").read_text(encoding="utf-8")
exec(compile(text[text.index("def couple("):text.index("sizes = [4, 6, 8, 10]")], "turn 13", "exec"))
ripple = lambda n: 0 if n % 2 else 2. if n == 0 else -2 * (-1) ** (n // 2) / (n * n - 1)     # integral of |cos t| cos(nt) from 0 to pi
share = lambda l: (ripple(l) - ripple(l + 2)) / pi                      # |cos t| = sum of share(l) x C(l, t), with C(l, t) = sin((l+1)t)/sin t
wave = lambda l, t: np.where(np.sin(t) > 1e-9, np.sin((l + 1) * t) / np.maximum(np.sin(t), 1e-9), (l + 1) * np.cos(t) ** l)
t = np.linspace(.01, pi - .01, 400)
rest = [abs(abs(np.cos(t)) - sum(share(l) * wave(l, t) for l in range(0, top + 1, 2)))[20:-20].max() for top in (8, 32, 128)]
check("The weight of the energy in the cost of a room is a sum of smooth patterns, |X| = sum of c x pattern", rest[0] > 2.5 * rest[1] > 6 * rest[2] and rest[2] < .02, few(rest))


def energy(w, f):
    """The energy density summed with the weight f(X), X being the distance above the plane of the edge."""
    v, V = np.linalg.eigh(w.X[3])
    F = (V * f(np.clip(v, -1, 1))) @ dag(V)
    return (F * w.e + w.e[:, None] * F) / 2


table3, singles, lows, noise, match = [], [], [], [], []
ls = [4, 6, 8, 10]
for L in ls:
    w = World(L)
    down = np.real(np.diag(w.sea)) < .5                                # waves that are not filled in empty space
    shells = np.unique(np.round(w.e[~down], 6))
    stir = lambda E: (abs(E[down][:, ~down]) ** 2).sum(0)
    if L == 8:
        calm = [norm(com(energy(w, lambda v: wave(l, np.arccos(v))), w.sea)) for l in (0, 1, 2)]
        check("The first two patterns are the energy and the moves of the room. They leave empty space alone, so they cost nothing", max(calm[:2]) < 1e-9 and calm[2] > .1, few(calm))
    P = w.patch([0, 0, 0, 1])
    v, V = np.linalg.eigh(dag(P) @ w.sea @ P)
    v = np.clip(v, 1e-15, 1 - 1e-15)
    true = (P @ V * np.log((1 - v) / v)) @ dag(P @ V)
    whole = 2 * pi * energy(w, lambda v: np.maximum(v, 0))
    lumps = [expm(1j * z * w.N[0]) @ w.lump([0, 0, 0, 1], 3) for z in (0, .8)]
    match.append([float((np.vdot(q, true @ q) / np.vdot(q, whole @ q)).real) for q in lumps])
    B, G = [], []
    pattern = list(range(2, 2 * L + 1, 2))
    for l in pattern:
        s = stir(energy(w, lambda v: wave(l, np.arccos(v)))) * (l + 1) ** 2 / (2 * pi ** 2)      # all patterns with this l together
        B.append([s[abs(w.e[~down] - q) < 1e-4].mean() for q in shells])
        G.append(2 * pi ** 4 * share(l) ** 2)                          # how much they matter for the spread of an area
    B, G = np.array(B), np.array(G)
    area = pi * (8 * L) ** 2
    spread = np.array(pattern) ** 3.
    spread *= area / (G @ spread)                                      # spread^2 of each pattern. The area of every edge then has the spread root(area)
    lost = (B / spread[:, None] / 4).sum(0)
    table3.append(lost.max())
    lows.append(lost[0])
    singles.append(.25 * stir(2 * pi * energy(w, lambda v: abs(v) / 2)).max() / area)
    noise.append(((np.array(pattern) + 1) ** 2 / (2 * pi ** 2) / (4 * spread)).sum() ** .5 * 8 * L)
check("What a room costs, read off from its odds, is 2 pi x that sum of energies, the better the finer the world", all(abs(z - 1) < .025 for z in match[-1]) and all(abs(q[n] - 1) < abs(p[n] - 1) for p, q in zip(match[1:], match[2:]) for n in (0, 1)), "in the middle " + ", ".join(f"{x[0]:.3f}" for x in match) + "; nearer to the edge " + ", ".join(f"{x[1]:.3f}" for x in match))
check("One geometry carries the edges of all rooms of one moment. In each wave less than one part in a thousand is disturbed", max(table3) < 1e-3, few(table3))
slow = [x / np.log(2 * L) for x, L in zip(table3, ls)]
check("It grows only like the logarithm of the size of the world, at a fixed ratio of finest wave to Planck length", max(slow) < 1.25 * min(slow) and table3[-1] < 1.9 * table3[0])
check("Long waves are disturbed less than short ones", all(p < q / 4 for p, q in zip(lows, table3)), few(lows))
check("A single room costs far less, so the finest patterns are what costs", table3[-1] > 100 * singles[-1], few(singles) + f". From {table3[-1] / singles[-1]:.0f} rooms on, one geometry is cheaper")
check("Seen from inside, the clock at each place is unsharp by a few Planck times", all(1 < q < 2 for q in noise), ", ".join(f"{q:.2f}" for q in noise))
flat = np.full(len(G), 1.)
flat *= area / (G @ flat)
check("The spread must be shared out with care. If all patterns get the same, short waves are ruined", (B / flat[:, None] / 4).sum(0).max() > 20 * table3[-1], f"{(B / flat[:, None] / 4).sum(0).max():.1e}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
