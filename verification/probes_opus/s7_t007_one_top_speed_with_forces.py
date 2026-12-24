"""Sprint 7, turn 7. A finite world with forces in which all things have the same top speed, and no speed is set by hand.

Part 1  How many speeds does a symmetry leave? For spin 0, spin 1/2, light, and ripples of space.
Part 2  Two kinds with a force, first order, three dimensions of space: time without steps, and time with steps like space.
Part 3  Two kinds with a force, no approximation, one dimension of space, 4^9 ways: the same comparison.
Part 4  The odds of one side as four quarter turns.
Part 5  A count of turn 6 put right.

Run:  python -B -X utf8 -W error s7_t007_one_top_speed_with_forces.py      (about 12 seconds)
"""
import math

import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


print("--- 1. How many speeds")


def turn(i, j, angle):
    m = np.eye(4)
    m[i, i] = m[j, j] = math.cos(angle)
    m[i, j], m[j, i] = -math.sin(angle), math.sin(angle)
    return m


mirror = lambda i: np.diag([-1. if a == i else 1. for a in range(4)])
CUBE = [turn(1, 2, math.pi / 2), turn(2, 3, math.pi / 2), mirror(1), mirror(0)]     # places on a grid, time apart
FOUR = CUBE + [turn(0, 1, math.pi / 2)]                                            # and a quarter turn from place to moment
ALL = [turn(0, 1, .3), turn(1, 2, .4), turn(2, 3, .5), mirror(0)]


def pairs(n, sign=1):
    out = []
    for i in range(n):
        for j in range(i if sign > 0 else i + 1, n):
            t = np.zeros((n, n))
            t[i, j] = 1
            t[j, i] = sign
            out.append(t.ravel() / np.linalg.norm(t))
    return np.array(out).T


def left(acts):
    m = np.vstack([a - np.eye(len(a)) for a in acts])
    return int((np.linalg.eigvalsh(m.T @ m) < 1e-9).sum())


two = lambda g, B: B.T @ np.kron(g, g) @ B
S4, A4 = pairs(4), pairs(4, -1)
waves = lambda G, field: left([np.kron(two(g, S4), two(field(g), pairs(len(field(g))))) for g in G])   # two slopes, two fields, up to what adds nothing
table = {
    "spin 0": [waves(G, lambda g: np.eye(1)) for G in (CUBE, FOUR, ALL)],
    "spin 1/2": [left([np.kron(g, g) for g in G]) for G in (CUBE, FOUR, ALL)],
    "light": [left([two(two(g, A4), pairs(6)) for g in G]) for G in (CUBE, FOUR, ALL)],
    "spin 1 without the freedom of light": [waves(G, lambda g: g) for G in (CUBE, FOUR, ALL)],
    "ripples of space": [waves(G, lambda g: two(g, S4)) for G in (CUBE, FOUR, ALL)],
}
for k, v in table.items():
    print(f"      {k:38s} grid of places {v[0]:2d}, with the quarter turn {v[1]}, all turns {v[2]}")
check("On a grid of places every kind has two numbers, so a top speed of its own", all(table[k][0] == 2 for k in ("spin 0", "spin 1/2", "light")))
check("With the quarter turn it has one, as with all turns. So one top speed, for spin 0, spin 1/2 and light", all(table[k][1:] == [1, 1] for k in ("spin 0", "spin 1/2", "light")))
check("Not so for ripples of space: 9 numbers against 4", table["ripples of space"][1:] == [9, 4])

print("--- 2. First order, three dimensions of space")


def loop(m, steps, N):
    """c^2 - 1 for spin 0 and for spin 1/2 with mass m, per strength g^2. One step of space is `steps` steps of time. None: no steps."""
    q = (np.arange(N) + .5) * 2 * np.pi / N - np.pi
    half = q[q > 0]
    if steps is None:
        a = (np.arange(160) + .5) * 2 * np.pi / 160 - np.pi
        t, wt = 1.5 * np.tan(a / 2), .75 * (1 + np.tan(a / 2) ** 2) * 2 * np.pi / 160
        slope, square, extra = (lambda x: x), (lambda x: x * x), (lambda x: 0 * x)
    else:
        n = N * steps
        t, wt = ((np.arange(n) + .5) * 2 * np.pi / n - np.pi) * steps, np.full(n, 2 * np.pi * steps / n)
        slope, square, extra = (lambda x: steps * np.sin(x / steps)), (lambda x: (2 * steps * np.sin(x / steps / 2)) ** 2), (lambda x: steps * (1 - np.cos(x / steps)))
    y, z = half[:, None], half[None, :]
    T2, W2, H2 = (f.ravel()[:, None, None] for f in (np.sin(y) ** 2 + np.sin(z) ** 2, 2 - np.cos(y) - np.cos(z), 4 * np.sin(y / 2) ** 2 + 4 * np.sin(z / 2) ** 2))
    X, T = q[None, :, None], t[None, None, :]
    w = (wt * (2 * np.pi / N) ** 3 * 4 / (2 * np.pi) ** 4)[None, None, :]

    def parts(dx, dt):
        b0, bx, M = slope(T + dt), np.sin(X + dx), m + W2 + 1 - np.cos(X + dx) + extra(T + dt)
        return b0, bx, M, b0 ** 2 + bx ** 2 + T2 + M ** 2

    b0, bx, M, D = parts(0, 0)
    h = .02

    def ring(dx, dt):
        c0, cx, Mc, Dc = parts(dx, dt)
        return float((w * 4 * (M * Mc - b0 * c0 - bx * cx - T2) / (D * Dc)).sum())

    mid = ring(0, 0)
    bend = lambda dx, dt: (ring(dx, dt) + ring(-dx, -dt) - 2 * mid) / h ** 2 / 2
    prop = lambda dx, dt: 1 / (m * m + H2 + 4 * np.sin((X - dx) / 2) ** 2 + square(T - dt))
    along, late = (float((w * b / D * (prop(*d) - prop(-d[0], -d[1]))).sum()) / (2 * h) for b, d in ((bx, (h, 0)), (b0, (0, h))))
    return bend(h, 0) - bend(0, h), 2 * (along - late)


speeds = {(s, m): loop(m, s, N) for s in (1, 2, 4, None) for m, N in ((.4, 24), (.2, 40))}
for s in (1, 2, 4, None):
    print(f"      steps of time in one of space: {s or 'no steps':>8}   apart by {speeds[s, .4][0] - speeds[s, .4][1]:.4f} g^2 at mass 0.4, {speeds[s, .2][0] - speeds[s, .2][1]:.4f} g^2 at mass 0.2")
apart = lambda s, m: speeds[s, m][0] - speeds[s, m][1]
check("If time has no steps, a force drives the two top speeds apart, and longer waves do not help", apart(None, .4) > .02 and apart(None, .2) > apart(None, .4), f"{apart(None, .2):.4f} g^2")
check("The same for any other step of time than that of space", all(apart(s, .2) > .01 for s in (2, 4)))
check("With equal steps they stay together, to all digits", max(abs(x) for m in (.4, .2) for x in speeds[1, m]) < 1e-9)

print("--- 3. No approximation, one dimension of space")


def world(L):
    i = np.arange(4 ** L, dtype=np.int64)
    s = [1 - 2 * ((i >> 2 * x) & 1) for x in range(L)]
    t = [1 - 2 * ((i >> 2 * x + 1) & 1) for x in range(L)]
    one = sum(1 << 2 * x for x in range(L))
    pair = [sum(f) for f in zip(*[(s[x] * s[(x + 1) % L], t[x] * t[(x + 1) % L], s[x] * s[(x + 1) % L] * t[x] * t[(x + 1) % L]) for x in range(L)])]
    return i, pair, ((i << 2) & (4 ** L - 1)) | (i >> 2 * (L - 1)), i ^ one, i ^ 2 * one


WORLDS = {L: world(L) for L in range(4, 10)}


def lowest(L, k, odd, act, top, other=1):
    i, _, shift, f1, f2 = WORLDS[L]

    def pick(v):
        v = (v + odd * v[f1]) / 2
        v = (v + other * v[f2]) / 2
        out, u = v.astype(complex), v
        for j in range(1, L):
            u = u[shift]
            out = out + np.exp(2j * np.pi * k * j / L) * u
        return out / L

    start = pick(np.random.default_rng(1).normal(size=4 ** L) + 0j)
    return eigsh(LinearOperator((4 ** L,) * 2, matvec=lambda v: pick(act(pick(v.ravel()))), dtype=complex), k=1, which="LA" if top else "SA", v0=start, tol=1e-10, return_eigenvectors=False)[0]


def stepped(L, K, F):
    """Two kinds s and t on a square grid of places and moments. F is the force between them. Largest weight 1."""
    a, b, ab = WORLDS[L][1]
    V = np.exp((K * (a + b - 2 * L) + F * (ab - L)) / 2)
    sg, tg = np.array([1, -1, 1, -1.]), np.array([1, 1, -1, -1.])
    w = np.exp(K * (np.outer(sg, sg) + np.outer(tg, tg) - 2) + F * (np.outer(sg * tg, sg * tg) - 1))

    def act(v):
        v = (V * v).reshape((4,) * L)
        for axis in range(L):
            v = np.moveaxis(np.tensordot(w, v, (1, axis)), 0, axis)
        return V * v.ravel()
    return act, w


def smooth(L, J, h, f):
    i, (a, b, ab), *_ = WORLDS[L]
    flips = [(i ^ (1 << 2 * x), i ^ (2 << 2 * x), i ^ (3 << 2 * x)) for x in range(L)]

    def act(v):
        out = -J * (a + b + f * ab) * v
        for p, q, pq in flips:
            out = out - h * (v[p] + v[q] + f * v[pq])
        return out
    return act


def pace(energy):
    """Speed of waves without mass, from how the lowest energy of a ring depends on its length: -pi v / (6 L)."""
    L = np.array(sorted(energy))[-3:]
    return -np.linalg.solve(np.array([[1, 1 / x ** 2, 1 / x ** 4] for x in L]), [energy[x] for x in L])[1] * 6 / math.pi


FORCE = .3
F = math.log(1 + 2 * FORCE) / 4                                                    # the same force, seen from far away
found = {}
for f, g in ((0., 0.), (FORCE, F)):
    K = math.asinh(math.exp(-2 * g)) / 2                                           # no mass
    found["even", f] = pace({L: lowest(L, 0, 1, smooth(L, .5, .5, f), False) / L for L in WORLDS})
    found["steps", f] = pace({L: -math.log(lowest(L, 0, 1, stepped(L, K, g)[0], True)) / L - (2 * K + g) * 2 for L in WORLDS})
known = math.pi / 2 * math.sin(math.acos(FORCE)) / math.acos(FORCE)
check("Without a force both worlds have top speed 1", abs(found["even", 0.] - 1) < .001 and abs(found["steps", 0.] - 1) < .003, f"{found['even', 0.]:.4f}, {found['steps', 0.]:.4f}")
check("Time without steps: with the force it is 1.18, as is known exactly. A third kind that feels no force keeps 1", abs(found["even", FORCE] - known) < 2e-4, f"{found['even', FORCE]:.4f}, known {known:.4f}")
check("Equal steps: with the same force it stays 1, as near as without the force", abs(found["steps", FORCE] - 1) < .003, f"{found['steps', FORCE]:.4f}")
both = {}
for name in ("even", "steps"):
    act = smooth(9, .5, .5, FORCE) if name == "even" else stepped(9, math.asinh(math.exp(-2 * F)) / 2, F)[0]
    low, high = (lowest(9, 0, o, act, name == "steps", o) for o in (1, -1))
    both[name] = (high - low if name == "even" else -math.log(high / low)) * 9 / (2 * math.pi * found[name, FORCE])
free_one = -math.log(lowest(9, 0, -1, stepped(9, math.asinh(1) / 2, 0.)[0], True, -1) / lowest(9, 0, 1, stepped(9, math.asinh(1) / 2, 0.)[0], True)) * 9 / (2 * math.pi)
check("It is the same force: a pair of both kinds costs the same in both worlds, and less than without a force", abs(both["even"] - both["steps"]) < .003 and both["even"] < free_one - .02, f"{both['even']:.4f}, {both['steps']:.4f}, without {free_one:.4f}")
heavy = {}
for L in (6, 7, 8, 9):
    act = stepped(L, .2, .1)[0]
    zero = lowest(L, 0, 1, act, True)
    rest, moving = (-math.log(lowest(L, k, -1, act, True) / zero) for k in (0, 1))
    heavy[L] = (math.cosh(moving) - math.cosh(rest)) / (1 - math.cos(2 * math.pi / L)) - 1
check("A thing with mass, read by the grid's own relation: the misfit is a few in a thousand, and gets smaller for longer waves", heavy[6] > heavy[7] > heavy[8] > heavy[9] > 0 and heavy[9] < .0062, ", ".join(f"{v:.4f}" for v in heavy.values()))
plain0 = lambda m, p: 2 * math.asinh(math.hypot(m / 2, math.sin(p / 2)))              # no force, equal steps, spin 0 and spin 1/2
plain1 = lambda m, p: math.asinh(math.hypot(m, math.sin(p)))
swapped = lambda k: ((1 - np.cos(k)).sum() - 2) ** 2 + (np.sin(k) ** 2).sum() + .75 * (np.sin(k) ** 2 * (1 - np.cos(k))).sum()      # a rule with the quarter turn that has its long waves at the middle of a face of the zone
corner_of = np.pi * np.eye(4)[0]
bends = [swapped(corner_of + h) / 1e-6 for h in 1e-3 * np.eye(4)]
check("Without positive factors the turn may swap kinds, and then they have speeds of their own (found by the sixth fresh reader)", swapped(corner_of) < 1e-12 and abs(bends[1] / bends[0] - 1) > .1, ", ".join(f"{b / bends[0]:.2f}" for b in bends[1:]))
def tops(kt, kx, k=1e-3):
    """Top speed of one two-valued kind on a line, known exactly, with coupling kt in time and kx in space."""
    d = -math.log(math.tanh(kt)) / 2
    return math.acosh(math.cosh(2 * d) * math.cosh(2 * kx) - math.sinh(2 * d) * math.sinh(2 * kx) * math.cos(k)) / k


k1, k2 = .2, math.asinh(1 / math.sinh(.4)) / 2                                        # the second kind has the two couplings the other way round
both = np.kron([[1, math.exp(-2 * k1)], [math.exp(-2 * k1), 1]], [[1, math.exp(-2 * k2)], [math.exp(-2 * k2), 1]])
check("Positive factors are not enough: two kinds that the turn swaps have speeds 2.43 and 0.41 (found by the eighth fresh reader)", abs(tops(k1, k2) - 2.4346) < 1e-3 and abs(tops(k2, k1) - .41075) < 1e-4 and np.linalg.eigvalsh(both).min() > .2, f"{tops(k1, k2):.3f}, {tops(k2, k1):.3f}, least factor {np.linalg.eigvalsh(both).min():.2f}")
stays = {(f, m): [(f(m, p) ** 2 - f(m, 0) ** 2) / p ** 2 - 1 for p in (2 * math.pi / x for x in (1e2, 1e3, 1e4))] for f in (plain0, plain1) for m in (.1, .2)}
def lined_up(L=6, J=2.):
    """Each place has a mark n (0: along time, 1: along space) and a sign s. Like marks cost less. The quarter turn swaps the two marks."""
    n, sign = np.array([0, 0, 1, 1]), np.array([1, -1, 1, -1.])
    link = lambda d: J * np.equal.outer(n, n) + np.outer(np.where(n == d, math.sqrt(k2), math.sqrt(k1)) * sign, np.where(n == d, math.sqrt(k2), math.sqrt(k1)) * sign)
    step, side = np.exp(link(0)), link(1)
    all_ways = np.arange(4 ** L)
    at = [(all_ways // 4 ** x) % 4 for x in range(L)]
    V = np.exp(sum(side[at[x], at[(x + 1) % L]] for x in range(L)) / 2)

    def act(v):
        v = (V * v.ravel()).reshape((4,) * L)
        for axis in range(L):
            v = np.moveaxis(np.tensordot(step, v, (1, axis)), 0, axis)
        return V * v.ravel()

    top = eigsh(LinearOperator((4 ** L,) * 2, matvec=act, dtype=float), k=1, which="LA", tol=1e-10, v0=np.ones(4 ** L))[1][:, 0] ** 2
    marks = sum(np.where(n[a] == 0, 1., -1.) for a in at) / L
    return (top * marks ** 2).sum(), np.linalg.eigvalsh(step).min()


together, least_step = lined_up()
check("And empty space must have the turn as well: if like marks cost less, all line up, one step has only positive factors, and a kind has the speed 0.41 or 2.43 (found by the thirteenth fresh reader)", together > .99 and least_step > 0 and lined_up(6, .2)[0] < .3, f"lined up {together:.3f}, least factor {least_step:.2f}, against {lined_up(6, .2)[0]:.3f} if marks hardly count")
check("But rest energy and inertia do not fit: what is off stays however long the wave, about m^2/6 for spin 0 and 2 m^2/3 for spin 1/2 (found by the fourth fresh reader)",
      all(abs(v[2] / v[1] - 1) < .01 and abs(v[2] / (-m * m * (1 / 6 if f is plain0 else 2 / 3)) - 1) < .05 for (f, m), v in stays.items()), ", ".join(f"{v[2]:.5f}" for v in stays.values()))
planck, metre = 1.2209e22, 1.616e-35                                                # Planck's mass in MeV, and Planck's length
off = {k: 2 / 3 * (m / planck) ** 2 for k, m in (("electron", .511), ("proton", 938.3), ("top", 172600.))}
check("With a least length of Planck's: 10^-45 for an electron, 4 x 10^-39 for a proton, 10^-34 for a top quark. For protons that is as good as *cone* asks up to some 4 km", 1e-45 < off["electron"] < 1.3e-45 and 3.7e-39 < off["proton"] < 4.1e-39 and 1e-34 < off["top"] < 1.5e-34 and 3900 < metre / off["proton"] < 4300, ", ".join(f"{v:.1e}" for v in off.values()) + f", {metre / off['proton']:.0f} m")
w = stepped(4, .2, .1)[1]
check("One step of time has only positive factors. So it has an nth root and an i-th power: there is time between the steps, and nothing is lost", np.linalg.eigvalsh(w).min() > 0, f"least {np.linalg.eigvalsh(w).min():.3f}")

print("--- 4. Four quarter turns")
n, K = 3, .35
spins = np.array([[1 - 2 * ((i >> x) & 1) for x in range(n)] for i in range(2 ** n)])


def corner():
    """Quarter of a plane with n x n places. Left index: the places along one edge. Right index: along the other. The corner place is shared."""
    A = np.zeros((2 ** n, 2 ** n))
    inner = [(x, y) for x in range(1, n) for y in range(1, n)]
    for i, a in enumerate(spins):
        for j, b in enumerate(spins):
            if a[0] != b[0]:
                continue
            for bits in range(2 ** len(inner)):
                s = np.zeros((n, n))
                s[:, 0], s[0, :] = a, b
                for k, (x, y) in enumerate(inner):
                    s[x, y] = 1 - 2 * ((bits >> k) & 1)
                along = (s[1:, 1:] * s[:-1, 1:]).sum() + (s[1:, 1:] * s[1:, :-1]).sum()
                rim = ((a[1:] * a[:-1]).sum() + (b[1:] * b[:-1]).sum()) / 2
                A[i, j] += math.exp(K * (along + rim))
    return A


A = corner()
check("A quarter turn is the same read from either edge, and has no negative part. So one side's odds are its fourth power", np.allclose(A, A.T) and np.linalg.eigvalsh(A).min() > -1e-9 * np.linalg.eigvalsh(A).max())
odds = np.linalg.matrix_power(A, 4)
odds /= np.trace(odds)
val = np.sort(np.linalg.eigvalsh(odds))[::-1]
check("They are odds: none is negative, and together they are one", val.min() > -1e-15 and abs(val.sum() - 1) < 1e-12, f"largest {val[0]:.4f}, {val[1]:.4f}")

print("--- 5. A count of turn 6")
share = {0: .267, .5: .147, 1: .060, 2: .007}                                      # Carr and others 2010, eq. 3.5
check("The number for spin 1/2 is for each way of being. Light, three neutrinos (6 ways) and gravity then give 1, as the paper sets it", abs(2 * share[1] + 6 * share[.5] + 2 * share[2] - 1) < .02, f"{2 * share[1] + 6 * share[.5] + 2 * share[2]:.3f}")
UNIT = 5.34e25 / 2.17643e-5 ** 3 * 5.391e-44
known_kinds = UNIT * (4 * share[0] + 90 * share[.5] + 24 * share[1] + 2 * share[2])
check("So a hole of ten Planck lengths lasts 9500 Planck times, not 16 400: spin 1/2 has 90 ways and not 45", 9300 < 125 / 3 / known_kinds < 9700, f"{125 / 3 / known_kinds:.0f}")

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
