"""Sprint 4, turn 13. What does the area of an edge count, when rooms cross?

Part 1  Ways that are a thing of their own cannot do the job.
Part 2  The short waves of what is there can. One state, two crossing rooms, one lump that both see.
Part 3  How many ways are left when there is something in the room, counted in three dimensions.
Part 4  Second order: Einstein's equation says how unsharp an edge must be. Do the short waves agree?

Run:  python -B -X utf8 -W error s4_t013_ways_of_the_edge.py [seed]
"""
import sys
from pathlib import Path

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []
pi, norm, dag = np.pi, np.linalg.norm, lambda m: m.conj().T


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


few = lambda xs, f=".1e": ", ".join(format(float(x), f) for x in xs)
bits = lambda p: -(p * np.log(p) + (1 - p) * np.log(1 - p)).sum()       # openness of modes that are filled with odds p

print("--- 1. Ways beside matter")
p = np.sort(rng.dirichlet(np.ones(6)))[::-1]                            # odds of six alternatives of a room in empty space
best = []
for ways in (1, 10, 1000):
    t = rng.dirichlet(np.ones(ways))
    joint = np.outer(p, t)                                              # matter is settled as a whole and left alone, so nothing is shared with the ways
    best.append((joint.max(0) / joint.min(0)).min())
check("If the ways of an edge are a thing of their own, and empty space is left alone, they do not make the alternatives of the room more alike, however many they are",
      all(abs(b / (p[0] / p[-1]) - 1) < 1e-9 for b in best), f"unevenness {few(best, '.1f')} with 1, 10 and 1000 ways")
n = np.round(p * 1e9)
even = np.array([p[i] / n[i] for i in range(6)])
check("They would have to follow what is in the room: fewer ways the more it costs. Then they know about matter, and turn 11 forbids that", even.max() / even.min() < 1.01 and n[0] > n[-1])

print("--- 2. One state, two rooms that cross, one lump")
N = 60
hop = np.zeros((N, N))
for i in range(N):                                                     # matter on a ring, two kinds of places, half filled: the lattice version of matter without mass
    hop[i, (i + 1) % N] = hop[(i + 1) % N, i] = -1. if i < N - 1 else 1.
e, V = np.linalg.eigh(hop)
assert abs(e).min() > 1e-6
sea = V[:, e < 0] @ V[:, e < 0].T
room1, room2 = np.arange(0, 14), np.arange(6, 22)
both = np.intersect1d(room1, room2)


class Room:
    def __init__(self, places, state=sea):
        self.places = places
        self.odds, self.modes = np.linalg.eigh(state[np.ix_(places, places)])
        self.odds = np.clip(self.odds, 1e-15, 1 - 1e-15)
        self.costs = np.log((1 - self.odds) / self.odds)
        self.k = (self.modes * self.costs) @ dag(self.modes)

    def view(self, wave):
        """The mean cost of a wave, and how unsharp it is."""
        w = abs(dag(self.modes) @ wave[self.places]) ** 2
        mean = w @ self.costs
        return mean, w @ self.costs ** 2 - mean ** 2


R1, R2, RA = Room(room1), Room(room2), Room(both)
stir = np.zeros((N, N), complex)
g = rng.normal(size=(len(both),) * 2) + 1j * rng.normal(size=(len(both),) * 2)
q_, _ = np.linalg.qr(g)
stir = np.eye(N, dtype=complex)
stir[np.ix_(both, both)] = q_
after = stir @ sea @ dag(stir)                                         # somebody does something in the overlap


def missing(room):
    """How much openness is missing in the room compared with empty space (relative entropy), and the extra cost."""
    s = after[np.ix_(room.places, room.places)]
    new = np.clip(np.linalg.eigvalsh(s), 1e-15, 1 - 1e-15)
    cost = np.trace((s - sea[np.ix_(room.places, room.places)]) @ room.k).real
    return cost - (bits(new) - bits(room.odds)), cost


m1, m2 = missing(R1), missing(R2)
check("Something is done in the overlap. In each room the openness that is missing is what it costs in that room. Both hold in one and the same state, and the two costs differ",
      abs(m1[0] - m1[1]) < 1e-6 and abs(m2[0] - m2[1]) < 1e-6 and abs(m1[1] - m2[1]) > 1e-3 and min(m1[1], m2[1]) > .1, f"room 1: {m1[0]:.3f}, room 2: {m2[0]:.3f}")
rows = []
for j in range(len(both)):
    wave = np.zeros(N)
    wave[both] = RA.modes[:, j]
    if 2 < RA.costs[j] < 25:
        (c1, v1), (c2, v2) = R1.view(wave), R2.view(wave)
        odds = wave @ sea @ wave
        rows.append((np.log((1 - odds) / odds), c1, v1, c2, v2))
rows = np.array(rows)
check("A lump in the overlap is one question with one answer, so its odds are the same for both. But its costs differ. So it cannot have a sharp cost in both rooms",
      len(rows) >= 2 and all(abs(r[1] - r[3]) > .02 and min(r[2], r[4]) > 1e-3 for r in rows), "log odds / cost 1 / cost 2: " + "; ".join(f"{r[0]:.2f} / {r[1]:.2f} / {r[3]:.2f}" for r in rows))
check("What the odds say is never more than the cost in either room, and the missing part is there only because the cost is unsharp", all(r[0] <= min(r[1], r[3]) + 1e-6 for r in rows), "cost minus log odds: " + "; ".join(f"{r[1] - r[0]:.2f} and {r[3] - r[0]:.2f}" for r in rows))
parts = {k: Room(v).odds for k, v in dict(one=room1, two=room2, both=both, all=np.union1d(room1, room2)).items()}
sub = bits(parts["one"]) + bits(parts["two"]) - bits(parts["both"]) - bits(parts["all"])
check("The ways of the pair fit together: openness of 1 and 2 is at least that of what they share and what they cover", sub > 0, f"{sub:.3f} to spare")

print("--- 3. Ways that are left, in three dimensions")


def sector(L, lam):
    """Odds of the waves in half the sphere with lam half-turns along the edge, out of the world of Sprint 3, turn 13, with the cut L."""
    nu = np.arange(lam + .5, L + 1.6)
    m = len(nu)
    i = np.arange(m)
    X = np.zeros((2 * m, 2 * m))
    a = .5 * np.sqrt(1 - lam ** 2 / (nu[:-1] + .5) ** 2)
    for o in (0, m):
        X[o + i[:-1], o + i[1:]] = X[o + i[1:], o + i[:-1]] = a
    X[i, m + i] = X[m + i, i] = lam / (2 * (nu ** 2 - .25))
    en = np.concatenate([nu, -nu])
    w, U = np.linalg.eigh(X)
    U = U[:, w > 0]
    return np.clip(np.linalg.eigvalsh(U[en < 0].T @ U[en < 0]), 1e-15, 1 - 1e-15)


def size(top, L):
    """Openness and spread^2 of a room when waves along the edge are cut at top, and waves across it at L."""
    S = W = 0
    for lam in range(1, top + 1):
        q = sector(L, lam)
        k = np.log((1 - q) / q)
        S, W = S + 2 * lam * bits(q), W + 2 * lam * (q * (1 - q) * k ** 2).sum()
    return S, W


def spectrum(top, L):
    """The cost of each wave of a room, and how many waves have it."""
    q = [sector(L, lam) for lam in range(1, top + 1)]
    return np.concatenate([np.log((1 - x) / x) for x in q]), np.concatenate([np.full(len(x), 2. * lam) for lam, x in enumerate(q, 1)])


def ways(costs, many, at, sharp=.5):
    """Log of the number of ways with total cost 'at', read with the given sharpness. Exact, from the generating function."""
    s = np.linspace(-12, 12, 12001) if many.sum() < 100 else np.linspace(-3, 3, 3001)
    open_ = abs(costs) < 30                                             # the others are settled for all that matters here
    total = many[open_] @ np.log1p(np.exp(-costs[open_]))               # an alternative costs the sum of c over the waves it fills, plus this
    costs, many = costs[open_], many[open_]
    odds = 1 / (1 + np.exp(costs))
    logs = sum(m * np.log(1 - o + o * np.exp(1j * s * c)) for c, o, m in zip(costs, odds, many))
    out = []
    for a in np.atleast_1d(at):
        P = np.exp(logs - s ** 2 * sharp ** 2 / 2 - 1j * s * (a - total + sharp ** 2)).sum().real * (s[1] - s[0]) / (2 * pi)
        out.append(a + sharp ** 2 / 2 + np.log(P))
    return np.array(out)


tiny = np.array([.7, 1.1, -.4, 2.3, .2, -1.6])
alln = np.array([[(b >> i) & 1 for i in range(6)] for b in range(64)])
levels = alln @ tiny + np.log1p(np.exp(-tiny)).sum()
direct = np.log(np.exp(-(levels - 4.) ** 2 / .5).sum() / (2 * pi * .25) ** .5)
check("The counting is right for a room so small that one can list everything", abs(ways(tiny, np.ones(6), 4.)[0] - direct) < 1e-6, f"{ways(tiny, np.ones(6), 4.)[0]:.6f} and {direct:.6f}")


def left(top, L, wants):
    """A room in empty space, read at its typical cost. How many ways are gone when lumps with sharp costs are in it?"""
    costs, many = spectrum(top, L)
    o = 1 / (1 + np.exp(costs))
    S, W = many @ (-(o * np.log(o) + (1 - o) * np.log(1 - o))), many @ (o * (1 - o) * costs ** 2)
    out = []
    for lumps in wants:
        rest, here, paid = many.copy(), S, 0
        for want in lumps:
            j = np.argmin(abs(costs - want) + 1e9 * (rest < 1))
            rest[j] -= 1
            here -= np.log1p(np.exp(-costs[j]))
            paid += costs[j]
        a, b = ways(costs, rest, [here - paid, here])
        out.append((paid, b - a))
    b = many @ np.log1p(np.exp(-abs(costs)))                            # the cheapest alternative
    return S, W, b, np.array(out)


S, W, b, few_ = left(12, 384, ([1], [2], [4]))
check("A lump with a sharp cost leaves exp(-cost) times as many ways, for each reading. Nothing was put beside matter", all(abs(g / c - 1) < .05 for c, g in few_), "; ".join(f"cost {c:.2f}: {g:.2f} fewer (log)" for c, g in few_))


def edge_with(m):
    """The edge of a room with dark energy and a mass in the middle: 1 - 2m/r - r^2 = 0. Its area over that of the empty room."""
    r = np.roots([-1, 0, 1, -2 * m])
    r = r[abs(r.imag) < 1e-7].real
    return r.max() ** 2


line = lambda c, S: S - S * np.sqrt(1 - 2 * c / S)
area = lambda c, S: S - S * edge_with(c / S / 2)
beyond = {}
for top in (6, 12, 24):
    S, W, b, more = left(top, 16 * top, ([12 * top ** 2 / 576], [17] * (top ** 2 // 288), [20] * (top ** 2 // 115)))
    beyond[top] = S, W, b, [(c, g - c, line(c, S) - c, area(c, S) - c, -.75 * np.log(1 - 2 * c / S)) for c, g in more if c > 0]
S, W, b, big = beyond[24]
check("Larger lumps take away more than their cost. In the largest room what is counted beyond the cost is what Einstein's equation says, up to a sixth", all(abs(g / a - 1) < 1 / 6 for _, g, _, a, _ in big[1:]) and big[-1][0] / S > .2,
      f"openness {S:.0f}, spread^2 {W:.0f}; cost: counted / Einstein: " + "; ".join(f"{c:.0f}: {g:.2f} / {a:.2f}" for c, g, _, a, _ in big[1:]))
check("With the small logarithm that a finite room has, the count is that of a line of light. So it agrees with Einstein at second order, and falls short from the third", all(abs((g + l) / f - 1) < .03 for _, g, f, _, l in big[1:]),
      "(counted + logarithm) / line of light: " + few([(g + l) / f for _, g, f, _, l in big[1:]], ".3f") + "; / Einstein: " + few([(g + l) / a for _, g, _, a, l in big[1:]], ".3f"))
gap = [beyond[t][3][-1] for t in (12, 24)]
check("The misfit gets smaller as the room grows", abs(gap[1][1] / gap[1][2] - 1) < .6 * abs(gap[0][1] / gap[0][2] - 1), few([g[1] / g[2] for g in gap], ".2f"))
alike = [left(L + 1, L, ([1],))[:3] for L in (12, 24)]
check("If short waves are cut alike in all directions, the ways run out much too soon: when the content costs a few per cent of the openness. Einstein allows 38 per cent",
      all((q[0] - q[2]) / q[0] < .1 for q in alike) and (S - b) / S > .3, f"{few([(q[0] - q[2]) / q[0] for q in alike], '.2f')} against {(S - b) / S:.2f} when only waves along the edge are cut")

print("--- 4. Second order: how unsharp Einstein wants the edge")
ms = np.array([1e-4, 3e-4, 1e-3])
x = 2 * ms                                                             # cost over openness of the empty room: 2 pi M / (pi/G) = 2GM
rest = np.array([(1 - edge_with(m) - y) / (y * y / 2) for m, y in zip(ms, x)])
check("Einstein's equation in full: a mass takes away its cost, and then cost^2 / (2 x openness). So spread^2 = openness, factor one", abs(rest[0] - 1) < 1e-3 and all(abs(rest - 1 - 5 / 4 * x) < 1e-4), few(1 / rest, ".4f"))
flat = [(1 - np.sqrt(1 - 2 * y) - y) / (y * y / 2) for y in x]
third = [(1 - edge_with(m) - y - y * y / 2) / y ** 3 for m, y in ((.003, .006), (.001, .002))]
check("With two dimensions of space instead of three it is sqrt(1 - 2 cost/openness), which is also how the ways of light on a line are counted. In three dimensions the two part at third order: 5/8 against 1/2",
      all(abs(f - 1 - y) < 1e-3 for f, y in zip(flat, x)) and abs(third[1] - .625) < .01, few(third, ".3f"))
same = [size(L + 1, L) for L in (8, 16, 32)]
check("Short waves, cut alike in all directions: spread^2 is only a fifth of the openness. So such a world does not obey Einstein at second order", all(.15 < w / s < .25 for s, w in same), few([w / s for s, w in same], ".3f"))
fine = {m: [size(m, m * f) for f in (2, 8, 32)] for m in (4, 8, 12)}
r_ = {m: [w / s for s, w in v] for m, v in fine.items()}
check("If only waves along the edge are cut, and waves across it may be ever finer, the ratio comes near one", all(abs(v[2] - 1) < .12 for v in r_.values()) and abs(r_[12][2] - 1) < .06, "; ".join(f"{m}: " + few(v, ".2f") for m, v in r_.items()) + " for 2, 8 and 32 times finer")
long = np.array([[bits(q), (q * (1 - q) * np.log((1 - q) / q) ** 2).sum()] for q in (sector(L, 1) for L in (100, 200, 400, 800))])
slopes = np.diff(long, axis=0) / np.log(2)
check("The reason: each wave along the edge adds the same to both, 1/6 for every factor e across it. This is known for all matter on a line, whatever its kind",
      all(abs(b - 1 / 6) < abs(a - 1 / 6) for a, b in zip(slopes, slopes[1:]) for a, b in zip(a, b)) and abs(slopes[-1] - 1 / 6).max() < .05, "openness " + few(slopes[:, 0], ".3f") + "; spread^2 " + few(slopes[:, 1], ".3f"))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
