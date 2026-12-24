"""Sprint 6, turns 27, 29 and 31. What row *drift* needs: a closed room, pieces that are really small, and chances that change little with the size.

After the third fresh reader, the fourth (part 4), the fifth and Gemini (part 5), the sixth (part 6), and the seventh (part 7).
1. A thing that shines into empty space loses nothing in all, all its ways of a size are alike, and yet it only shrinks. So the room must be closed: what has left is counted in.
2. A first room whose ripples go slower than light forgets a push as others do. And yet its growth is less than half its spread^2.
3. Why: "growth = half the spread^2" hangs on the far ends of the curve. A bell curve that is only nearly right is not enough, and the sky does not test that sharply enough.
4. If the chances change from one natural unit of size to the next, growth = half of (spread^2 + its change per unit), however small the pieces are.
5. The whole formula: growth = half of (spread^2 x rise of ln(all ways in a stretch of sizes) + rise of the spread^2).
6. If ways come forth that have come from none, the room grows by more: by (new ways at all smaller sizes) / (ways in one unit of size).
7. *Drift* speaks of one piece. If a room goes the same way for a while, growth over many pieces is no longer half of the spread^2.

Usage: python -B -X utf8 -W error s6_t027_what_drift_needs.py
"""
import math
import sys

import numpy as np

results = []


def check(name, ok, note=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{note}]" if note else ""))


print("--- 1. A thing that shines")
top = 10                                                                              # sizes 0 .. top, with 2^size ways each. Out there: how many quanta have left, and when each one left


def step(state, moment):
    """The thing has a size and a way to be. If the last bit of its way is 1, a quantum leaves, and the thing gets one size smaller."""
    size, way, gone = state
    return (size - 1, way >> 1, gone + (moment,)) if size and way & 1 else (size, way, gone)


start = [(top, way, ()) for way in range(2 ** top)]
after = [step(s, 0) for s in start]
check("Nothing is lost: different ways go to different ways", len(set(after)) == len(start))
move = np.array([(a[0] - s[0]) * math.log(2) for s, a in zip(start, after)])
check("All ways of the size are alike, and there is no push. And yet it shrinks, though half its spread^2 is above nothing", move.mean() < 0 < move.var() / 2, f"growth {move.mean():.2f}, half the spread^2 {move.var() / 2:.2f}")
rng = np.random.default_rng(0)
ways = 2 ** np.arange(top + 1)
where = np.repeat(np.arange(top + 1), ways)                                             # a closed room: each way has one size. The rule exchanges ways of neighbouring sizes
rule = np.arange(where.size)
edge = np.concatenate([[0], np.cumsum(ways)])
order = [edge[s] + rng.permutation(ways[s]) for s in range(top + 1)]
for s in range(2, top):                                                                # a quarter of the ways of each size changes place with an eighth of those of the next one
    n = ways[s] // 4
    low, high = order[s][:n], order[s + 1][-n:]
    rule[low], rule[high] = rule[high].copy(), rule[low].copy()
shift = [(where[rule] - where)[where == s] * math.log(2) for s in range(4, top)]
check("In a closed room the same size of pieces makes it grow", len(set(rule)) == where.size and min(x.mean() for x in shift) > 0, f"{min(x.mean() for x in shift):.3f} or more")
check("There the mean of e^(-x) is just 1. For the thing that shines it is not", max(abs(np.exp(-x).mean() - 1) for x in shift) < 1e-12 and np.exp(-move).mean() > 1.4)

print("--- 2. Ripples slower than light")


def slow(speed0, crossings, warp=1e10, mass=1e-3, field=1.):
    """One field whose ripples may go slower than light (Dirac, Born, Infeld), with V = m^2 q^2 / 2, in Planck units. Starts with p = speed0. Gives p, speed of the ripples, and the room."""
    q, p, n, dn = field, speed0, 0., 2e-4
    gamma = lambda p: math.sqrt(1 + warp * p * p)                                        # p = gamma q', and gamma = 1 / sqrt(1 - warp q'^2)
    hubble = lambda q, p: math.sqrt(((gamma(p) - 1) / warp + mass ** 2 * q * q / 2) / 3)
    rate = lambda q, p: (p / gamma(p) / hubble(q, p), -3 * p - mass ** 2 * q / hubble(q, p))
    while n < crossings - 1e-12:
        a, b = rate(q, p)
        a, b = rate(q + dn / 2 * a, p + dn / 2 * b)
        q, p, n = q + dn * a, p + dn * b, n + dn
    H, g = hubble(q, p), gamma(p)
    eps = p * p / g / (2 * H * H)                                                       # how fast H falls, per crossing
    holds = 8 * math.pi ** 2 / H ** 2                                                   # what the room can hold
    spots = H ** 2 / (8 * math.pi ** 2 * eps / g)                                       # Garriga and Mukhanov 1999, from memory
    grows = 2 * eps * holds
    return p, 1 / g, grows / (grows ** 2 * spots / 2)


runs = [slow(x, 3.) for x in (0., -3e-3, 3e-3)]
check("After three crossings it makes no difference how it was pushed at the start", max(abs(r[0] / runs[0][0] - 1) for r in runs) < 2e-3 and runs[0][1] < .1, f"ripples at {runs[0][1]:.3f} of the speed of light")
check("And yet growth is not half the spread^2, but that times the speed of the ripples", all(abs(r[2] / r[1] - 1) < 1e-9 for r in runs), f"{runs[0][2]:.3f}")
plain = slow(0., 3., warp=1e-6)
check("For an ordinary field it is one", abs(plain[2] - 1) < 1e-6)

print("--- 3. The far ends of the curve")
n, share = 9.52e8, lambda f: 1 - 2.4 * f
third = lambda f: 18 / 5 * f * (2 / n) ** 2 * n ** 3                                    # third moment of the growth per crossing, for a bend f of the bell curve (local f_NL)
check("If the mean of e^(-x) is 1, then growth = spread^2/2 - (third moment)/6 + ... So a bend f changes it by 2.4 f of itself", abs((n - third(1.) / 6) / n - share(1.)) < 1e-9)
check("What the sky still allows, -0.9 +- 5.1, is far too much to test this", 2.4 * 5.1 > 10)
check("Pieces far below one natural unit: more than 10^9 of them in each crossing", 2 * n > 1e9 and abs(math.sqrt(2 * n) - 44000) < 500, f"spread {math.sqrt(2 * n):.0f}")

print("--- 4. Chances that change with the size")


def traded(piece, bend, sizes=400):
    """A closed room. Rooms of neighbouring sizes trade places, one way for one way. The chance goes like e^(bend x size). Gives growth over half the spread^2 at each inner size."""
    S = piece * np.arange(sizes)
    up = .2 * np.exp(bend * S)                                                        # share of the ways of a size that go up
    down = np.concatenate([[0.], up[:-1] * np.exp(-piece)])                            # just as many come down from the next size, and that one has e^piece times as many ways
    return (piece * (up - down) / (piece ** 2 * (up + down) / 2))[1:]


check("If each unit makes the chances e^2 times smaller, the room shrinks by as much as it should grow. Smaller pieces do not help", all(np.allclose(traded(a, -2.), -1, atol=1e-3) for a in (.02, .001, 1e-5)))
check("If it makes them e^2 times larger, it grows three times as fast", all(np.allclose(traded(a, 2.), 3, atol=2e-3) for a in (.02, .001)))
check("In general by 1 + (change per unit). In the first room that is a tenth in 10^9 units", all(np.allclose(traded(1e-3, b), 1 + b, atol=1e-4) for b in (-.5, -.01, .1, .7)) and .1 / 9.5e8 < 1.1e-10)

print("--- 5. Kinds of room, and the whole formula")


def kinds(piece, thin, bend=0., sizes=400):
    """As above, but rooms of size S have e^S ways each, and there are e^(thin x S) kinds of them."""
    S = piece * np.arange(sizes)
    ways = (1 + thin) * S                                                             # ln of all ways of a size
    up = .2 * np.exp(bend * S)
    down = np.concatenate([[0.], up[:-1] * np.exp(ways[:-1] - ways[1:])])
    return (piece * (up - down) / (piece ** 2 * (up + down) / 2))[1:], (up[1:-1].max() / up[1:-1].min(), down[1:].max() / down[1:].min())


got, same = kinds(1e-3, -2.)
check("Larger rooms have more ways, but e^2 times fewer kinds per unit. All chances are the same at all sizes, and yet the room shrinks", np.allclose(got, -1, atol=2e-3) and max(same) < 1 + 1e-9, f"{got.mean():.3f}")
rng = np.random.default_rng(31)
worst, plain = 0., 9.
for _ in range(200):
    jumps = [[*j, -j.sum()] if j.sum() else [*j] for j in (rng.integers(-4, 5, rng.integers(2, 6)) for _ in range(6))]
    thin, tilt, wave = rng.uniform(-3, 3, 3)
    ways = lambda s: (1 + thin) * s + .3 * np.sin(wave * s)                             # ln of all ways per stretch, at size s
    chance = lambda s: np.exp(tilt * s + .2 * np.cos(s))


    def moved(at, piece):
        """Ways go round in circles of jumps, so nothing is lost. Growth and spread^2 of a room of size `at`."""
        grow = spread = 0.
        for circle in jumps:
            here = 0
            for j in circle:
                start = at - piece * here
                p = np.exp(ways(start) - ways(at)) * chance(start)
                grow, spread, here = grow + p * piece * j, spread + p * (piece * j) ** 2, here + j
        return grow, spread


    a, h = 1e-5, 1e-3
    g, d = moved(0., a)
    if d == 0:
        continue
    rise = (ways(h) - ways(-h)) / 2 / h
    more = (moved(h, a)[1] - moved(-h, a)[1]) / 2 / h
    worst, plain = max(worst, abs(2 * g - d * rise - more) / d), min(plain, 2 * g / d)
check("Any rule that loses nothing, with any slope of kinds and chances: growth is half of (spread^2 x rise of the ways + rise of the spread^2)", worst < 2e-3 and plain < -1, f"200 rules, off by at most {worst:.0e} of the spread^2")

print("--- 6. Ways that have come from none")


def growing(piece, share, missing, sizes=4000):
    """Rooms of size piece x k, with e^size ways each and no largest one. `share` of the ways go one size up. Of those that balance asks for, 1 - `missing` come down.

    Gives growth over half the spread^2, and what the formula says, at a size in the middle."""
    ways = np.exp(piece * (np.arange(sizes) - sizes // 2))
    up, down = share * ways, np.concatenate([[0.], (1 - missing) * share * ways[:-1]])      # ways that leave each size, up and down
    kept = ways - up - down
    come = kept + np.concatenate([[0.], up[:-1]]) + np.concatenate([down[1:], [0.]])        # ways that arrive at each size
    new = ways - come                                                                    # ways of each size that come from none
    k = sizes // 2
    grow, spread = piece * (up[k] - down[k]) / ways[k], piece ** 2 * (up[k] + down[k]) / ways[k]
    below = new[:k].sum() / (ways[k] / piece)                                             # new ways at all smaller sizes, over the ways in one unit
    return 2 * grow / spread, (spread + 2 * below) / spread, (new / ways)[1:-1].min()


table = {m: growing(.01, .2, m) for m in (0., .01, .1, 1.)}
check("Nothing is lost and nothing leaves, but some ways are new: the room grows by more than half the spread^2. The formula with the new term gives how much", all(abs(got / said - 1) < 2e-2 for got, said, _ in table.values()) and all(x[2] > -1e-12 for x in table.values()), ", ".join(f"{m:g} missing: {got:.2f} and {said:.2f}" for m, (got, said, _) in table.items()))
check("One in a hundred missing makes it twice as fast", abs(table[.01][0] - 2) < .02 and abs(table[0.][0] - 1) < .01)
size = np.repeat(np.arange(12), [round(100 * 1.3 ** k) for k in range(12)])                # a rule written out way by way, one to one, into rooms of up to 12 sizes
start = np.flatnonzero(size < 11)
free_ways = {k: list(rng.permutation(np.flatnonzero(size == k))) for k in range(12)}
goes = np.full(size.size, -1)
for w in rng.permutation(start):
    wish = size[w] + rng.choice([-1, 0, 1], p=[.05, .75, .2])
    for k in (wish, size[w], size[w] + 1, size[w] - 1):
        if 0 <= k < 12 and free_ways[k]:
            goes[w] = free_ways[k].pop()
            break
line = 6
went, came = goes[start], np.setdiff1d(np.arange(size.size), goes[start])
ups, downs, fresh = np.sum((size[start] < line) & (size[went] >= line)), np.sum((size[start] >= line) & (size[went] < line)), np.sum(size[came] < line)
check("Way by way, with whole numbers: ways up = ways down + new ways below the line, as in Agda", went.min() >= 0 and len(set(went)) == len(went) and ups == downs + fresh and fresh > 0, f"{ups} = {downs} + {fresh}")

print("--- 7. Pieces that hang together")


def two_kinds(units, piece=.01, chance=1.):
    """At each size rooms of kind A, that go up, and as many of kind B, that go down. They swap kinds, so that a room keeps its kind for about `units` units of size.

    Gives growth over half the spread^2 for one piece from all ways alike, and over a long time. The latter from the largest eigenvalue of the rule, with a weight e^(s x piece) on each piece."""
    fall, turn, swap = chance * np.exp(-piece), chance * (1 - np.exp(-piece)), chance * piece / units

    def rate(s):
        a = -chance - swap + chance * np.exp(s * piece)                                   # A: goes up, or swaps
        b = -chance - swap + fall * np.exp(-s * piece)                                    # B: goes down, turns into A, or swaps
        return (a + b) / 2 + np.sqrt((a - b) ** 2 / 4 + swap * (swap + turn))

    alike = np.array([[-chance - swap + chance * np.exp(-piece), swap + turn], [swap, -chance - swap + fall * np.exp(piece)]]) @ np.ones(2)   # what comes in less what goes out, if all ways are alike
    h = 1e-4 / max(1, units)
    grow, spread = (rate(h) - rate(-h)) / 2 / h, (rate(h) - 2 * rate(0) + rate(-h)) / h ** 2
    return 2 * (chance - fall) / (piece * (chance + fall)), 2 * grow / spread, np.abs(alike).max()


seen = {u: two_kinds(u) for u in (.002, .2, 2., 20., 200.)}
check("Two kinds of room, one that goes up and one that goes down. All ways alike stays so, and for one piece growth is half of the spread^2", all(abs(x[0] - 1) < 1e-4 and x[2] < 1e-12 for x in seen.values()))
check("Over a long time it is not, if a room keeps its kind for more than a small part of one unit", abs(seen[.002][1] - 1) < .01 and seen[2.][1] > 1.2 and 5 < seen[20.][1] < 7 and seen[200.][1] > 40, ", ".join(f"{u:g} units: {x[1]:.2f}" for u, x in seen.items()))

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
