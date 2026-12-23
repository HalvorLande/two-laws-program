"""Turn 75 (Opus). Can the second route (from C2) do without C3 altogether?

A. If C2 is blurred: one pulse proves nothing, many small changes side by side do. How exact gravity then has to be.
B. Regions: a boost is a shift times a boost about a nearby point. If the latter keeps near things near, every region moves as it should.
C. Free matter obeys that condition. A mixing sideways, invisible to flat cuts, does not.
D. Bookkeeping, two routes.

Run: python -B -X utf8 -W error verification/probes_opus/t075_small_pieces.py
"""
import math

import numpy as np
from scipy.linalg import expm

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(75)

# ---------------------------------------------------------------- A
print("A. If C2 is blurred")
SITES, CUT = 16, 8
hop = -np.diag(np.ones(SITES - 1), 1) - np.diag(np.ones(SITES - 1), -1)
_, waves = np.linalg.eigh(hop)
vacuum = waves[:, : SITES // 2] @ waves[:, : SITES // 2].T


def entropy(c):
    w = np.clip(np.linalg.eigvalsh(c), 1e-15, 1 - 1e-15)
    return float(-np.sum(w * np.log(w) + (1 - w) * np.log(1 - w)))


def generator(c):
    w, q = np.linalg.eigh(c)
    w = np.clip(w, 1e-13, 1 - 1e-13)
    return (q * np.log((1 - w) / w)) @ q.conj().T


K = {c: generator(vacuum[c:, c:]) for c in range(1, SITES)}
S0 = {c: entropy(vacuum[c:, c:]) for c in range(1, SITES)}


def patch(turn):
    """Changes of visible entropy and of the vacuum generator, for every cut, after a small local operation across the cut."""
    state = expm(1j * turn) @ vacuum @ expm(1j * turn).conj().T
    ds = np.array([0.0] + [entropy(state[c:, c:]) - S0[c] for c in range(1, SITES)])
    dk = np.array([0.0] + [float(np.trace((state[c:, c:] - vacuum[c:, c:]) @ K[c]).real) for c in range(1, SITES)])
    return ds, dk


push = np.zeros((SITES, SITES), dtype=complex)
push[CUT - 1, CUT + 1], push[CUT + 1, CUT - 1] = 1j, -1j                       # exchange across the cut between sites of the same kind. Nearest neighbours have no first order here, by symmetry
rate = patch(1e-4 * push)[1][CUT] / 1e-4
bend = lambda size: (patch(size * push)[1] - patch(size * push)[0])[CUT] / size**2
check("one small operation: the generator changes in proportion, the relative entropy only with the square", abs(patch(1e-3 * push)[1][CUT] / 1e-3 / rate - 1) < 0.02 and abs(bend(1e-2) / bend(2e-2) - 1) < 0.05, f"{abs(rate):.2f} x size, {bend(1e-2):.2f} x size^2")
lowest = float(np.sum(np.minimum(np.linalg.eigvalsh(K[CUT]), 0)) - np.trace(vacuum[CUT:, CUT:] @ K[CUT]).real)
check("one pulse: the change that lowers the generator runs out within the entropy that is there", -S0[CUT] <= lowest < 0, f"at most {-lowest:.2f}, entropy {S0[CUT]:.2f}")

routes_ = []


def walk(i, j, track):
    if i == CUT - 1 or j == SITES - 1 - CUT:
        routes_.append(track)
        return
    walk(i + 1, j, track + [(i + 1, j)])
    walk(i, j + 1, track + [(i, j + 1)])


walk(0, 0, [(0, 0)])
longest = max(map(len, routes_))
flat_index = np.array([[t[min(k, len(t) - 1)][0] * SITES + t[min(k, len(t) - 1)][1] for k in range(longest)] for t in routes_])


def full(table, blur):
    values = table.reshape(-1)[flat_index]
    low = values.min(axis=1)
    if blur == 0:
        return float(low.max())
    soft = low - blur * np.log(np.mean(np.exp(-(values - low[:, None]) / blur), axis=1))
    return float(soft.max() + blur * np.log(np.mean(np.exp((soft - soft.max()) / blur))))


def uneven(size, copies, share, blur):
    """How far the full entropy is from answering opposite changes oppositely, for many equal copies side by side along a flat cut."""
    tables = []
    for sign in (1, -1):
        ds, dk = patch(sign * size * push)
        cost = copies * (ds - share * dk)
        table = np.full((SITES, SITES), 0.0)
        for i in range(CUT):
            for j in range(SITES - CUT):
                table[i, j] = cost[CUT - i] - cost[CUT] + cost[CUT + j] - cost[CUT]     # back along the front, or along the other light direction
        tables.append((table, 2 * cost[CUT]))
    return abs(sum(full(t, blur) + edge for t, edge in tables) - 2 * full(np.zeros((SITES, SITES)), blur))


def resolution(x, L, size):
    """Smallest deviation of the strength of gravity from 1 that a blur of the worst kind, the root of the entropy of the whole cut, leaves visible."""
    copies, blur = (L / x) ** 2, L                                             # lengths in units of the blur width of a cut
    background = uneven(size, copies, 1.0, blur) + 2 * blur
    signal = uneven(size, copies, 0.5, 0) / 0.5
    return background / signal


single = [resolution(1.0, 1.0, size) for size in (1e-3, 1e-2, 1e-1)]
check("one pulse at the scale of the blur shows nothing at all", min(single) > 1, f"visible deviation at best {min(single):.1f}")
x = 1e3
many = {L: min(resolution(x, L, size) for size in np.logspace(-9, -1, 65)) for L in (1e6, 1e10, 1e12, 1e14, 1e16)}
check("many equal changes side by side do, once the cut is large enough: the larger the cut, the sharper the test", many[1e6] > 1 > 0.5 > many[1e10] > many[1e12] > many[1e14] > many[1e16] and many[1e16] < 1e-3, ", ".join(f"{L:.0e}: {v:.0e}" for L, v in many.items()))
exponent = math.log(many[1e12] / many[1e16]) / math.log(1e16 / 1e12)
check("the visible deviation falls with the root of the size of the cut, about 20 x / sqrt(L)", abs(exponent - 0.5) < 0.03 and 15 < many[1e16] / (x / math.sqrt(1e16)) < 25, f"exponent {exponent:.3f}, factor {many[1e16] / (x / 1e8):.0f}")


PLANCK, UNIVERSE = 1.6e-35, 8.8e26                                             # metres; width of the blur of a cut taken as one Planck length
reach = math.sqrt(UNIVERSE / PLANCK) / 20 * PLANCK
check("in a room as large as the visible universe, the worst blur leaves the test only distances below some micrometres", 1e-6 < reach < 1e-5, f"{reach * 1e6:.0f} micrometres")


def with_gravity(x, L):
    """The same, but the changes must also keep gravity weak: a layer of energy size/x per area x^2 and extent L."""
    limit = 0.1 * min(1.0, x**3 / L)
    return min(max(size, x**2 / (size * L)) for size in np.logspace(math.log10(limit) - 6, math.log10(limit), 200))


best = {x: min(with_gravity(x, L) for L in np.logspace(math.log10(x), 6 * math.log10(x), 200)) for x in (1e2, 1e4, 1e6)}
slope = math.log(best[1e2] / best[1e6]) / math.log(1e4)
check("with gravity kept weak the limit is about (blur width) / x, for x the distance at which one tests", abs(slope - 1) < 0.05 and all(0.5 < v * x_ < 50 for x_, v in best.items()), ", ".join(f"x = {x_:.0e}: {v:.0e}" for x_, v in best.items()))

# ---------------------------------------------------------------- B
print("\nB. A boost is a shift times a boost about a nearby point")


def boost(s, n):
    m = np.eye(5)
    n = np.asarray(n, float)
    m[0, 0], m[0, 1:4], m[1:4, 0] = math.cosh(s), math.sinh(s) * n, math.sinh(s) * n
    m[1:4, 1:4] += (math.cosh(s) - 1) * np.outer(n, n)
    return m


def shift(a):
    m = np.eye(5)
    m[:4, 4] = a
    return m


light = np.diag([-1.0, 1.0, 1.0, 1.0])
worst = 0.0
for _ in range(50):
    n = rng.normal(size=3)
    n /= np.linalg.norm(n)
    y, s = np.concatenate([[0.0], rng.normal(size=3)]), rng.normal()
    target = (boost(s, n) @ np.append(y, 1))[:4]
    about = shift(y) @ boost(s, n) @ shift(-y)
    turned = boost(s, n)[:4, :4]
    worst = max(worst, np.max(np.abs(boost(s, n) - shift(target - y) @ about)), np.max(np.abs(turned.T @ light @ turned - light)))
check("exactly true for every boost and every point, and the boosts keep the light cone", worst < 1e-12, f"{worst:.0e}")


def farthest(s, r, steps=400):
    """In a lab that accelerates about the point y, light at distance d along the acceleration runs at speed d. Follow it in all directions."""
    turn = np.linspace(0, 2 * np.pi, 73)[:-1]
    place = r * np.stack([np.cos(turn), np.sin(turn)])
    for _ in range(steps):
        out = place / np.linalg.norm(place, axis=0)
        place = place + s / steps * np.abs(place[0]) * out
    return np.max(np.linalg.norm(place, axis=0))


grown = [farthest(0.8, r) / r for r in (1.0, 1e-2, 1e-4)]
check("in an accelerated lab, light from a small ball around y stays within e^s times its radius", max(grown) <= math.exp(0.8) and max(grown) - min(grown) < 1e-12, f"factor {grown[0]:.3f}, limit {math.exp(0.8):.3f}")


def weak_field_size(r, s, kappa):
    """Only weak fields allowed: acceleration x size <= kappa. Size after boost s: rho = r + s / g with g = kappa / rho."""
    rho = r
    for _ in range(4000):
        rho = r + s * rho / kappa
    return rho


sizes = [weak_field_size(r, 0.02, 0.1) for r in (1.0, 1e-3, 1e-6)]
check("weak fields are enough for small boosts: the size still shrinks to zero with the ball", all(abs(v / r - 1 / (1 - 0.2)) < 1e-9 for v, r in zip(sizes, (1.0, 1e-3, 1e-6))))
sideways = np.linspace(0, 1, 201)
edge = 1.0 + 0.3 * np.sin(2 * np.pi * sideways) + 0.1 * np.cos(6 * np.pi * sideways)
slack = []
for r in (1e-1, 1e-2, 1e-3):                                                   # wavy region behind the edge, built from balls of radius r; each lands within r e^s of its target
    reach = [np.min(math.exp(0.5) * edge[np.abs(sideways - z) <= r * math.exp(0.5)]) - r * math.exp(0.5) for z in sideways]
    slack.append(np.max(math.exp(0.5) * edge - np.array(reach)))
check("so a region with a wavy edge moves to the wavy region it should, with an error that vanishes with the balls", slack[0] > slack[1] > slack[2] and slack[2] < 5e-3 and np.all(np.array(slack) > 0), ", ".join(f"{v:.0e}" for v in slack))

# ---------------------------------------------------------------- C
print("\nC. Free matter obeys the condition, sideways mixing does not")
GRID, BOX = 384, 24.0
axis = (np.arange(GRID) - GRID // 2) * BOX / GRID
X, Y = np.meshgrid(axis, axis, indexing="ij")
px, py = np.meshgrid(*(2 * np.pi * np.fft.fftfreq(GRID, BOX / GRID),) * 2, indexing="ij")
radius = np.sqrt(X**2 + Y**2)
R0 = 2.0
ball = np.where(radius < R0, np.exp(-1 / np.clip(1 - (radius / R0) ** 2, 1e-9, None) * 2), 0)
MASS = 0.7
freq = np.sqrt(px**2 + py**2 + MASS**2)
start = np.fft.fft2(ball)


def boosted(s):
    """Field of the ball, seen on the snapshot tilted by s about y = 0, at the lab's own distances."""
    out = np.zeros_like(ball)
    for i, along in enumerate(axis):
        t, where = along * math.sinh(s), along * math.cosh(s)
        line = np.sum(start * np.cos(freq * t) * np.exp(1j * px * (where - axis[0])), axis=0) / GRID
        out[i] = np.fft.ifft(line).real
    return out


after = boosted(0.5)
outside = lambda f, r: np.sum(f[radius > r] ** 2) / np.sum(f**2)
check("a boost about y keeps free matter near y", outside(after, R0 * math.exp(0.5)) < 1e-6 and outside(after, 0.8 * R0) > 1e-7, f"share outside {outside(after, R0 * math.exp(0.5)):.0e}")
mixed = np.fft.ifft2(np.fft.fft2(after) * np.exp(1j * 3.0 * np.sin(py) ** 3 + 0j)).real
profile = lambda f: np.sum(f**2, axis=1) / np.sum(f**2)
kept = np.max(np.abs(profile(mixed) - profile(after))) / np.max(profile(after))
check("a mixing sideways leaves every flat cut of this direction alone, but throws matter far away from y", kept < 1e-9 and outside(mixed, R0 * math.exp(0.5)) > 1e-3, f"profile changed by {kept:.0e}, share outside {outside(mixed, R0 * math.exp(0.5)):.0e}")

# ---------------------------------------------------------------- D
print("\nD. Bookkeeping")
premises = ["Q", "L0", "N", "C1", "C2", "C3", "V1", "V2", "V3"]
main = {
    1: (["Q", "N"], "theorem"), 2: (["L0", "N"], "Agda"), 3: (["Q", "L0", "N"], "Agda"), 4: (["L0", "V1"], "Agda"),
    5: (["Q", "C1", "C3", "V1", "V2", "V3", "weak", "vac"], "paper"), 6: ([5, "mix"], "paper"), 7: ([5], "paper"), 8: ([6, "V1", "V2", "room"], "paper"),
    9: ([11, "V3", "short", "parts"], "theorem"), 10: ([5, 8, "V1", "vac"], "paper"), 11: ([10, "V1", "V3"], "paper"),
    12: ([7, 8], "estimate"), 13: ([11, 12, "C1", "V3", "short", "parts"], "theorem"), 14: (["L0", 7, "on", "mass"], "estimate"), 15: ([6, 7], "paper"), 16: (["C1", 8], "paper"),
    17: (["C1", "C2", "fair"], "estimate"), 18: (["N", "C2", "V3"], "paper"), 19: (["L0", "C2", "closed"], "Agda"), 20: ([13, "V3", "alpha"], "estimate"),
}
second = dict(main)
second[5] = (["Q", "C1", "C2", "V1", "V2", "V3", "weak", "vac", "room", "two", "cheap"], "paper")
second[7] = ([5, 6], "paper")
second[10] = ([5, 7, 8, "V1", "vac", "parts", "lift"], "paper")


def roots(k, table, seen=()):
    if k in seen:
        raise ValueError(f"circular: {seen + (k,)}")
    return {k} if k not in table else set().union(*(roots(q, table, seen + (k,)) for q in table[k][0]))


routes = [{k: roots(k, table) for k in table} for table in (main, second)]
falls = lambda *gone: [k for k in main if all(set(gone) & r[k] for r in routes)]
for name in premises:
    print(f"      without {name:2s}: {len(falls(name)):2d} of {len(main)} fall: {', '.join(map(str, falls(name)))}")
check("not circular, and no premise of the first route is idle", set(premises) <= set().union(*routes[0].values()))
check("the second route does not use C3: without it nothing falls", falls("C3") == [] and "C3" not in set().union(*routes[1].values()))
check("without C2 only 17 to 19 fall, without both 5 to 20", falls("C2") == [17, 18, 19] and falls("C2", "C3") == list(range(5, 21)))
extra = sorted(set().union(*routes[1].values()) - set().union(*routes[0].values()))
check("the second route needs three conditions of its own", extra == ["cheap", "lift", "two"], ", ".join(extra))

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
