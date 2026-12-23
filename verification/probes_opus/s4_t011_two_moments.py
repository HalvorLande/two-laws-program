"""Sprint 4, turn 11. Rooms at different moments, and a correction of turn 19 of Sprint 3.

Part 1  Correction: a geometry beside matter makes every wave hum, and the long ones most.
Part 2  Why: a geometry that is a thing of its own cannot share anything with empty space.
Part 3  The same room at two moments: the area of its edge does not change, and does not spread.
Part 4  Rooms of different viewpoints at different moments: one function gives all areas.
Part 5  Areas at different moments do not commute, but the misfit is bounded. How unsharp an area is.

Run:  python -B -X utf8 -W error s4_t011_two_moments.py [seed]
"""
import sys
from pathlib import Path

import numpy as np
from scipy.linalg import expm

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []
pi, norm, dag = np.pi, np.linalg.norm, lambda m: m.conj().T
com = lambda a, b: a @ b - b @ a


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


few = lambda xs, f=".1e": ", ".join(format(float(x), f) for x in xs)

print("--- 1. Correction of Sprint 3, turn 19")
text = (Path(__file__).resolve().parent / "s3_t013_one_world.py").read_text(encoding="utf-8")
exec(compile(text[text.index("def couple("):text.index("sizes = [4, 6, 8, 10]")], "turn 13", "exec"))
ripple = lambda n: 0 if n % 2 else 2. if n == 0 else -2 * (-1) ** (n // 2) / (n * n - 1)
share = lambda l: (ripple(l) - ripple(l + 2)) / pi                      # as in turn 19: the kink at the edge, sorted by pattern
wave = lambda l, t: np.where(np.sin(t) > 1e-9, np.sin((l + 1) * t) / np.maximum(np.sin(t), 1e-9), (l + 1) * np.cos(t) ** l)


def energy(w, f):
    v, V = np.linalg.eigh(w.X[3])
    F = (V * f(np.clip(v, -1, 1))) @ dag(V)
    return (F * w.e + w.e[:, None] * F) / 2


BLUR = 8                                                                # Planck lengths. The room has the radius BLUR x L


def hum(L, blur=BLUR):
    """Odds that a wave which should be empty is not, by its energy, from long to short: one moment, by pattern, and one moment against all moments."""
    w = World(L)
    up = w.e > 0
    shells = np.unique(np.round(w.e[up], 6))
    assert shells[0] == 1.5 and abs(shells[-1] - L - 1.5) < 1e-9
    many = np.array([(abs(w.e[up] - q) < 1e-4).sum() for q in shells])
    beat = np.round(w.e[up][None, :] - w.e[~up][:, None]).astype(int)   # the frequency of a pair
    pattern = list(range(2, 2 * L + 1, 2))
    weight = np.array([2 * pi ** 4 * share(l) ** 2 for l in pattern])
    area = pi * (blur * L) ** 2
    pairs = {}
    for l in pattern:
        E = abs(energy(w, lambda v: wave(l, np.arccos(v)))[~up][:, up]) ** 2 * (l + 1) ** 2 / (2 * pi ** 2)
        for nu in np.unique(beat):
            s = (E * (beat == nu)).sum(0)
            if s.sum() > 1e-10:
                pairs[l, int(nu)] = np.array([s[abs(w.e[up] - q) < 1e-4].mean() for q in shells])
    spread = np.array(pattern) ** 3.
    spread *= area / (weight @ spread)
    one = sum(s / (4 * spread[pattern.index(l)]) for (l, nu), s in pairs.items())
    by_pattern = np.array([sum(s[0] for (k, nu), s in pairs.items() if k == l) / (4 * spread[pattern.index(l)]) for l in pattern])
    # Patterns finer than about L do not fit in this world. The rest is compared for one moment and for all of them.
    clean = {q: s for q, s in pairs.items() if q[0] <= L + 2}
    assert all(nu > l + 1 for l, nu in clean)
    ls = sorted({l for l, _ in clean})
    v = np.array([weight[pattern.index(l)] for l in ls])
    once = sum(s * (v @ np.array(ls) ** 3.) / (4 * area * l ** 3) for (l, nu), s in clean.items())
    fair = lambda l, nu: (l * (l + 2)) ** 2 / (nu ** 2 - (l + 1) ** 2)  # the share that looks the same to moving viewpoints, in the small
    c = area / sum(weight[pattern.index(l)] * fair(l, nu) for l, nu in clean)
    always = sum(2 * s / (4 * c * fair(l, nu)) for (l, nu), s in clean.items())
    dense = 2 * (many * one * shells).sum() / (2 * pi ** 2 * (blur * L) ** 4)      # energy of the hum in each volume, in Planck units, with antimatter
    each = np.array([sum(many * shells @ s for (k, nu), s in pairs.items() if k == l) / 4 for l in pattern])
    least = 2 * np.sqrt(each * weight).sum() ** 2 / area / (2 * pi ** 2 * (blur * L) ** 4)   # the same with the best share for each pattern
    for _ in range(20):                                                # no other share does better
        q = np.exp(rng.normal(size=len(pattern)))
        assert 2 * (each / q).sum() * (weight @ q) / area / (2 * pi ** 2 * (blur * L) ** 4) >= least * (1 - 1e-9)
    return one, by_pattern, once[0], always[0], dense, least


sizes = [4, 6, 8, 10]
table = {L: hum(L) for L in sizes}
longest, finest = [table[L][0][0] for L in sizes], [table[L][0][-1] for L in sizes]
check("In turn 19 I read the list of waves backwards. The long waves are disturbed most, and the finest least", all(a > 5 * b for a, b in zip(longest, finest)), f"longest {few(longest)}; finest {few(finest)}")
top = table[10][1]
check("A long wave is disturbed by the finer patterns of the geometry, not by the longest ones", top[2:].sum() > 5 * top[:2].sum(), "by pattern, l = 2 to 20: " + few(top, ".0e"))
finer = [hum(6, b) for b in (8, 16, 32)]
check("The disturbance falls with the square of the blur in Planck lengths", all(3.99 < a[0][0] / b[0][0] < 4.01 for a, b in zip(finer, finer[1:])), few([f[0][0] for f in finer]))
slope = np.polyfit(np.log(sizes), longest, 1)
ours = np.polyval(slope, np.log(1e61 / BLUR))
check("In a room like ours, with a blur of 8 Planck lengths, long waves would hum with odds of a few per cent", .01 < ours < .2, f"about {ours:.2f}, if the logarithm goes on")
PLANCK, DARK, SEEN = 1.616e-35, 1.16e-123, 1e-19                        # metres; dark energy in Planck units; the finest waves used in colliders, in metres
dense = [table[L][5] * BLUR ** 6 for L in sizes]
need = [(d / DARK) ** (1 / 6) * PLANCK for d in dense]
check("The hum has energy. For a room as empty as ours the blur must be thousands of times coarser than waves we have already used, however the spread is shared out. So that geometry is not the one we live in",
      all(q > 1e3 * SEEN for q in need) and max(need) / min(need) < 1.5 and abs(finer[0][4] / finer[1][4] / 64 - 1) < .01, f"blur at least {few(need)} m, against {SEEN:.0e} m; share of turn 19 / best share {table[10][4] / table[10][5]:.1f}")
loose = np.sqrt((need[-1] / SEEN) ** 6)
check("One way out remains: areas far less sharp than their root", 1e11 < loose < 1e14, f"{loose:.0e} times. Then the hum is out of reach of this argument, but not of part 2")
ratio = [table[L][3] / table[L][2] for L in sizes]
check("For all moments instead of one it gets worse, and the more so the larger the world", ratio[0] > 1.5 and all(b > a for a, b in zip(ratio, ratio[1:])), "times " + few(ratio, ".1f"))

print("--- 2. A geometry that is a thing of its own")


def shared_by_all(n):
    """One quantum of matter and one of the geometry, n levels each. Which states look the same after every move of a light ray?"""
    r = np.arange(n) + .5                                               # energies of the levels
    up = np.diag(r[:-1] + .5, -1)                                       # one step up
    I = np.eye(n)
    moves = [np.kron(np.diag(r), I) - np.kron(I, np.diag(r)), np.kron(up, I) - np.kron(I, up.T), np.kron(up.T, I) - np.kron(I, up)]
    inner = np.array([a < n - 1 and b < n - 1 for a in range(n) for b in range(n)])   # not asked at the last level
    M = np.concatenate([m[inner] for m in moves])
    M = np.vstack([M, np.eye(n * n)[-1]])                               # the last level of both is reached by no question, so it is left out
    s = np.linalg.svd(M)
    return [v.conj().reshape(n, n) for v in s[2][int((s[1] > 1e-9 * s[1][0]).sum()):]]


found = {n: shared_by_all(n) for n in (6, 12, 24)}
inside = {}
for n, states in found.items():
    best = states[0]
    d = abs(np.diag(best))[:-1]
    inside[n] = (len(states), abs((best - np.diag(np.diag(best)))[:-1, :-1]).max(), d.max() / d.min(), d[0] ** 2 / (d ** 2).sum() * (n - 1))
check("One quantum of matter and one of the geometry can be tied so that every move leaves the pair alone in one way only: every level has the same odds", all(v[0] == 1 and v[1] < 1e-9 and abs(v[2] - 1) < 1e-9 for v in inside.values()), "; ".join(f"{n} levels: {v[0]} way" for n, v in inside.items()))
check("So each level gets 1/(number of levels), and with endlessly many levels there is no such state", all(abs(v[3] - 1) < 1e-9 for v in inside.values()), "odds " + few([1 / (n - 1) for n in inside], ".3f"))
n_ = 1e-3
check("If every wave hums with the same small odds, the state gets further and further from the empty one, the more waves there are", (1 - n_) ** 1e2 > .9 and (1 - n_) ** 1e4 < 1e-4, f"what is left of the empty state: {few([(1 - n_) ** k for k in (1e2, 1e3, 1e4)], '.0e')} for 10^2, 10^3, 10^4 waves")
print("--- 3. The same room at two moments")
light = lambda N: np.arange(-N + .5, N)                                 # waves of light that all run the same way round a circle. Negative ones are filled


def weight_of(c, w, top):
    """The cost of the room between c - w and c + w: 2 pi (cos(t - c) - cos w)/sin w, zero outside. As a sum of waves."""
    n = np.arange(-top, top + 1)
    I = lambda m: np.where(m == 0, 2 * w, 2 * np.sin(m * w) / np.where(m == 0, 1, m))
    return ((I(n - 1) + I(n + 1)) / 2 - np.cos(w) * I(n)) / np.sin(w) * np.exp(-1j * n * c)


def cost(f):
    N = (len(f) - 1) // 4
    r = light(N)
    return f[(r[:, None] - r[None, :]).astype(int) + 2 * N] * (r[:, None] + r[None, :]) / 2


drift = []
for N in (32, 64, 128):
    f, g = weight_of(0, pi / 2, 2 * N), weight_of(pi, pi / 2, 2 * N)
    K, flow = cost(f), cost(f - g)                                      # the room, and the flow of its viewpoint: the room minus the other side
    r = light(N)
    lump = np.exp(-(r - 6) ** 2 / 18) * np.exp(1j * r * .4)
    lump /= norm(lump)
    later = expm(-1j * .15 * flow) @ lump
    crossing = cost(weight_of(1, pi / 2, 2 * N))
    val = lambda A, v: np.vdot(v, A @ v).real
    drift.append((abs(val(K, later) - val(K, lump)) / val(K, lump), abs(val(crossing, later) - val(crossing, lump)) / val(K, lump)))
check("What a room costs does not change in the time of its own viewpoint, the better the finer the waves. So the area does not change either", drift[-1][0] < 1e-3 and drift[-1][0] < drift[0][0] and drift[-1][1] > .05, f"own room {few([d[0] for d in drift])}; a crossing room {few([d[1] for d in drift])}")
first = [abs(cost(np.array([1. if k == q else 0. for k in range(-2 * 16, 2 * 16 + 1)]))[light(16) > 0][:, light(16) < 0]).sum() for q in (0, 1, 2, 3)]
check("The patterns that could drift are the first ones, and they are the moves of the room itself. They leave empty space alone, so nobody can tell (1a)", first[0] == 0 and first[1] == 0 and first[2] > 0, few(first, ".1f"))

print("--- 4. Rooms at different moments")
mass = 1.3
draw = lambda: [(rng.normal(), rng.uniform(-1, 1), rng.uniform(0, 2 * pi)) for _ in range(5)]
waves, elsewhere = draw(), draw()


def wavy(u, v, which):
    f = fu = fv = 0
    for a, y, ph in which:
        ku, kv = mass / 2 * np.exp(y), mass / 2 * np.exp(-y)
        f, fu, fv = f + a * np.cos(ku * u + kv * v + ph), fu - a * ku * np.sin(ku * u + kv * v + ph), fv - a * kv * np.sin(ku * u + kv * v + ph)
    return f, fu, fv


def field(u, v, p=None, q=None):
    """Matter with a mass, on a line. u and v run along the two directions of light. Returns the energy densities uu, vv, uv.
    With p different from q: what ties two alternatives together when matter is in two places at once."""
    (f, fu, fv), (g, gu, gv) = wavy(u, v, p or waves), wavy(u, v, q or p or waves)
    return fu * gu, fv * gv, mass ** 2 * f * g / 4


def carry(path, law=1., steps_=4000, p=None, q=None):
    """Carry the area and its two slopes along a path. The law: slopes change by - uu, - vv, + uv."""
    u, v, A, Au, Av = 0., 0., 0., 0., 0.
    for U, V in path:
        du, dv = (U - u) / steps_, (V - v) / steps_
        s = (np.arange(steps_) + .5)
        uu, vv, uv = field(u + s * du, v + s * dv, p, q)
        uv = law * uv
        gu, gv = -uu * du + uv * dv, uv * du - vv * dv
        Su, Sv = Au + np.cumsum(gu) - gu / 2, Av + np.cumsum(gv) - gv / 2
        A += (Su * du + Sv * dv).sum()
        Au, Av, u, v = Au + gu.sum(), Av + gv.sum(), U, V
    return np.array([A, Au, Av])


end = (2.2, 1.7)
paths = [[end], [(2.2, 0), end], [(0, 1.7), end], [(-1, 2), (3, .5), end]]
good = np.array([carry(p) for p in paths])
bad = np.array([carry(p, law=.8) for p in paths])
check("Areas of edges at different moments come from one function. It does not matter through which moments one goes", np.ptp(good, 0).max() < 1e-5 * abs(good).max(), f"four ways differ by {np.ptp(good, 0).max():.0e}")
check("That is because energy is kept. If a fifth of the pressure is left out, the ways disagree", np.ptp(bad, 0).max() > .02 * abs(good).max(), f"{np.ptp(bad, 0).max():.2f}")

two = [np.array([carry(k, p=p, q=q) for k in paths]) for p, q in ((elsewhere, elsewhere), (waves, elsewhere))]
check("Matter in two places at once: each alternative has its own geometry, and what ties them together fits as well. So it is one question with two answers, not two geometries laid side by side",
      all(np.ptp(t, 0).max() < 1e-5 * max(1, abs(t).max()) for t in two) and abs(two[0][0, 0] - good[0, 0]) > .01, f"four ways differ by {few([np.ptp(t, 0).max() for t in two], '.0e')}; the areas differ by {abs(two[0][0, 0] - good[0, 0]):.2f}")


def seen(u0, v0):
    """The area at the edge (u0, v0), from what lies beyond it on the right: far value minus the cost, on the light front."""
    A, Au, Av = carry([(u0, v0)])
    x = np.linspace(u0, 4., 20001)
    uu = field(x, np.full_like(x, v0))[0]
    far = carry([(u0, v0), (4., v0)])
    h = x[1] - x[0]
    mid = (uu[1:] + uu[:-1]) / 2
    room = ((x[1:] + x[:-1]) / 2 - u0) @ mid * h
    return A, far[0] - far[1] * (4. - u0) - room


pairs_ = [seen(*rng.uniform(-1, 2, 2)) for _ in range(6)]
check("At every edge, at every moment: area = what the far end reads, minus the energy in the room times its distance from the edge", max(abs(a - b) for a, b in pairs_) < 1e-4, f"six edges, largest misfit {max(abs(a - b) for a, b in pairs_):.0e}")

print("--- 5. How unsharp")


def between(f, g):
    """What is open about a room in empty space (f = g), and by how much two rooms fail to commute there."""
    N = (len(f) - 1) // 4
    r = light(N)
    a, b = cost(f), cost(g)
    return np.sum(a[r < 0][:, r > 0] * b[r > 0][:, r < 0].T)


N = 256
big = [abs(between(weight_of(0, w, 2 * m), weight_of(0, w, 2 * m))) for w in (pi / 2, .6) for m in (64, 128, 256)]


def misfit_by_edges(c, w, d, z):
    """How much two rooms fail to commute in empty space, read off at the edges of the first: only the slope and the height of the second there matter."""
    near = lambda t: (t - d + pi) % (2 * pi) - pi
    slope_ = lambda t: -2 * pi * np.sin(near(t)) / np.sin(z) * (abs(near(t)) < z)
    height = lambda t: 2 * pi * (np.cos(near(t)) - np.cos(z)) / np.sin(z) * (abs(near(t)) < z)
    return abs(slope_(c - w) + slope_(c + w) - (height(c + w) - height(c - w)) / np.tan(w)) / 12


some = [(0, pi / 2, .3, pi / 2), (0, pi / 2, 1.5, pi / 2), (0, 1., .5, 1.3), (.4, .7, 1., 2.), (0, 2.2, 1.7, .9)]
gap = [2 * abs(between(weight_of(c, w, 2 * N), weight_of(d, z, 2 * N)).imag) for c, w, d, z in some]
check("Areas at different moments do not commute where the light from one edge meets the other room. But the misfit is bounded. It is set by the edges, while the area itself is the less sharp the finer the waves",
      all(abs(g - misfit_by_edges(*q)) < .03 for g, q in zip(gap, some)) and max(gap) > .3 and big[2] - big[1] > .05 and big[1] - big[0] > .05, f"misfit {few(gap, '.3f')} against {few([misfit_by_edges(*q) for q in some], '.3f')}; spread^2 {few(big[:3], '.2f')} for 64, 128, 256 waves")
crowd = [cost(weight_of(rng.uniform(0, 2 * pi), rng.uniform(.4, 2.5), 128)) for _ in range(40)]
r_ = light(64)
cross = [a[r_ < 0][:, r_ > 0] for a in crowd]
both = np.array([[np.sum(a.conj() * b) for b in cross] for a in cross])  # what the areas of 40 rooms at 40 moments share in empty space
sharp = np.sqrt(np.diag(both).real)
floor = abs(both.imag) / np.outer(sharp, sharp)                        # 1 would mean: as sharp as the misfit allows
check("40 rooms at 40 moments: no pair comes near the limit that the misfit sets. So the misfit asks for nothing that empty space does not already have", .05 < floor.max() < .7, f"at most {floor.max():.2f} of it")


class Rays_:
    def __init__(self, L, lam):
        nu = np.arange(lam + .5, L + 1.6)
        n, i = len(nu), np.arange(len(nu))
        X = np.zeros((2 * n, 2 * n))
        a = .5 * np.sqrt(1 - lam ** 2 / (nu[:-1] + .5) ** 2)
        for o in (0, n):
            X[o + i[:-1], o + i[1:]] = X[o + i[1:], o + i[:-1]] = a
        X[i, n + i] = X[n + i, i] = lam / (2 * (nu ** 2 - .25))
        self.e = np.concatenate([nu, -nu])
        self.w, self.U = np.linalg.eigh(X)


def open_and_unsharp(L):
    S = V = 0
    for lam in range(1, L + 2):
        r = Rays_(L, lam)
        U = r.U[:, r.w > 0]
        p = np.clip(np.linalg.eigvalsh(U[r.e < 0].T @ U[r.e < 0]), 1e-14, 1 - 1e-14)
        k = np.log((1 - p) / p)
        S += 2 * lam * -(p * np.log(p) + (1 - p) * np.log(1 - p)).sum()
        V += 2 * lam * (p * (1 - p) * k ** 2).sum()
    return S, V


ratio = []
for L in (8, 16, 32, 64):
    S, V = open_and_unsharp(L)
    ratio.append((S / (L + 1.5) ** 2, V / S))
check("In three dimensions: the spread^2 of what a room costs is a fixed part of its openness, however large the room. So 'spread = root of the area' need not be put in, up to that number", abs(ratio[-1][1] / ratio[0][1] - 1) < .05 and abs(ratio[-1][0] / ratio[-2][0] - 1) < .05, f"spread^2 / openness {few([v for _, v in ratio], '.2f')}; openness / size^2 {few([s for s, _ in ratio], '.2f')}")
off = np.sqrt(ratio[-1][1] / 4 / pi)
check("Then the radius of the edge is unsharp by less than one Planck length, however large the room, and however long one waits", off < 1, f"{off:.2f} Planck lengths. The feared root(Planck length x time) would be 10^-4 m for our room, in which light needs 10^10 years")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
