"""Sprint 4, turn 15. One finite world in which every edge is as unsharp as Einstein's equation wants.

Part 1  Gemini's world of turn 14 has the right number for one edge only. Tilt the edge, and it is lost.
Part 2  The same with two fields instead of one: all edges are alike.
Part 3  Edges that move. They are right up to one per cent, and the better the larger the world.
Part 4  Two kinds of matter, one on each side of the number. A mix is right.

Run:  python -B -X utf8 -W error s4_t015_all_edges.py [seed]
"""
import sys
from pathlib import Path

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []
pi, norm, dag = np.pi, np.linalg.norm, lambda m: m.conj().T
com = lambda a, b: a @ b - b @ a


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


few = lambda xs, f=".2f": ", ".join(format(float(x), f) for x in xs)
text = (Path(__file__).resolve().parent / "s3_t013_one_world.py").read_text(encoding="utf-8")
exec(compile(text[text.index("def couple("):text.index("sizes = [4, 6, 8, 10]")], "Sprint 3, turn 13", "exec"))


def count(p):
    """Openness, spread^2, third moment and the cheapest alternative, from the odds of the waves."""
    p = np.clip(p, 1e-15, 1 - 1e-15)
    k = np.log((1 - p) / p)
    return np.array([-(p * np.log(p) + (1 - p) * np.log(1 - p)).sum(), (p * (1 - p) * k ** 2).sum(), (p * (1 - p) * (1 - 2 * p) * k ** 3).sum(), np.log1p(np.exp(-abs(k))).sum()])


factor = lambda c: c[1] / c[0]                                          # spread^2 / openness. Einstein wants 1
third = lambda c: c[2] / 6 * c[0] ** 2 / c[1] ** 3                      # Einstein wants 5/8
runs_out = lambda c: (c[0] - c[3]) / c[0]                               # Einstein: 0.38
of = lambda P, sea: count(np.linalg.eigvalsh(dag(P) @ sea @ P))

print("--- 1. One field")
L = 8
w = World(L)
n = w.size
nu = abs(w.e)
gap = lambda m, nu, L: np.where(nu > L / 2, m * ((nu - L / 2) / (L / 2)) ** 2, 0.)          # Gemini's: only waves shorter than L/2


def filled(H):
    e, V = np.linalg.eigh(H)
    return V[:, e < 0] @ dag(V[:, e < 0])


join = w.X[3] * (abs(w.e[:, None] + w.e[None, :]) < 1e-6)               # the part of the place that joins +nu and -nu
U, s, Vh = np.linalg.svd(join)
join = (U * (s > 1e-9)) @ Vh                                           # the same with strength one. This is how the gap is put in there
root = np.sqrt(gap(8., nu, L))
H1 = np.diag(w.e) + root[:, None] * join * root[None, :]
sea1 = filled(H1)
ways_ = [[0, 0, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0]]
one = [factor(of(w.patch(y), sea1)) for y in ways_]
check("Gemini's world: the edge round the pole has one number, the edge that is tilted by 45 or 90 degrees has others", one[0] > 1.1 * one[1] > 2 * one[2], few(one, ".3f"))
check("The gap respects turns about the pole, but not shifts of the pole", max(norm(com(H1, t)) for t in w.T) < 1e-9 and max(norm(com(H1, t)) for t in w.N) > 10)
hand = sum(a @ b for a, b in zip(w.T, w.N))
off = hand - np.diag(np.diag(hand))
h = np.real(np.diag(hand))
check("It cannot be mended with one field. Waves with energy +nu and -nu turn in different ways: they have opposite handedness, so nothing that respects all turns can join them",
      norm(off) < 1e-9 and np.allclose(h, np.sign(w.e) * nu * h[np.argmax(w.e)] / w.e.max()) and abs(h).min() > .1, f"handedness of the longest waves {h[w.e == 1.5][0]:+.2f} and {h[w.e == -1.5][0]:+.2f}")

print("--- 2. Two fields, left and right")


def sea2(m, e=w.e, L=L):
    """Left field with energy D, right field with energy -D, joined by the gap. Each wave of D is joined with the same wave of the other field."""
    q = gap(m, abs(e), L)
    E = np.sqrt(e ** 2 + q ** 2)
    return np.block([[np.diag((1 - e / E) / 2), np.diag(-q / E / 2)], [np.diag(-q / E / 2), np.diag((1 + e / E) / 2)]])


twice = lambda m: np.kron(np.eye(2), m)


def tune(f, lo, hi):
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) < 1 else (lo, mid)
    return mid


def sector(L, lam):
    nu = np.arange(lam + .5, L + 1.6)
    k = len(nu)
    i = np.arange(k)
    X = np.zeros((2 * k, 2 * k))
    a = .5 * np.sqrt(1 - lam ** 2 / (nu[:-1] + .5) ** 2)
    for o in (0, k):
        X[o + i[:-1], o + i[1:]] = X[o + i[1:], o + i[:-1]] = a
    X[i, k + i] = X[k + i, i] = lam / (2 * (nu ** 2 - .25))
    e = np.concatenate([nu, -nu])
    v, U = np.linalg.eigh(X)
    return e, U[:, v > 0]


def odds2(m, L):
    """All odds of a room in the world with two fields, with how many waves have them."""
    out = []
    for lam in range(1, L + 2):
        e, U = sector(L, lam)
        P = twice(U)
        out.append((2 * lam, np.linalg.eigvalsh(P.T @ sea2(m, e, L) @ P)))
    return out


total = lambda rows: sum(d * count(p) for d, p in rows)
m8 = tune(lambda m: factor(total(odds2(m, L))), 0, 40)
sea8 = sea2(m8)
turned = [rng.normal(size=4) for _ in range(3)]
all_ = [of(twice(w.patch(y)), sea8) for y in ways_ + turned]
check("Two fields: every edge has the factor one, whichever way it faces", max(abs(factor(c) - 1) for c in all_) < 1e-6 and np.ptp([c[0] for c in all_]) < 1e-6, f"six edges, {few([factor(c) for c in all_], '.6f')}, gap {m8:.2f}")
D2 = np.block([[np.diag(w.e), np.diag(gap(m8, nu, L))], [np.diag(gap(m8, nu, L)), -np.diag(w.e)]])
check("Its energy respects all turns and shifts of the pole", max(norm(com(D2, twice(t))) for t in w.T + w.N) < 1e-9)
grow = {}
for K in (8, 16, 24):
    m = tune(lambda m: factor(total(odds2(m, K))), 0, 60)
    grow[K] = (m, total(odds2(m, K)))
check("It works for larger worlds too, with a gap that grows with the finest wave", all(abs(factor(c) - 1) < 1e-6 for _, c in grow.values()) and grow[24][0] > grow[16][0] > grow[8][0], "; ".join(f"L = {K}: gap {m:.1f}, openness {c[0]:.0f}" for K, (m, c) in grow.items()))
thirds = [third(c) for _, c in grow.values()]
check("At third order it lies below Einstein's 5/8 for these sizes", all(t < .6 for t in thirds), few(thirds, ".3f") + "; the ways run out at " + few([runs_out(c) for _, c in grow.values()]) + " of the openness")


def ways(rows, at, sharp=.5):
    """Log of the number of ways with total cost 'at'. rows: (cost, how many)."""
    s = np.linspace(-3, 3, 3001)
    logs = tot = 0
    for c, d in rows:
        if abs(c) < 30:
            o = 1 / (1 + np.exp(c))
            logs, tot = logs + d * np.log(1 - o + o * np.exp(1j * s * c)), tot + d * np.log1p(np.exp(-c))
    P = np.exp(logs - s ** 2 * sharp ** 2 / 2 - 1j * s * (at - tot + sharp ** 2)).sum().real * (s[1] - s[0]) / (2 * pi)
    return at + sharp ** 2 / 2 + np.log(P)


K = 24
S, W, k3, _ = grow[K][1]
rows = [[c, d] for d, p in odds2(grow[K][0], K) for c in np.log((1 - np.clip(p, 1e-15, 1 - 1e-15)) / np.clip(p, 1e-15, 1 - 1e-15))]
lumps = []
for want in (12, 20, 28):
    j = min(range(len(rows)), key=lambda i: abs(rows[i][0] - want))
    rest = [[c, d - (i == j)] for i, (c, d) in enumerate(rows)]
    c = rows[j][0]
    here = S - np.log1p(np.exp(-c))
    lumps.append((c, ways(rest, here) - ways(rest, here - c)))
guess = lambda c: c ** 2 / (2 * W) + k3 * c ** 3 / (6 * W ** 3) - k3 * c / (2 * W ** 2)       # the last part is the logarithm of a finite room
check("A lump takes away its cost and then cost^2 / (2 x openness), counted way by way, with the third order and the logarithm of a finite room", all(abs((g - c) - guess(c)) < .05 * guess(c) + .01 for c, g in lumps), f"openness {S:.0f}; beyond the cost, counted / expected: " + "; ".join(f"cost {c:.0f}: {g - c:.2f} / {guess(c):.2f}" for c, g in lumps))

print("--- 3. Edges that move")


def push(k, s):
    e, V = np.linalg.eigh(k)
    return (V * np.exp(-1j * s * e)) @ dag(V)


sea0 = np.diag((w.e < 0) * 1.)
P0 = w.patch([0, 0, 0, 1])
speeds = (.1, .3, .6)
plain = [factor(of(push(w.k[0], s) @ P0, sea0)) for s in speeds]
base = factor(of(P0, sea0))
check("In the plain world of Sprint 3 the empty state is left alone by every boost, exactly. So an edge that moves has the same number as one at rest", max(norm(com(w.k[i], sea0)) for i in range(4)) < 1e-9 and max(abs(x - base) for x in plain) < 1e-9, f"{base:.3f}")


def moving(L, w):
    """Two fields with the gap that gives the factor one. Factors of three edges that move, and what a moving viewpoint notices in each wave."""
    nu = abs(w.e)
    m = tune(lambda m: factor(total(odds2(m, L))), 0, 40)
    sea, g = sea2(m, w.e, L), np.diag(gap(m, nu, L))
    D = np.block([[np.diag(w.e), g], [g, -np.diag(w.e)]])
    assert norm(com(D, sea)) < 1e-9
    place = twice(w.X[0])
    e, V = np.linalg.eigh((place @ D + D @ place) / 2)                  # the push that belongs to this energy, gap and all
    P = dag(V) @ twice(w.patch([0, 0, 0, 1]))
    out = [factor(of((V * np.exp(-1j * s * e)) @ P, sea)) for s in speeds]
    B = (V * np.exp(-.3j * e)) @ dag(V)
    d = abs(np.real(((B @ sea) * B.conj()).sum(1)) - np.real(np.diag(sea)))
    return out, [d[np.concatenate([nu, nu]) == q].mean() for q in np.unique(nu)]


go = {K: moving(K, w if K == L else World(K)) for K in (4, 6, 8)}
drift = [max(abs(f - 1) for f in go[K][0]) for K in go]
check("In the world with two fields and a gap, edges that move are right up to about one per cent, and the better the larger the world", max(drift) < .03 and drift[2] < drift[1] < drift[0], f"L = 8: {few(go[8][0], '.4f')} at boosts {few(speeds, '.1f')}; largest misfit {few(drift, '.4f')} for L = 4, 6, 8")
check("What a moving viewpoint notices sits in the short waves. In the longest it falls about a hundred times for each step", all(b < a / 30 for a, b in zip([go[K][1][0] for K in go], [go[K][1][0] for K in (6, 8)])) and np.argmax(go[8][1]) > 4, "longest wave: " + few([go[K][1][0] for K in go], ".0e") + "; for L = 8 from long to short: " + few(go[8][1], ".0e"))

print("--- 4. Two kinds of matter")


def place_of(l, n_):
    """How the height above the plane of the edge joins the shells, for matter without spin."""
    i = np.arange(len(n_) - 1)
    X = np.zeros((len(n_), len(n_)))
    X[i, i + 1] = X[i + 1, i] = .5 * np.sqrt((n_[:-1] + l + 2) * (n_[:-1] - l + 1) / ((n_[:-1] + 1) * (n_[:-1] + 2)))
    return X


mean = [sum((2 * l + 1) * (place_of(l, np.arange(l, 12.)) ** 2)[q - l].sum() for l in range(q + 1)) / (q + 1) ** 2 for q in range(10)]
check("The height is right: its square is 1/4 in the mean over the sphere, for every shell below the last", max(abs(x - .25) for x in mean) < 1e-12)


def scalar(L):
    """Matter without spin on the same sphere, with the same cut. Openness, spread^2, third moment."""
    out = np.zeros(3)
    for l in range(L + 1):
        n_ = np.arange(l, L + 1.)
        v, U = np.linalg.eigh(place_of(l, n_))
        U = U[:, v > 1e-12]
        if not U.shape[1]:
            continue
        A, B_ = U.T @ (U / (2 * (n_ + 1))[:, None]), U.T @ (U * ((n_ + 1) / 2)[:, None])
        c = np.linalg.cholesky(A)
        q = np.maximum(np.sqrt(np.maximum(np.linalg.eigvalsh(c.T @ B_ @ c), .25)), .5 + 1e-14)
        N, k_ = q - .5, np.log((q + .5) / (q - .5))
        out += (2 * l + 1) * np.array([((N + 1) * np.log(N + 1) - N * np.log(N)).sum(), (N * (N + 1) * k_ ** 2).sum(), (N * (N + 1) * (2 * N + 1) * k_ ** 3).sum()])
    return out


spin = {K: total([(2 * lam, np.linalg.eigvalsh(U[e < 0].T @ U[e < 0])) for lam in range(1, K + 2) for e, U in [sector(K, lam)]]) for K in (16, 32, 64)}
none = {K: scalar(K) for K in (16, 32, 64)}
f_ = [factor(spin[K]) for K in spin], [factor(none[K]) for K in none]
check("With the same plain cut, matter with spin one half lies below one, matter without spin above", max(f_[0]) < .25 and min(f_[1]) > 3, f"{few(f_[0], '.3f')} and {few(f_[1], '.3f')} for L = 16, 32, 64")
share = [(spin[K][0] - spin[K][1]) / (none[K][1] - none[K][0]) for K in spin]
mix = [spin[K][:3] + q * none[K] for K, q in zip(spin, share)]
check("So a mix has the factor one, for every edge at rest", all(abs(factor(c) - 1) < 1e-9 for c in mix) and np.ptp(share) < .1 * share[0], f"{few(share)} kinds without spin for each kind with spin one half")
check("At third order the mix lies above 5/8", all(third(c) > .7 for c in mix), few([third(c) for c in mix], ".3f") + " against 0.625")
K, plain_ = 16, scalar(16)


def blend(m):
    """Two fields with a gap m, and as much matter without spin as gives the factor one."""
    c = total(odds2(m, K))[:3]
    q = (c[0] - c[1]) / (plain_[1] - plain_[0])
    return q, c + q * plain_


lo, hi = 0., grow[16][0]
for _ in range(40):
    mid = (lo + hi) / 2
    lo, hi = (mid, hi) if third(blend(mid)[1]) > .625 else (lo, mid)
q, c = blend(mid)
check("With both a gap and a mix, the second and the third order can be right at once. So the numbers are demands on the short waves, and not something that free matter tells us", abs(factor(c) - 1) < 1e-9 and abs(third(c) - .625) < 1e-6 and q > 0, f"gap {mid:.2f}, {q:.2f} kinds without spin for each pair")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
