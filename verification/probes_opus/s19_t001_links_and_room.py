"""Sprint 19, turn 1 (Opus). C3: does the size of the room come into "Links with few ways"? Matter on a ring with links, all charges exact.

THEOREM (1+1). Ring or line of N places. Charge at each place at most Q in size. Every place can be neutral, and can have each charge between 0 and one that it has.
  sigma = largest spread of the energy of one place, v = size of the hop over one link, w(e) = g2 e^2/2.  Let w(K+1) - w(K) >= sigma + v.
  Then for a link held at level n or more, n > K:
      E_n - E >= sum over links at distance d < (n-K)/Q of [w(n - Qd) - w(K) - sigma - v]  - sigma - 2v.
  The right side does not know N. Nothing is asked about evenness. m does not appear. It grows as g2 n^3/(3Q).
PROOF. Take any state with e >= n on the link. Around the link look at the stretch I where all levels are above K. Lower them all to K:
  inside I each place becomes neutral, the two places at the ends get a charge between 0 and what they had. This is a lawful operation
  (it is decided by levels and ways inside the stretch, so nothing outside is disturbed). Links in I win w(e) - w(K).
  The |I|+1 places lose at most sigma each. The hops over the |I|+2 links in and next to I lose at most v each: hops map "in or next to I" to itself. QED

Part 1 The theorem, even and uneven rules.  Part 2 Tails and room size.  Part 3 Where it fails: charges that stand still and cannot be made neutral.
Part 4 Two flavours: no gap in a large room. What sawing off costs.   Part 5 The top level that is needed.   Part 6 A full turn of the background is no longer exact.

Run:  python -B -X utf8 -W error s19_t001_links_and_room.py
"""
import math
import sys
from pathlib import Path

import numpy as np
import scipy.sparse as sp

sys.path.insert(0, str(Path(__file__).parent))
from s19_t001_ring_model import Ring, lowest

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


def floor(n, g2, sigma, v, Q=1, N=10 ** 9):
    """right side of the theorem"""
    w = lambda e: g2 / 2 * e * e
    K = next(k for k in range(10 ** 6) if w(k + 1) - w(k) >= sigma + v)
    if n <= K:
        return -np.inf
    total, d = 0., 0
    while n - Q * d > K:
        total += (1 if d == 0 else 2) * (w(n - Q * d) - w(K) - sigma - v)
        d += 1
        if 2 * d >= N:
            break
    return total - sigma - 2 * v


def held(R, H, link, n):
    s = R.e[:, link] >= n
    return lowest(H[s][:, s])[0][0]


print("--- 1. The theorem")
rng, worst, cases, tail = np.random.default_rng(5), np.inf, 0, 0.
for trial in range(36):
    F, N, top = (1, 8, 7) if trial % 2 else (2, 6, 5)
    g2, U = rng.uniform(.3, 1.5), rng.uniform(0, 1.5)
    R = Ring(N, top, F)
    mu, hop = rng.uniform(-U, U, N), rng.uniform(.3, 1, N)
    d = (R.q * mu).sum(1)
    H = R.H(g2, hop=hop) + sp.diags(d)
    sigma, v = (1 if F == 1 else 2) * abs(mu).max(), F * hop.max()
    e, u = lowest(H)
    link = int(rng.integers(N))
    p = lambda n: np.linalg.norm(u[R.e[:, link] >= n, 0])
    for n in range(1, top + 1):
        f = floor(n, g2, sigma, v, 1, N)
        if f > 0:
            En = held(R, H, link, n) - e[0]
            worst, cases = min(worst, En - f), cases + 1
            if p(n - 1) > 1e-11:
                tail = max(tail, p(n) * f / (v * p(n - 1)))
check("Uneven rules at random (hops, loads that places like), one and two flavours: E_n - E is above the floor", worst > 0 and cases > 60, f"{cases} cases, smallest distance {worst:.2f}")
check("So p_n <= v/floor(n) p_(n-1), with no m", tail < 1, f"largest left/right {tail:.2f}")

print("--- 2. The size of the room")
P, G = {}, {}
for N in (4, 6, 8, 10, 12, 14):
    R = Ring(N, 6)
    H = R.H(1.)
    e, u = lowest(H)
    P[N] = [np.linalg.norm(u[R.e[:, 0] >= n, 0]) for n in (1, 2, 3)]
    G[N] = [held(R, H, 0, n) - e[0] for n in (2, 3, 4, 5)]
check("g^2 = 1: the tails do not grow with the room, they shrink a little and settle", all(P[b][i] <= P[a][i] * (1 + 1e-9) for a, b in zip(list(P), list(P)[1:]) for i in range(3)), "level 3 or more: " + ", ".join(f"{P[N][2]:.1e}" for N in P))
check("The price of level n settles too, and grows faster than n^2", G[14][3] / G[14][0] > (5 / 2) ** 2 and G[14][1] / G[12][1] < 1.03, "N = 14, levels 2 to 5: " + ", ".join(f"{x:.1f}" for x in G[14]) + f"; g^2 n^2/2 would be 2.0, 4.5, 8.0, 12.5")

print("--- 3. Charges that stand still: + on one half, - on the other")


def rest_level(N, F, g2, top):
    """m: the level of link N-1 that suits the rest best, by the full quantum rule"""
    R = Ring(N, top, F, [1] * (N // 2) + [-1] * (N // 2))
    c = np.ones(N); c[N - 1] = 0
    A = R.H(g2, cost=c, hop=c)
    a = {k: lowest(A[s][:, s])[0][0] for k in range(-top, top + 1) if (s := R.e[:, N - 1] == k).any()}
    return min(abs(k) for k in a if a[k] < min(a.values()) + 1e-7)


def rest_level_still(N, g2, V, far=60):
    """the same without hops, for large rooms: levels cost g2 e^2/2, a place that carries the load q costs V q^2, q = -1, 0, 1 (V = None: no matter)"""
    k = np.arange(-far, far + 1)
    r = [1] * (N // 2) + [-1] * (N // 2)
    best = np.where(np.eye(len(k)) > 0, 0., np.inf)                                 # row: level of link N-1 at the start
    for x in range(N):
        new = np.full_like(best, np.inf)
        for q in ((0,) if V is None else (-1, 0, 1)):
            j = r[x] + q
            moved = np.full_like(best, np.inf)
            moved[:, max(0, j):len(k) + min(0, j)] = best[:, max(0, -j):len(k) - max(0, j)]
            new = np.minimum(new, moved + (V or 0) * q * q)
        best = new + (g2 / 2 * k ** 2 if x < N - 1 else 0.)
    a = np.diag(best)
    return int(min(abs(k[np.isclose(a, a.min(), atol=1e-9)])))


one = [rest_level(N, 1, .2, N // 2 + 2) for N in (4, 6, 8, 10, 12)]
check("One flavour cannot make every place neutral: m grows with the room", one[-1] > one[0], f"m = {one} for N = 4 to 12")
two = [rest_level(N, 2, 1., 4) for N in (4, 6, 8)]


def m_most(g2, sigma, v, Q=1):
    """largest m that the theorem's own step allows: lowering the stretch around the link must not lower the energy of the rest"""
    w = lambda e: g2 / 2 * e * e
    K = next(k for k in range(10 ** 6) if w(k + 1) - w(k) >= sigma + v)
    gain = lambda n: sum(2 * (w(n - Q * d) - w(K) - sigma - v) for d in range(1, n) if n - Q * d > K)
    return next(n for n in range(K + 1, 10 ** 6) if gain(n) > sigma + 2 * v) - 1


check("Two flavours can. The full rule in small rooms, g^2 = 1, stays under what the proof gives for any room", max(two) <= m_most(1., 0., 2.), f"m = {two} for N = 4, 6, 8; the proof: at most {m_most(1., 0., 2.)}")
sizes = (8, 16, 32, 64, 128)
free, held_ = [rest_level_still(N, .2, None) for N in sizes], [rest_level_still(N, .2, 1.) for N in sizes]
check("Large rooms without hops: with no matter m = N/4, with matter that can make places neutral it stops", all(abs(f - N / 4) <= 1 for f, N in zip(free, sizes)) and held_[-1] == held_[-2] <= 1. / .2 + 1, f"N = {sizes}: {free} without, {held_} with")

print("--- 4. Two flavours, no mass: the gap closes as 1/N")
gap, cut, rows = {}, {}, []
full = {}
for N in (4, 6, 8):
    R = Ring(N, 5, 2)
    e, u = lowest(R.H(1.), 2)
    gap[N], psi = e[1] - e[0], u[:, 0]
    for top in (1, 2, 3):
        S = Ring(N, top, 2)
        f, y = lowest(S.H(1.))
        big = np.zeros(R.dim)
        big[R.find(S.mask, S.last)] = y[:, 0]
        out = abs(R.e).max(1) > top
        a = [np.linalg.norm(psi[abs(R.e[:, x]) == top]) for x in range(N)]
        b = [np.linalg.norm(psi[abs(R.e[:, x]) == top + 1]) for x in range(N)]
        lost = sum(np.linalg.norm(psi[abs(R.e[:, x]) > top]) ** 2 for x in range(N))
        bound = 2 * np.dot(a, b) / (1 - lost) if lost < 1 else np.inf
        rows.append((N, top, f[0] - e[0], bound, 1 - (big @ psi) ** 2, (f[0] - e[0]) / gap[N]))
check("Gap times N settles", abs(gap[8] * 8 / (gap[6] * 6) - 1) < .01, ", ".join(f"{gap[N] * N:.3f}" for N in gap))
check("E' - E below its bound, and the odds that differ below (E' - E)/gap, in every case", all(-1e-10 < r[2] <= r[3] + 1e-10 and r[4] <= r[5] + 1e-9 for r in rows))
print("     N, top level, E'-E, its bound, odds that differ, (E'-E)/gap")
for r in rows:
    print(f"     {r[0]}  {r[1]}  {r[2]:.1e}  {r[3]:.1e}  {r[4]:.1e}  {r[5]:.1e}")
r = {(a[0], a[1]): a for a in rows}
check("At a fixed top level the energy error grows with N, and error/gap about as N^2 at most", all(r[8, t][5] / r[6, t][5] < (8 / 6) ** 2 * 1.1 for t in (1, 2)), ", ".join(f"top {t}: {r[8, t][5] / r[6, t][5]:.2f}" for t in (1, 2)) + f", N^2 would give {(8 / 6) ** 2:.2f}")

print("--- 5. The top level that is needed")


def asked(N, g2, v, goal=1e-6):
    """top level that the theorem asks for in 1+1 so that (E'-E) N < goal. Starts from p = 1."""
    lp, n = 0., 0
    while True:
        n += 1
        f = floor(n, g2, 0., v)
        old, lp = lp, lp + (min(0., math.log(v / f)) if f > 0 else 0.)
        if math.log(8 * v) + 2 * math.log(N) + lp + old < math.log(goal):
            return n


line = {N: asked(N, 1., 2.) for N in (10, 10 ** 3, 10 ** 6, 10 ** 12, 10 ** 30, 10 ** 60)}
check("1+1, g^2 = 1, proved: the room comes in only as log N / log log N", line[10 ** 60] < 40, ", ".join(f"N = 1e{round(math.log10(N))}: {line[N]}" for N in line))


def three(L, g2, goal=1e-6, d=3):
    """the printed theorem in d = 3 with m = 0 TAKEN FOR GRANTED: 4 faces of strength 1/g2 and hops of size 1 on each link"""
    v, lp, n = 4 / g2 + 1, 0., 0
    while True:
        n += 1
        x = v / (g2 / 2 * n * n - v) if g2 / 2 * n * n > v else np.inf
        old, lp = lp, lp + min(0., math.log(x) if x < np.inf else 0.)
        if math.log(8 * v * d) + (d + 1) * math.log(L) + lp + old < math.log(goal):
            return n


tab = {(g2, k): three(10. ** k, g2) for g2 in (1., .25, .1) for k in (1, 10, 61)}
check("3+1, if m = 0: a room of 1e61 places a side asks for little more than a small one", tab[.1, 61] < 3 * tab[.1, 1], "; ".join(f"g^2 = {g}: " + ", ".join(str(tab[g, k]) for k in (1, 10, 61)) for g in (1., .25, .1)) + "  (L = 1e1, 1e10, 1e61)")
true = {}
for g2 in (1., .2, .05):
    R = Ring(10, 9)
    e, u = lowest(R.H(g2))
    true[g2] = next(t for t in range(1, 10) if np.linalg.norm(u[abs(R.e[:, 0]) > t, 0]) < 1e-6), next(n for n in range(1, 10 ** 4) if floor(n, g2, 0., 1.) > 1.)
check("Weak force on the ring: the state needs few levels, the proof starts late", all(a <= b + 3 for a, b in true.values()) and true[.05][1] > 2 * true[.05][0], ", ".join(f"g^2 = {g}: needed {a}, proof starts at {b}" for g, (a, b) in true.items()))

print("--- 6. Turning the background by one whole unit")
bg = {}
for top in (1, 2, 3, 4):
    R = Ring(8, top)
    bg[top] = abs(lowest(R.H(1., theta=1.))[0][0] - lowest(R.H(1.))[0][0])
check("With endless ladders it is a relabeling. Sawn off, it is one only up to the tail", bg[1] > 1e-3 and bg[4] < 1e-9 and bg[1] > bg[2] > bg[3], ", ".join(f"top {t}: {x:.0e}" for t, x in bg.items()))
R = Ring(8, 2)
occ, lev = R.q, R.e
check("Gauss and the charge at each place stay exact at any top level", (lev - np.roll(lev, 1, 1) == occ).all() and all(abs(h.multiply(sp.csr_matrix(h)).sum() - h.nnz) == 0 for h in R.hops))

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
