"""Sprint 8, turn 1. A force whose links have finitely many ways: does it lose anything?

Part 1  Leave out all high levels of a link. The turns of the force at each place stay exact.
Part 2  In the state of lowest energy a link is hardly ever at a high level, and how rarely does not hang on the size of the room.
Part 3  So the low levels of a finite room come out right with few ways.

Run:  python -B -X utf8 -W error s8_t001_finite_links.py      (about 10 seconds)
"""
import itertools
import math

import numpy as np

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


print("--- 1. The turns stay exact")


def cg(j, m, s, J):
    M = m + s
    return math.sqrt((j + 2 * s * M + .5) / (2 * j + 1)) if J > j else -2 * s * math.sqrt(max(0, j - 2 * s * M + .5) / (2 * j + 1))


def link(top):
    """A link of the force with two partners, levels 0 to top: 1 + 4 + 9 + ... ways."""
    basis = [(n / 2, m - n / 2, k - n / 2) for n in range(top + 1) for m in range(n + 1) for k in range(n + 1)]
    at, D = {b: i for i, b in enumerate(basis)}, len(basis)
    U = np.zeros((2, 2, D, D))
    for (j, m, k), i in at.items():
        for (a, s), (b, t) in itertools.product(enumerate((.5, -.5)), repeat=2):
            for J in (j + .5, j - .5):
                x = at.get((J, m + s, k + t))
                if x is not None:
                    U[a, b, x, i] = math.sqrt((2 * j + 1) / (2 * J + 1)) * cg(j, m, s, J) * cg(j, k, t, J)
    ends = []
    for left in (True, False):
        Z, up = np.zeros((D, D)), np.zeros((D, D))
        for (j, m, k), i in at.items():
            q = m if left else k
            Z[i, i] = q
            if q + 1 <= j:
                up[at[(j, m + 1, k) if left else (j, m, k + 1)], i] = math.sqrt(j * (j + 1) - q * (q + 1))
        ends.append(np.array([(up + up.T) / 2, (up - up.T) / 2j, Z], complex))
    return U, ends[0], ends[1], np.array([round(2 * b[0]) for b in basis])


S = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]], complex) / 2
off, inside, edge, ways = 0., 0., [], []
for top in (1, 2, 3, 4):
    U, A, B, n = link(top)
    ways.append(len(n))
    for c, x, y in itertools.product(range(3), range(2), range(2)):
        off = max(off, abs(A[c] @ U[x, y] - U[x, y] @ A[c] - sum(S[c][z, x] * U[z, y] for z in range(2))).max(), abs(B[c] @ U[x, y] - U[x, y] @ B[c] - sum(S[c][z, y] * U[x, z] for z in range(2))).max())
    size = sum(U[0, y] @ U[0, y].T for y in range(2)) - np.eye(len(n))
    inside = max(inside, abs(size[np.ix_(n < top, n < top)]).max())
    edge.append(-np.diag(size)[n == top].min())
check("With 5, 14, 30 or 55 ways on a link, a turn at either end does to the link just what it does with infinitely many", ways == [5, 14, 30, 55] and off < 1e-12, f"misfit {off:.0e}")
check("What is lost sits in the highest level alone: there the link is no whole turn any more. Below it nothing changes", inside < 1e-12 and min(edge) > .4, f"below {inside:.0e}, at the top up to {max(edge):.2f}")

print("--- 2. High levels are rare")


def ring(N, g2, top, mass=.3, cut=False):
    """Matter on a ring of N places with a force on each link that has levels -top to top. The loads fix all links but one.
    With cut=True the energy of the first link and the hop over it are left out: that is the rest."""
    states = []
    for full in itertools.combinations(range(N), N // 2):
        occ = [int(x in full) for x in range(N)]
        for e in range(-top, top + 1):
            field = [e]
            for x in range(1, N):
                field.append(field[-1] + occ[x] - x % 2)
            if max(map(abs, field)) <= top:
                states.append((tuple(occ), tuple(field)))
    at = {s: i for i, s in enumerate(states)}
    H = np.zeros((len(states),) * 2)
    for (occ, field), i in at.items():
        H[i, i] = g2 / 2 * sum(e * e for e in field[cut:]) - mass * sum(o * (-1) ** (x + 1) for x, o in enumerate(occ))
        for x in range(int(cut), N):                                               # one thing hops from x + 1 to x over link x
            y = (x + 1) % N
            if occ[y] and not occ[x]:
                o, f = list(occ), list(field)
                o[x], o[y] = 1, 0
                f[x] += 1
                j = at.get((tuple(o), tuple(f)))
                if j is not None:
                    sign = (-1) ** (sum(occ[:y]) + sum(o[:x]))
                    H[i, j] += sign
                    H[j, i] += sign
    return H, np.array([s[1][0] for s in states])


g2, rest, tails, bound = .1, {}, {}, {}
for N, top in ((4, 14), (6, 12), (8, 10)):
    H, first = ring(N, g2, top)
    e, v = np.linalg.eigh(H)
    tails[N] = [math.sqrt((v[abs(first) >= n, 0] ** 2).sum()) for n in range(10)]
    rest[N] = e[0] - np.linalg.eigvalsh(ring(N, g2, top, cut=True)[0])[0]            # what the rest would gain if this link cost nothing and carried nothing
    bound[N] = []
    for n in range(10):                                                            # theorem: |level n or more| <= v/(w(n) - rest) |level n - 1 or more|, here v = 1 (one hop)
        gain = g2 / 2 * n * n - rest[N]
        bound[N].append(1. if n == 0 else bound[N][-1] * min(1., 1 / gain if gain > 0 else 1.))
check("On a ring with 4, 6 or 8 places the share of high levels stays below what the theorem says", all(t <= b + 1e-9 for N in tails for t, b in zip(tails[N], bound[N])), f"level 9 or more, 8 places: {tails[8][9]:.0e}, theorem {bound[8][9]:.0e}")
check("The rest never gains more than one hop, whatever the size of the room", all(x <= 1 for x in rest.values()), ", ".join(f"{x:.2f}" for x in rest.values()))
check("And the share does not grow with the room", all(tails[8][n] < 1.1 * tails[6][n] and tails[6][n] < 1.1 * tails[4][n] for n in range(2, 6)), ", ".join(f"{tails[N][4]:.1e}" for N in (4, 6, 8)) + " for level 4 or more")


def loop(g2, top):
    n = np.arange(top + 1)
    return np.diag(4 * g2 / 2 * (n / 2) * (n / 2 + 1)) - (np.eye(top + 1, k=1) + np.eye(top + 1, k=-1)) / g2


ok, rows = True, {}
for g2 in (2., 1., .5, .25):                                                       # the force with two partners, one closed loop of four links
    e, v = np.linalg.eigh(loop(g2, 200))
    b = 1.
    for n in range(1, 60):
        w = 4 * g2 / 2 * (n / 2) * (n / 2 + 1)
        if w > 4 / g2:
            b *= (2 / g2) / (w - 2 / g2)
        ok &= np.linalg.norm(v[n:, 0]) <= b * (1 + 1e-9) + 1e-13
    rows[g2] = [np.linalg.eigvalsh(loop(g2, t))[0] - e[0] for t in (2, 4, 8, 16)]
check("The same for the force with two partners on one closed loop, for four strengths", ok)

print("--- 3. Few ways are enough")
need = {g: next(t for t in range(1, 60) if np.linalg.eigvalsh(loop(g, t))[0] - np.linalg.eigvalsh(loop(g, 200))[0] < 1e-6) for g in (2., 1., .5, .25)}
count = {g: (t + 1) * (t + 2) * (2 * t + 3) // 6 for g, t in need.items()}
check("How many levels a link needs for the lowest energy to be right to a millionth", need[2.] <= 3 and need[.5] <= 7 and need[.25] <= 11, ", ".join(f"strength g^2 = {g}: level {t}, {count[g]} ways" for g, t in need.items()))
exact = np.linalg.eigvalsh(ring(8, .02, 12)[0])[:6]                               # a weaker force, so that higher levels matter
short = {t: abs(np.linalg.eigvalsh(ring(8, .02, t)[0])[:6] - exact).max() for t in (3, 4, 5, 6)}
check("The six lowest levels of the ring with matter: with each level more the error falls by a larger factor", short[6] < 1e-10 and short[6] / short[5] < short[5] / short[4] < short[4] / short[3], ", ".join(f"levels up to {t}: {x:.0e}" for t, x in short.items()))

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
