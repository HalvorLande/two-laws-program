"""Sprint 5, turn 13. A small world that begins, grows from within, and obeys all 13 clauses as nearly as its size allows.

It is the world of Sprint 3 (a room with dark energy and one kind of matter with spin one half), but with a beginning. It starts with
one way to be. Then one shell of waves after the other comes in, each in its empty state. World and Rays are taken over from s3_t013.

Part 1  Growth: nothing is lost, the whole is settled at every moment, and what comes in shares nothing with what is there.
Part 2  What comes in with the size: facing some way at once, places and the light cone later.
Part 3  A true trace. Every act is between two, and the whole faces no way before, during or after it.
Part 4  Worlds that should fail do fail: a fact with a direction, strangers, and a world that stops growing and lasts.

Run:  python -B -X utf8 -W error s5_t013_small_world_with_a_beginning.py [seed]
"""
import sys

import numpy as np
import scipy.sparse as sp
from scipy.linalg import expm, logm
from scipy.optimize import brentq
from scipy.sparse.linalg import expm_multiply

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


pi, norm, dag = np.pi, np.linalg.norm, lambda m: m.conj().T
com = lambda a, b: a @ b - b @ a
few = lambda xs: ", ".join(f"{x:.0e}" for x in xs)


def couple(j, m, s, J):
    """Coupling of spin j with one half."""
    if J > j:
        return np.sqrt((j + np.sign(s) * m + 1) / (2 * j + 1))
    return -np.sign(s) * np.sqrt(max(0, j - np.sign(s) * m) / (2 * j + 1))


class World:
    """All single quanta of the world, as vectors. e = energy (negative ones are filled in the empty state),
    X = the four coordinates of a place on the sphere (the last one is 1 at the pole), k = boosts,
    T = turns about the pole, N = shifts of the pole."""

    def __init__(self, L):
        self.L = L
        idx = {}
        for tj in range(L + 2):
            for a in range(tj + 1):
                for b in range(tj + 1):
                    idx[tj, a, b] = len(idx)
        n = len(idx)

        def times(al, be):
            out = np.zeros((n, n))
            for (tj, a, b), i in idx.items():
                j = tj / 2
                for TJ in (tj + 1, tj - 1):
                    q = TJ, round(a - j + al + TJ / 2), round(b - j + be + TJ / 2)
                    if q in idx:
                        out[idx[q], i] = couple(j, a - j, al, TJ / 2) * couple(j, b - j, be, TJ / 2) * np.sqrt((tj + 1) / (TJ + 1))
            return out

        def turn(which):
            up, z = np.zeros((n, n)), np.zeros(n)
            for q, i in idx.items():
                j, m = q[0] / 2, q[1 + which] - q[0] / 2
                z[i] = m
                if m < j:
                    up[idx[(q[0], q[1] + 1, q[2]) if which == 0 else (q[0], q[1], q[2] + 1)], i] = np.sqrt(j * (j + 1) - m * (m + 1))
            return [(up + up.T) / 2, (up - up.T) / 2j, np.diag(z)]

        h = .5
        pp, mm, pm, mp = times(h, h), times(-h, -h), times(h, -h), times(-h, h)
        X = [-(pp - mm) / 2j, (pp + mm) / 2, (pm + mp) / 2j, (pm - mp) / 2]
        A, R = turn(0), turn(1)
        sig = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
        energy = sum(2 * np.kron(R[i], sig[i]) for i in range(3)) + 1.5 * np.eye(2 * n)
        e, V = np.linalg.eigh(energy)
        keep = abs(e) < L + 1.6
        self.e, V = np.round(2 * e[keep]) / 2, V[:, keep]
        into = lambda m: dag(V) @ m @ V
        self.X = [into(np.kron(x, np.eye(2))) for x in X]
        A = [into(np.kron(a, np.eye(2))) for a in A]
        B = [into(np.kron(R[i], np.eye(2)) + np.kron(np.eye(n), sig[i] / 2)) for i in range(3)]
        self.T, self.N = [a + b for a, b in zip(A, B)], [a - b for a, b in zip(A, B)]
        self.k = [(x * self.e + self.e[:, None] * x) / 2 for x in self.X]
        self.sea = np.diag((self.e < 0) * 1.)                          # what is filled in the empty state
        self.size = len(self.e)

    def at(self, y):
        return sum(c * x for c, x in zip(y, self.X))

    def lump(self, y, tight=3., spin=0, form=None):
        """One quantum near the place y: the evenest wave there is, narrowed down."""
        w, U = np.linalg.eigh(self.at(np.asarray(y) / norm(y)))
        f = np.exp(tight * (w - 1)) if form is None else form(np.arccos(np.clip(w, -1, 1)))
        v = U @ (f * (dag(U) @ self.even[:, spin]))
        return v / norm(v)

    def patch(self, y):
        w, U = np.linalg.eigh(self.at(y))
        return U[:, w > 0]

    @property
    def even(self):
        flat = np.flatnonzero(self.e == 1.5)                           # no knots
        t3 = self.T[2][np.ix_(flat, flat)]
        t2 = sum(t[np.ix_(flat, flat)] @ t[np.ix_(flat, flat)] for t in self.T)
        w, U = np.linalg.eigh(t2 + .1 * t3)
        out = np.zeros((self.size, 2), complex)
        out[flat] = U[:, [1, 0]]                                       # spin one half, up and down
        return out


eps3 = lambda a, b: (3 - a - b, 1 if (b - a) % 3 == 1 else -1)


class Rays:
    """The same world, but only what is alike all round the pole up to total spin lam - 1/2. Then L can be large."""

    def __init__(self, L, lam):
        nu = np.arange(lam + .5, L + 1.6)
        n = len(nu)
        i = np.arange(n)
        X = np.zeros((2 * n, 2 * n))
        a = .5 * np.sqrt(1 - lam ** 2 / (nu[:-1] + .5) ** 2)
        for o in (0, n):
            X[o + i[:-1], o + i[1:]] = X[o + i[1:], o + i[:-1]] = a
        X[i, n + i] = X[n + i, i] = lam / (2 * (nu ** 2 - .25))
        self.L, self.e, self.X = L, np.concatenate([nu, -nu]), X
        self.w, self.U = np.linalg.eigh(X)
        self.far = np.arccos(np.clip(self.w, -1, 1))                   # distance from the pole
        self.k = (X * self.e + self.e[:, None] * X) / 2

    def shape(self, f):
        v = self.U @ (f(self.far) * self.U[0])
        return v / norm(v)

    def beyond(self, v, r):
        return float((abs(self.U.T @ v)[self.far > r] ** 2).sum())

    def later(self, v, t):
        return np.exp(-1j * self.e * t) * v


bump = lambda r: lambda x: np.where(x < r, np.exp(-1 / np.maximum(1e-9, 1 - (x / r) ** 2)), 0)


def openness(v):
    v = v[(v > 1e-14) & (v < 1 - 1e-14)]
    return float(-(v * np.log(v) + (1 - v) * np.log(1 - v)).sum())


def price(L, chosen, f=openness):
    """How open a region is, in the empty state."""
    total = 0
    for lam in range(1, L + 2):
        r = Rays(L, lam)
        V = r.U[:, chosen(r.w)]
        if V.shape[1]:
            V = V[r.e < 0]
            total += 2 * lam * f(np.linalg.eigvalsh(V.T @ V))
    return total


G = np.zeros((4, 5, 5))
for a in range(4):
    G[a, 0, a + 1] = G[a, a + 1, 0] = 1


def move(w, g):
    """The move of the world that belongs to a move g of the room (a 5 x 5 matrix)."""
    c = logm(g).real
    out = sum(c[0, a + 1] * w.k[a] for a in range(4)).astype(complex)
    for a in range(4):
        for b in range(a):
            out += c[a + 1, b + 1] * (w.N[b] if a == 3 else eps3(a, b)[1] * w.T[eps3(a, b)[0]])
    return expm(1j * out)



# ---------------------------------------------------------------- 1
print("--- 1. Growth")
steps = list(range(7))
W = {L: World(L) for L in steps}
bits = [0] + [W[L].size for L in steps]
check("The world starts with one way to be. After the first step it has 2^4 ways, then 2^16, 2^40, 2^80 ...", bits[1:] == [2 * (L + 1) * (L + 2) * (L + 3) // 3 for L in steps] and bits[1] == 4, ", ".join(map(str, bits)) + " bits")
whole = max(norm(W[L].sea @ W[L].sea - W[L].sea) for L in steps)
big = W[6]
same, apart = [], []
for L in steps[:-1]:
    old = abs(big.e) < L + 1.6
    same.append(max(abs(np.sort(np.linalg.eigvalsh(big.X[3][np.ix_(old, old)])) - np.sort(np.linalg.eigvalsh(W[L].X[3]))).max(), abs(big.sea[np.ix_(old, old)].trace() - W[L].sea.trace())))
    apart.append(abs(big.sea[np.ix_(old, ~old)]).max())                       # what old and new shells share in the empty state
check("Each step only adds. The small world sits in the larger one as it was, the whole is in one settled state at every moment, and the new shell shares nothing with the old ones",
      whole < 1e-12 and max(same) < 1e-9 and max(apart) < 1e-12, f"largest errors {whole:.0e}, {max(same):.0e}, {max(apart):.0e}")
sizes = [0, 1, 2, 4, 8, 16, 32, 64]
half = [price(L, lambda w: w > 0) for L in sizes]
rest = [price(L, lambda w: w <= 0) for L in sizes]
per = [h / (L + 1.5) ** 2 for h, L in zip(half, sizes)]
check("A viewpoint has half of it. Its room is as open as all the rest, and this openness grows with every step, in the end like the area of the edge",
      max(abs(a - b) for a, b in zip(half, rest)) < 1e-6 and (np.diff(half) > 0).all() and max(per[4:]) / min(per[4:]) < 1.1, "openness / area: " + ", ".join(f"{p:.2f}" for p in per))

# ---------------------------------------------------------------- 2
print("--- 2. What comes in with the size")
faces = []
for L in steps:
    v = W[L].even[:, 0]
    faces += [abs(np.vdot(v, expm(1j * pi * W[L].T[0]) @ v)), norm(expm(2j * pi * W[L].T[0]) @ v + v)]
check("The smallest thing faces some way, exactly, from the first step on: half a turn makes it another, a full turn changes its sign", max(faces) < 1e-10)
R = {L: Rays(L, 1) for L in sizes}
sharp = [np.degrees(np.arccos(R[L].w.max())) for L in sizes]
check("But at first there are no places. The sharpest place there is", sharp[0] > 60 and (np.diff(sharp) < 0).all() and sharp[-1] < 5, "is this many degrees wide: " + ", ".join(f"{s:.0f}" for s in sharp))
leak = [R[L].beyond(R[L].later(R[L].shape(bump(1.)), .4), 1.4) for L in sizes[1:]]
check("At first there is no light cone either. What gets further than light", max(leak[:2]) > .01 and leak[-1] < 1e-8 and all(b < a for a, b in zip(leak[1:], leak[2:])), few(leak))
warm = []
for L in sizes[2:]:
    x = R[L]
    P = x.U[:, x.w > 0]
    v, V = np.linalg.eigh(P.T @ x.k @ P)
    off = []
    for m in (2, 4):
        q = x.U @ (bump(.6)(abs(x.far - .6)) * x.U[0])
        q = x.U @ (bump(.6)(abs(x.far - .6)) * (x.U.T @ (np.exp(-((x.e - m) / 3) ** 2) * q)))
        q = P.T @ q / norm(q)
        filled = float(norm((P * (x.e < 0)[:, None]).dot(q)) ** 2)
        off.append(abs(float((abs(V.T @ q) ** 2 / (1 + np.exp(np.clip(2 * pi * v, -500, 500)))).sum()) / filled - 1))
    warm.append(max(off))
check("The warm edge, that gravity rests on, is there early. How far the odds are from those of a warm room", max(warm) < .05 and warm[-1] < 1e-4, "from the third step on: " + few(warm))
push = lambda n, r: expm(r * np.tensordot(n, G, 1))
axis = rng.normal(size=(2, 4))
axis /= norm(axis, axis=1)[:, None]
fit = []
for L in steps[1:]:
    w = W[L]
    q = w.lump([0, 0, 0, 1])
    g1, g2 = push(axis[0], .3), push(axis[1], .3)
    U1, U2 = [expm(.3j * sum(c * k for c, k in zip(n, w.k))) for n in axis]
    fit.append(norm(U1 @ U2 @ dag(U1) @ dag(U2) @ q - move(w, g1 @ g2 @ np.linalg.inv(g1) @ np.linalg.inv(g2)) @ q))
check("For a broad lump, forth and back with two boosts is nearly the right turn at every size (0f, 2a), and better as the world grows", max(fit) < .2 and fit[-1] < .6 * max(fit) and all(b < a for a, b in zip(fit[2:], fit[3:])), few(fit))

# ---------------------------------------------------------------- 3
print("--- 3. A true trace in a whole that faces no way")


def ways(L):
    """In how many ways can the whole be when it faces no way and lies nowhere (0b)? Counted exactly, with as many quanta as holes."""
    table = {(0, 0, 0): 1}                                                     # quanta minus holes, and twice the two spins about the pole
    for k in range(L + 1):
        for sign, a, b in ((1, k, k + 1), (-1, k + 1, k)):
            for ma in range(-a, a + 1, 2):
                for mb in range(-b, b + 1, 2):
                    more = dict(table)
                    for (q, x, y), c in table.items():
                        key = q + sign, x + ma, y + mb
                        more[key] = more.get(key, 0) + c
                    table = more
    at = lambda x, y: table.get((0, x, y), 0)
    return at(0, 0) - at(2, 0) - at(0, 2) + at(2, 2)


count = [ways(L) for L in range(4)]
check("The whole faces no way, so it has far fewer ways to be than its parts have together. After the first step just two: one yes or no", count[0] == 2 and (np.diff(count) > 0).all(), ", ".join(f"{c}" for c in count) + "  against  " + ", ".join(f"2^{b}" for b in bits[1:5]))

w = W[1]                                                                       # the whole world after two steps: 16 single states, 2^16 ways
n = w.size
one, z, low = sp.identity(2, format="csr"), sp.diags([1., -1.]).tocsr(), sp.csr_matrix(np.array([[0, 1.], [0, 0]]))


def mode(i):
    out = sp.identity(1, format="csr")
    for j in range(n):
        out = sp.kron(out, z if j < i else low if j == i else one, format="csr")
    return out


c = [mode(i) for i in range(n)]
levels = {(k, sign): np.flatnonzero(abs(w.e - sign * (k + 1.5)) < .1) for k in (0, 1) for sign in (1, -1)}
turns = w.T + w.N


def pair(level):
    """The only way in which two quanta of a level face no way together."""
    m = len(level)
    rows = []
    for g in turns:
        h = g[np.ix_(level, level)]
        rows.append(np.kron(h, np.eye(m)) + np.kron(np.eye(m), h))
    _, size, V = np.linalg.svd(np.vstack(rows))
    M = V[-1].conj().reshape(m, m)
    assert size[-1] < 1e-10 < size[-2] and norm(M + M.T) < 1e-9               # there is one, and it is the kind that alike things of spin one half allow
    M = M / norm(M) * np.sqrt(m)
    return sum(M[a, b] * c[i].conj().T @ c[j].conj().T for a, i in enumerate(level) for b, j in enumerate(level) if a != b).tocsr() / 2


P = {key: pair(level) for key, level in levels.items()}
number = lambda key: sum(c[i].conj().T @ c[i] for i in levels[key])
one_body = lambda g: sum(g[i, j] * c[i].conj().T @ c[j] for i in range(n) for j in range(n) if abs(g[i, j]) > 1e-13).tocsr()
G_all = [one_body(g) for g in turns]
none = np.zeros(2 ** n, complex)
none[0] = 1
empty = none
for i in np.flatnonzero(w.e < 0):
    empty = c[i].conj().T @ empty
hop = {k: (P[k, 1] @ P[k, -1].conj().T + P[k, -1] @ P[k, 1].conj().T).tocsr() for k in (0, 1)}      # two of the sea go up together, or back
faces_way = lambda v: max(norm(g @ v) for g in G_all)
fact = number((0, 1)) / 2                                                      # is there a pair in the first shell? yes or no
Z = 2 * fact - sp.identity(2 ** n)
go = lambda t, H, v: expm_multiply(-1j * t * H, v)



def ready(t):
    """A shell with room for t pairs: the first time at which it is surely no longer empty."""
    q = np.arange(t)
    e, V = np.linalg.eigh(np.diag((q + 1.) * (t - q), 1) + np.diag((q + 1.) * (t - q), -1))
    left = lambda time: V[0] ** 2 @ np.cos(e * time)
    g = np.linspace(.01, 3, 600)
    f = [left(x) for x in g]
    i = next(i for i in range(599) if f[i] * f[i + 1] < 0)
    return brentq(left, g[i], g[i + 1], xtol=1e-14)


full, half_open = ready(3), pi / 4
check("In the full world, too, the second shell is then surely no longer empty", abs(np.vdot(empty, go(full, hop[1], empty))) < 1e-9)
before = go(half_open, hop[0], empty)                                          # step 1, and the fact: open, half and half. Then the second shell comes in, empty
phase = number((1, 1)) / 2
flash = go(full, fact @ hop[1], before)
v = go(-pi / 2, phase, before)                                                 # the same, by acts between two only: a pair goes up, or two shells turn each other
v = go(-pi / 2, Z @ phase, go(full / 2, hop[1], go(pi / 2, Z @ phase, v)))
v = go(full / 2, hop[1], go(pi / 2, phase, v))
pairs = norm(v - flash)
facing = [faces_way(x) for x in (empty, before, flash)]
check("Before the fact, after it, and after the flash, the whole of 2^16 ways faces no way and lies nowhere: 0b holds exactly", max(facing) < 1e-9, few(facing))
check("The flash can be made of acts between two quanta only (0i)", pairs < 1e-8, f"{pairs:.0e}")
yes = (fact @ before)
yes = yes / norm(yes)
told = go(full, hop[1], yes)
# the flash as a state of the second shell alone: P = projector on it, whatever the first shell does
other = go(full, hop[1], empty)
trace_odds = abs(np.vdot(told, flash)) ** 2 + abs(np.vdot(other, flash)) ** 2
true = abs(np.vdot(told, flash)) ** 2 / trace_odds
check("0g: whether the pair is there was open. The first shell shares one bit with the second when the flash is made", abs(np.vdot(before, fact @ before).real - .5) < 1e-9 and abs(trace_odds - .5) < 1e-9 and abs(np.vdot(other, told)) < 1e-9)
check("0h: the flash tells that the pair came, and that the second shell was empty before. In the world that grew from within this is sure", abs(true - 1) < 1e-9, f"odds {true:.6f}")

# ---------------------------------------------------------------- 4
print("--- 4. Worlds that should fail")
s0 = {key: levels[0, key][0] for key in (1, -1)}
pointing = c[s0[1]].conj().T @ c[s0[-1]] @ empty
pointing = pointing / norm(pointing)
check("If the fact has a direction (one quantum goes up alone), then the whole faces some way, and 0b fails", faces_way(pointing) > .4, f"{faces_way(pointing):.2f}")
bits_all, bits_trace = n, n - 4
by_parts, by_whole = 2. ** (bits_trace - bits_all), 1 / ways(0)
check("If the shells came in even (strangers), the same flash would be worth nothing: it is there by chance as often without the pair", by_parts < .5 and by_whole <= .5, f"odds {by_parts:.3f} when all ways of the parts count, {by_whole:.2f} when only the ways of the whole do")

# The world stops after three steps and is stirred for ever. Only pairs that face no way together are followed.
tops = [1, 1, 3, 3, 6, 6]                                                      # pairs that fit in: shell 1 up and sea, shell 2, shell 3
states = [()]
for t in tops:
    states = [q + (x,) for q in states for x in range(t + 1)]
states = [q for q in states if sum(q) == 10]
D = len(states)
at = {q: i for i, q in enumerate(states)}


def hop_in(k):
    H = np.zeros((D, D))
    up, sea = 2 * k, 2 * k + 1
    for q, i in at.items():
        if q[sea] and q[up] < tops[up]:
            t = list(q)
            t[up], t[sea] = t[up] + 1, t[sea] - 1
            H[at[tuple(t)], i] = H[i, at[tuple(t)]] = np.sqrt((q[up] + 1) * (tops[up] - q[up]) * q[sea] * (tops[sea] - q[sea] + 1))
    return H


H3 = [hop_in(k) for k in range(3)]
start = np.zeros(D, complex)
start[at[0, 1, 0, 3, 0, 6]] = 1
is_pair = np.diag([1. * (q[0] == 1 and q[1] == 0) for q in states])
times = [ready(3), ready(6)]
flash1, flash2 = [expm(-1j * t * is_pair @ H) for t, H in zip(times, H3[1:])]


def look(k):
    """Projector: shell k + 1 is just as the flash leaves it, whatever the others do."""
    part = {}
    left = expm(-1j * times[k - 1] * H3[k]) @ start
    for q, i in at.items():
        if abs(left[i]) > 1e-12:
            part[q[2 * k], q[2 * k + 1]] = left[i]
    out = np.zeros((D, D), complex)
    for q, i in at.items():
        for r_, j in at.items():
            if all(q[m] == r_[m] for m in range(6) if m // 2 != k):
                out[i, j] = part.get((q[2 * k], q[2 * k + 1]), 0) * np.conj(part.get((r_[2 * k], r_[2 * k + 1]), 0))
    return out


Q1, Q2 = look(1), look(2)
past = np.zeros(D, complex)
past[at[1, 0, 0, 3, 0, 6]] = 1
act = flash2 @ flash1


def odds(rho):
    """Odds of the past given the first flash, and odds that a second viewpoint finds the second flash too. rho is the state before."""
    after = act @ rho @ dag(act)
    seen = np.trace(Q1 @ after).real
    was = np.vdot(past, rho @ past).real
    return was / seen, np.trace(Q2 @ Q1 @ after).real / seen


begun = expm(-1j * half_open * H3[0]) @ start
true3, agree3 = odds(np.outer(begun, begun.conj()))
check("1b: a second viewpoint, that looks at a flash in the third shell, finds the same.", abs(true3 - 1) < 1e-8 and abs(agree3 - 1) < 1e-8, f"{agree3:.6f}")
worst = []
for _ in range(5):
    A = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
    _, V = np.linalg.eigh(A + dag(A))
    p = abs(dag(V) @ begun) ** 2
    mean = (V * p) @ dag(V)                                                    # the state at some moment, when all moments count alike
    left = np.log2(D) + (p * np.log2(p)).sum()
    rare = -np.log2(np.trace(Q1 @ act @ mean @ dag(act)).real)
    t_, a_ = odds(mean)
    worst.append((t_, a_, left))
even3, alike3 = odds(np.eye(D) / D)
check("If the world stops growing and lasts for ever, then at some moment the same flash is worth little more than chance: row ends", max(x[0] for x in worst) < .25 and max(x[1] for x in worst) < .5 and even3 < .05,
      f"{D} ways; odds of the past {max(x[0] for x in worst):.3f} at most, by chance {even3:.3f}; order left {max(x[2] for x in worst):.1f} of {np.log2(D):.1f} bits")

print("\n       step      bits   sharpest place   beyond light   openness of a room")
for i, L in enumerate(sizes):
    print(f"       {L + 1:4d} {2 * (L + 1) * (L + 2) * (L + 3) // 3:9d}   {sharp[i]:8.0f} deg   {(f"{leak[i - 1]:.0e}" if i else "no place"):>12s}   {half[i]:12.1f}")
print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
