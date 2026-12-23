"""Sprint 3, turn 13. One finite world, and all 15 clauses tested in it.

The world.  Space is a sphere with three dimensions, and it expands: a room with dark energy.
In it lives one kind of matter with spin one half and no mass, with its antimatter. Only waves
with at most L + 1 knots are kept. So there are finitely many states: 2 to the power
2(L+1)(L+2)(L+3)/3. The whole is in one settled state, the empty one: no quanta.
A viewpoint sits at a place, faces some way, and has half the sphere as its room.

Part 1  Build it. The moves of the room, and how well they fit together.
Part 2  The 15 clauses, each with its error, for growing L.
Part 3  Worlds that should fail do fail.
Part 4  What else holds there: warmth at the edge, the price of a cut, and an edge that answers.

Run:  python -B -X utf8 -W error s3_t013_one_world.py [seed]
"""
import sys

import numpy as np
from scipy.linalg import expm, logm

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 43
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


pi, norm, dag = np.pi, np.linalg.norm, lambda m: m.conj().T
com = lambda a, b: a @ b - b @ a
few = lambda xs: ", ".join(f"{x:.0e}" for x in xs)

print("--- 1. The world")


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


sizes = [4, 6, 8, 10]
W = {L: World(L) for L in sizes}
check("The number of single states is 2(L+1)(L+2)(L+3)/3", all(W[L].size == 2 * (L + 1) * (L + 2) * (L + 3) // 3 for L in sizes), ", ".join(str(W[L].size) for L in sizes))
eps3 = lambda a, b: (3 - a - b, 1 if (b - a) % 3 == 1 else -1)


def misfit(w):
    """The rules of the 10 moves: two boosts make a turn or a shift of the pole. Largest error below and at the top shell."""
    low, top = 0., 0.
    inner = abs(w.e) < w.L + 1.4
    for a in range(4):
        for b in range(a):
            if a == 3:
                want = -1j * w.N[b]
            else:
                c, s = eps3(a, b)
                want = -1j * s * w.T[c]
            bad = abs(com(w.k[a], w.k[b]) - want)
            low, top = max(low, bad[:, inner].max()), max(top, bad[:, ~inner].max())
    return low, top


mis = [misfit(W[L]) for L in sizes]
check("Two boosts make a turn, exactly, for everything that does not reach the last shell. The whole error sits there", max(m[0] for m in mis) < 1e-11 and min(m[1] for m in mis) > 1,
      f"below {max(m[0] for m in mis):.0e}, at the top {mis[0][1]:.0f} to {mis[-1][1]:.0f}")
turns = max(abs(com(W[L].T[0], W[L].T[1]) - 1j * W[L].T[2]).max() + abs(com(W[L].N[0], W[L].N[1]) - 1j * W[L].T[2]).max() for L in sizes)
check("Turns and shifts on the sphere fit exactly, up to the top", turns < 1e-11)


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


w8 = W[8]
whole = np.sort(np.linalg.eigvalsh(w8.X[3]))
parts = np.sort(np.concatenate([np.tile(Rays(8, lam).w, 2 * lam) for lam in range(1, 10)]))
check("Sorted by spin about the pole, the world falls apart into small blocks with a simple formula", len(whole) == len(parts) and abs(whole - parts).max() < 1e-10)

print("--- 2. The clauses")
long = [8, 16, 32, 64]
table = {}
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


def exact(code, values, words):
    table[code] = "exact"
    check(f"{code}  {words}", max(values) < 1e-10, f"largest error {max(values):.0e}")


def falls(code, ls, values, words, least, slack=1.):
    """The error must fall from every size to the next (up to a factor slack), and in total by the factor least."""
    table[code] = f"{values[ls.index(8)]:.0e}, and {values[-1]:.0e} for L = {ls[-1]}"
    check(f"{code}  {words}", all(b < slack * a for a, b in zip(values, values[1:])) and values[0] / values[-1] > least, few(values))


half = {L: price(L, lambda w: w > 0) for L in long}
exact("0a", [norm(W[L].sea @ W[L].sea - W[L].sea) for L in sizes] + [abs(half[L] - price(L, lambda w: w <= 0)) / half[L] for L in long], "The whole is settled. A room is exactly as open as all the rest")
exact("0b", [abs(com(g, W[L].sea)).max() + abs(np.trace(W[L].sea @ g)) / W[L].size for L in sizes for g in W[L].k + W[L].T + W[L].N], "Nothing outside: moving the whole does nothing, for all 10 moves")
check("0c  Finitely many questions: a room is described by half of the single states", all(W[L].patch([0, 0, 0, 1]).shape[1] * 2 == W[L].size for L in sizes))
table["0c"] = "exact"
leak = []
for L in long:
    r = Rays(L, 1)
    leak.append(r.beyond(r.later(r.shape(bump(1.)), .4), 1.4))
falls("0d", long, leak, "Finite reach: what gets further than light", 1e4)
turned = []
for L in sizes:
    w = W[L]
    v = w.lump([0, 0, 0, 1])
    turned += [abs(np.vdot(v, expm(1j * pi * w.T[0]) @ v)), norm(expm(2j * pi * w.T[0]) @ v + v)]
exact("0e", turned, "The smallest thing faces some way: half a turn makes it another, a full turn changes its sign")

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


axis = rng.normal(size=(2, 4))
axis /= norm(axis, axis=1)[:, None]
push = lambda n, r: expm(r * np.tensordot(n, G, 1))
moves_fit, next_fit, both_read, reads_none, alike = [], [], [], [], []
for L in sizes:
    w = W[L]
    q = w.lump([.2, .1, 0, 1])
    g1, g2 = push(axis[0], .3), push(axis[1], .3)
    U1, U2 = [expm(.3j * sum(c * k for c, k in zip(n, w.k))) for n in axis]
    moves_fit.append(norm(U1 @ U2 @ dag(U1) @ dag(U2) @ q - move(w, g1 @ g2 @ np.linalg.inv(g1) @ np.linalg.inv(g2)) @ q))
    clock = expm(.3j * w.k[3])                                         # what comes next for a viewpoint at the pole
    next_fit.append(norm(U1 @ clock @ dag(U1) @ q - move(w, g1 @ push(np.eye(4)[3], .3) @ np.linalg.inv(g1)) @ q))
    P1 = w.patch([0, 0, 0, 1])
    P2 = expm(.6j * w.N[0]) @ P1                                       # the room of a viewpoint a bit away
    mid = expm(.3j * w.N[0]) @ w.lump([0, 0, 0, 1], form=bump(1.2))  # it lies in both rooms
    said = [(dag(P) @ mid) for P in (P1, P2)]
    odds = [np.vdot(s, dag(P) @ w.sea @ P @ s).real for s, P in zip(said, (P1, P2))]
    both_read.append(abs(odds[0] - odds[1]) + max(1 - norm(s) ** 2 for s in said))
    reads_none.append((np.linalg.matrix_rank(np.hstack([P1, P2, expm(1j * pi * w.N[0]) @ P1]), tol=1e-8), w.size, np.linalg.matrix_rank(P1)))
falls("0f", sizes, moves_fit, "One can move: forth and back with two boosts is the right turn", 20)
r = [Rays(L, 1) for L in long]
near_half = []
for x in r:
    V = x.U[:, x.w > 0][x.e < 0]
    v = np.linalg.eigvalsh(V.T @ V)
    v = v[np.argmin(abs(v - .5))]
    near_half.append(v)
bell = [2 + 2 * v * (1 - v) * (2 * 2 ** .5 - 2) for v in near_half]
check("0g  What is open is really open: no list of answers fixed in advance gives the odds that two rooms share (limit 2)", min(bell) > 2.3, ", ".join(f"{b:.2f}" for b in bell))
table["0g"] = "holds at every size"
room = lambda t: pi / 2 - t                                           # at time t light from further away never comes to the pole
flash, again = [], []
for x in r:
    sent = x.shape(bump(.5))                                           # a flash sent out from the pole at time 0
    inside = lambda t: 1 - x.beyond(x.later(sent, t), room(t))
    flash.append(max(inside(t) for t in np.linspace(1.2, 1.55, 36)))
    again.append(flash[-1] ** .5)                                      # the most that an act inside can change
check("Before that the flash is in the room", all(1 - x.beyond(x.shape(bump(.5)), room(0)) > .999 for x in r[1:]))
falls("0h", long, flash, "Something gets settled: which way a spin points is told to a flash that leaves the room. The part that can still be called back, at any later time", 1e4)
falls("2d", long, again, "What is settled stays settled: the most that any act inside the room can do to the flash. This is the root of the number above", 1e2)
swaps = []
for L in sizes:
    w = W[L]
    a = expm(.35j * w.N[0]) @ w.lump([0, 0, 0, 1], 6)
    flip = expm(1j * pi * w.T[2])                                      # half a turn about the pole trades the two places
    b = flip @ a
    pair = np.column_stack([a, b * np.exp(-1j * np.angle(np.vdot(a, b)))])
    s, V = np.linalg.eigh(dag(pair) @ pair)
    pair = pair @ V @ np.diag(s ** -.5) @ dag(V)
    act = pair @ np.array([[0, 1], [1, 0]]) @ dag(pair)
    little, much = expm(-.01j * act), expm(-.25j * pi * act)
    c = np.array([1., 0])
    share = abs(dag(pair) @ much @ pair @ c) ** 2
    swaps += [abs(com(flip, act)).max(), abs(share - .5).max(), abs(norm(little - np.eye(w.size), 2) - 2 * np.sin(.005)), norm((little - np.eye(w.size)) @ (np.eye(w.size) - pair @ dag(pair)))]
exact("0i", swaps, "Two alike things change each other little by little, no third is touched, and halfway they share one bit")
check("1a  What no viewpoint can tell apart is the same: a few rooms together reach every single state, one alone does not", all(a == b and c < b for a, b, c in reads_none), str(reads_none[-1]))
table["1a"] = "exact"
falls("1b", sizes, both_read, "Fits together: two viewpoints about what both can read", 5, 1.5)
falls("2a", sizes, next_fit, "Nothing is preferred: what comes next for a moving viewpoint is the moved version of what comes next for one at rest", 20)
least = []
import mpmath as mp
mp.mp.dps = 60
for L in (4, 6, 8):
    low = mp.mpf(1)
    for lam in range(1, L + 2):
        nu = [mp.mpf(lam) + mp.mpf(1) / 2 + i for i in range(L + 2 - lam)]
        n = len(nu)
        X = mp.zeros(2 * n)
        for i in range(n):
            X[i, n + i] = X[n + i, i] = lam / (2 * (nu[i] ** 2 - mp.mpf(1) / 4))
            if i:
                for o in (0, n):
                    X[o + i, o + i - 1] = X[o + i - 1, o + i] = mp.sqrt(1 - lam ** 2 / (nu[i] - mp.mpf(1) / 2) ** 2) / 2
        ev, U = mp.eigsy(X)
        cols = [c for c in range(2 * n) if ev[c] > 0]
        C = mp.matrix(len(cols))
        for a, ca in enumerate(cols):
            for b, cb in enumerate(cols):
                C[a, b] = mp.fsum(U[n + i, ca] * U[n + i, cb] for i in range(n))
        v = mp.eigsy(C, eigvals_only=True)
        low = min([low] + [min(x, 1 - x) for x in v])
    least.append(low)
check("2b  Nothing is ruled out: every question in a room has odds above zero, also the rarest", all(x > mp.mpf(10) ** -45 for x in least), ", ".join(mp.nstr(x, 2) for x in least))
table["2b"] = "exact"
c1 = np.cos(1.)
shared = [(price(L, lambda w: w > c1) + price(L, lambda w: w < -c1) - price(L, lambda w: abs(w) > c1)) / price(L, lambda w: w > c1) for L in long]
falls("2c", long, shared, "At hand: what two regions that do not touch share, compared with the price of their edges. The same whether nothing else is known or everything", 25)
check("All 15 clauses are scored in one world", sorted(table) == sorted("0a 0b 0c 0d 0e 0f 0g 0h 0i 1a 1b 2a 2b 2c 2d".split()))

print("--- 3. Worlds that should fail")
w = W[6]
ether = w.sea + np.outer(w.even[:, 0], w.even[:, 0].conj())
check("With a settled direction everywhere, moving the whole is noticed: 0b fails", max(abs(com(t, ether)).max() for t in w.T) > .1 and max(abs(com(t, w.sea)).max() for t in w.T) < 1e-12)
warm = np.diag(1 / (1 + np.exp(w.e)))
check("With warmth everywhere the whole is not settled, and a viewpoint at rest is preferred: 0a and 2a fail", norm(warm @ warm - warm) > .3 and max(abs(com(k, warm)).max() for k in w.k) > .05,
      f"{norm(warm @ warm - warm):.2f}, {max(abs(com(k, warm)).max() for k in w.k):.2f}")
newton = []
for x in r[1:]:
    v = x.shape(bump(1.))
    newton.append(x.beyond(np.exp(-1j * x.e ** 2 * np.sign(x.e) * .4 / 3) * v, 1.4))
check("With Newton's law of motion there is no finite reach, at any size: 0d fails", min(newton) > 1e-2, few(newton))
blunt = [x.beyond(x.later(x.shape(lambda d: (d < 1.) * 1.), .4), 1.4) for x in r]
check("The error in 0d depends on the question: with sharp edges it falls slowly", blunt[-1] > 1e3 * leak[-1], few(blunt))

print("--- 4. What else holds there")
warmth, best_fit = [], []
for x in r:
    P = x.U[:, x.w > 0]
    v, V = np.linalg.eigh(P.T @ x.k @ P)
    off, fit = [], []
    for m in (2, 4, 8):                                                # lumps half way to the edge, with more and more energy
        q = x.U @ (bump(.6)(abs(x.far - .6)) * x.U[0])
        q = x.U @ (bump(.6)(abs(x.far - .6)) * (x.U.T @ (np.exp(-((x.e - m) / 3) ** 2) * q)))
        q = P.T @ q / norm(q)
        filled = float(norm((P * (x.e < 0)[:, None]).dot(q)) ** 2)     # odds to find this lump filled in the empty state
        heat = lambda beta: float((abs(V.T @ q) ** 2 / (1 + np.exp(np.clip(beta * v, -500, 500)))).sum())
        off.append(abs(heat(2 * pi) / filled - 1))
        tries = np.linspace(.8, 1.2, 401)
        fit.append(tries[np.argmin([abs(heat(2 * pi * f) - filled) for f in tries])])
    warmth.append(max(off))
    best_fit.append(max(abs(f - 1) for f in fit))
check("The edge of a room looks warm: the odds for a lump are those of the temperature 1/2pi that goes with a boost", warmth[-1] < 1e-4 and max(best_fit) < .05 and best_fit[-1] < .003,
      few(warmth) + "; the best temperature is off by " + ", ".join(f"{f:.3f}" for f in best_fit))
per = [half[L] / (L + 1.5) ** 2 for L in long]
check("The price of a cut grows like its area in units of the blur, not like the room", max(per) / min(per) < 1.1, ", ".join(f"{x:.3f}" for x in per))
root = {L: price(L, lambda w: w > 0, lambda v: 2 * np.log(np.sqrt(np.clip(v, 0, 1)) + np.sqrt(np.clip(1 - v, 0, 1))).sum()) for L in long}
spare = [(pi * (8 * L) ** 2 - root[L]) / 2 for L in long]
check("Let the edge have as many ways as its area says, with a blur of 8 Planck lengths, fewer when matter is inside. What is too heavy for the room has odds below exp(-this)", min(spare) > 1e3, ", ".join(f"{s:.0f}" for s in spare))
few_modes = np.linalg.eigvalsh((lambda V: V.T @ V)(r[0].U[:, r[0].w > 0][r[0].e < 0]))
few_modes = few_modes[np.argsort(abs(few_modes - .5))[:4]]
seen = np.array([np.prod([v if m >> i & 1 else 1 - v for i, v in enumerate(few_modes)]) for m in range(16)])
gap = []
for D in (1e4, 1e6, 1e8):
    ways = np.round(D * seen)                                         # whole numbers
    gap.append(abs(ways / ways.sum() - seen).max())
check("So counted, no alternative is preferred and still the visible odds are uneven. The error is one part in the number of ways", all(g < 1 / D for g, D in zip(gap, (1e4, 1e6, 1e8))) and np.ptp(seen) > .1, few(gap))

print("\n       The errors in the world with L = 8:")
for code in sorted(table):
    print(f"       {code}: {table[code]}")
print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
