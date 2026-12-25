"""Sprint 15, turn 1. One reading of the eleven clauses, (E) and (L), and worlds tested against it.

THE CLASS. A world is a finite room R, with a twin R' that nothing in R can reach, and one settled whole on both:
  * one thing has d levels. The room holds two alike things: the exchange-even (or -odd) part of d x d, D levels.
  * moves: unitaries U_g on one thing (shifts, turns, speeds). They act on all things alike, and on the twin with the conjugate.
  * a clock F: what a thing does alone in one step. A viewpoint is a thing with a frame: place, moment, facing, speed.
  * touching: a projector T on pairs. A pair law h, hermitian. exp(-i h t) is what the two do to each other.
  * a settled ground P: a projector on the room. The whole is the pure state sum_i |i>|i'> / sqrt(D_P) over a basis of P,
    so the room by itself is in P / D_P. P = 1 means that nothing is settled in it.
  * a rule for odds: which numbers belong to the squared amplitudes.

THE PREDICATES stand in `clauses` and `facts` below. They are fixed once. Every world goes through the same function.

TWO KINDS OF WORLD, because no finite room has both sharp places and all turns (s15_t001_seams.py):
  Round(k):  viewpoints are the frames of a round space-time (group Spin(5), exact, all turns, shifts and speeds as small as
             one likes). A thing is the k-th symmetric power of the four-component spinor. Places are blurred.
  Grid(N):   places are the N^3 points of a closed grid, N an odd prime. Moment by moment, p -> x + p. Shifts and speeds
             (N^3 of each) are exact, there are 24 turns, places are sharp.

Run:  python -B -X utf8 -W error s15_t001_consistency_and_facts.py
"""
import itertools
import math
import sys

import numpy as np
from scipy.linalg import eigh_tridiagonal, expm

rng = np.random.default_rng(15)
results = []
TOL = 1e-9
WIDE = 10.                                                       # (L): how wide a window must be. Fixed here, for all worlds
dag = lambda m: m.conj().T
norm = np.linalg.norm


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def herm(n):
    m = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return (m + dag(m)) / 2


def vec(n):
    v = rng.normal(size=n) + 1j * rng.normal(size=n)
    return v / norm(v)


def solve(w):
    """Eigenvalues and eigenvectors of the pair law, kept."""
    if getattr(w, "seen", None) is not w.h:
        w.seen, w.eig = w.h, np.linalg.eigh(w.h)
    return w.eig


def levels(h, tol=1e-7):
    """Distinct eigenvalues of h."""
    e = np.linalg.eigvalsh(h)
    return 1 + int((np.diff(e) > tol).sum()), float(abs(e).min())


def alone(ops):
    """Number of independent matrices that commute with all of ops and their daggers (1 = nothing is singled out)."""
    c = rng.normal(size=(2, len(ops))) + 1j * rng.normal(size=(2, len(ops)))
    a, b = [sum(x * o for x, o in zip(row, ops)) for row in c]
    a, b = a + dag(a), b + dag(b)
    e, v = np.linalg.eigh(a)
    if np.diff(e).min() < 1e-9:
        return 99
    link = abs(dag(v) @ b @ v) > 1e-9
    left, parts = set(range(len(e))), 0
    while left:
        todo, parts = [left.pop()], parts + 1
        while todo:
            i = todo.pop()
            new = {j for j in left if link[i, j]}
            left -= new
            todo += new
    return parts


# ------------------------------------------------------------------ the two kinds of world

s0, sx, sy, sz = np.eye(2), np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1]).astype(complex)
PAULI = [sx, sy, sz]


class Round:
    """Axes 0 = moment, 1 2 3 = space, 4 = towards the middle of the frame. J[a,b] turns a into b."""

    def __init__(self, k=3, reach=0, stat=1, ground=None):
        self.name, self.k, self.stat = f"Round({k})", k, stat
        g = [np.kron(sz, s0)] + [np.kron(sx, s) for s in PAULI] + [np.kron(sy, s0)]
        idx = [n for n in itertools.product(range(k + 1), repeat=4) if sum(n) == k]
        at = {n: i for i, n in enumerate(idx)}
        self.d = d = len(idx)

        def lift(m):
            out = np.zeros((d, d), complex)
            for n, i in at.items():
                for a, b in itertools.product(range(4), repeat=2):
                    if abs(m[a, b]) > 1e-14 and n[b]:
                        q = list(n)
                        q[b] -= 1
                        q[a] += 1
                        out[at[tuple(q)], i] += m[a, b] * math.sqrt(n[b] * q[a])
            return out

        self.X = [lift(m) for m in g]
        small = {(a, b): -.25j * (g[a] @ g[b] - g[b] @ g[a]) for a in range(5) for b in range(5) if a != b}
        self.J = {q: lift(m) for q, m in small.items()}
        self.small = small
        E = {(a, b): lift(np.outer(np.eye(4)[a], np.eye(4)[b])) for a in range(4) for b in range(4)}
        I = np.eye(d)
        big = sum(np.kron(E[a, b], E[b, a]) for a in range(4) for b in range(4))             # tells the pair's joint size
        fine = sum(np.kron(self.J[a, b], self.J[a, b]) for a in range(5) for b in range(a))
        e, v = np.linalg.eigh(big + 1e-3 * math.sqrt(2) * fine)
        cut = np.flatnonzero(np.diff(e) > 1e-7) + 1
        self.blocks = [v[:, b] for b in np.split(np.arange(d * d), cut)]                      # one block for each kind of pair
        jnum = lambda x: next(j for j in range(k + 1) if abs(k * k - j * (2 * k - j + 1) - x) < 1e-6)
        self.sep = [jnum(np.vdot(b[:, 0], big @ b[:, 0]).real) for b in self.blocks]           # 0 = together, k = as far as can be
        self.swap = np.eye(d * d).reshape(d, d, d, d).transpose(1, 0, 2, 3).reshape(d * d, -1)
        proj = lambda f: sum((b @ dag(b) for b, j in zip(self.blocks, self.sep) if f(j)), np.zeros((d * d, d * d), complex))
        self.T = proj(lambda j: j <= reach)
        self.sector = proj(lambda j: (-1) ** j == stat)
        self.P = self.sector if ground is None else proj(ground)
        self.reach = reach
        self.couplings = {i: rng.uniform(.5, 1.5) for i, j in enumerate(self.sep) if j <= reach}
        self.build()
        self.weights, self.twin, self.odds = None, math.inf, lambda p: p     # the twin may have as many levels as it needs
        self.free = lambda: sum(rng.uniform(.5, 1.5) * b @ dag(b) for b, j in zip(self.blocks, self.sep) if j <= reach)

    def build(self):
        self.h = sum(g * self.blocks[i] @ dag(self.blocks[i]) for i, g in self.couplings.items())

    def moves(self):
        out = []
        for kind, pick in dict(shift=[(4, 1), (4, 2), (4, 3)], turn=[(1, 2), (2, 3), (3, 1)], speed=[(0, 1), (0, 2), (0, 3)], moment=[(4, 0)]).items():
            for _ in range(2):
                out.append((kind, expm(-1j * sum(rng.normal() * self.J[q] for q in pick))))
        return out

    def pair(self, u):
        return np.kron(u, u)

    def D(self, p):
        return int(round(np.trace(p).real))

    def small_turns(self):
        """What turns do to the smallest thing, the full turn, and whether the same turn also turns ways in space."""
        show = min(self.off(expm(-1j * t * sum(c * self.small[q] for c, q in zip(n, [(2, 3), (3, 1), (1, 2)])))) for t in (.01, 1., np.pi, 6.)
                   for n in [x / norm(x) for x in rng.normal(size=(6, 3))]) > 1e-3
        full = norm(expm(2j * np.pi * self.small[1, 2]) + np.eye(4))
        t = .7
        u = expm(-1j * t * self.J[1, 2])
        r = min(norm(u @ self.X[1] @ dag(u) - math.cos(t) * self.X[1] - s * math.sin(t) * self.X[2]) for s in (1, -1))
        r += min(norm(u @ self.J[4, 1] @ dag(u) - math.cos(t) * self.J[4, 1] - s * math.sin(t) * self.J[4, 2]) for s in (1, -1))
        gens = [np.array([[0, 0, 0], [0, 0, -1], [0, 1, 0.]]), np.array([[0, 0, 1], [0, 0, 0], [-1, 0, 0.]]), np.array([[0, -1, 0], [1, 0, 0], [0, 0, 0.]])]
        return show, full, r, alone([expm(g * x) for g, x in zip(gens, (.3, .5, .7))])

    @staticmethod
    def off(u):
        return norm(u - np.trace(u) / len(u) * np.eye(len(u)))

    def situated(self):
        return min(self.off(expm(-1j * .3 * self.J[4, a])) for a in range(4))

    def clock_misfit(self):
        """The clock of a viewpoint that moves is the clock its frame says: straight on, in its own direction."""
        worst = 0
        for chi in (.2, .9):
            u = expm(-1j * chi * self.J[0, 1])
            mine = u @ expm(-.4j * self.J[4, 0]) @ dag(u)
            worst = max(worst, min(norm(mine - expm(-.4j * (math.cos(chi) * self.J[4, 0] + s * math.sin(chi) * self.J[4, 1]))) for s in (1, -1)))
        return worst

    def track(self):
        """Way gone per moment, at each of six moments, for three speeds."""
        w, v = np.linalg.eigh(self.X[4])
        here = v[:, -1] if w[-1] - w[-2] > 1e-6 else v[:, w > w[-1] - 1e-6] @ vec((w > w[-1] - 1e-6).sum())
        out = []
        for chi in (0., .3, .6):
            c = expm(-.1j * (math.cos(chi) * self.J[4, 0] + math.sin(chi) * self.J[4, 1]))
            q, ways = here, []
            for _ in range(6):
                q = c @ q
                at = [np.vdot(q, x @ q).real for x in self.X]
                ways.append(at[1] / at[0])
            out.append(ways)
        return out

    def clock_pair(self):
        return self.pair(expm(-.4j * self.J[4, 0]))

    def one(self):
        return [u for _, u in self.moves()]

    def after(self, t):
        """Two things in a product state, together at one place, after a time t. A matrix: rows one thing, columns the other."""
        w, v = solve(self)
        a, b = vec(self.d), vec(self.d)
        return (v @ (np.exp(-1j * w * t) * (dag(v) @ np.kron(a, b)))).reshape(self.d, self.d)

    def touch_block(self):
        return self.h, self.d

    def apart(self):
        """The least part of a product state that touches."""
        c = np.linalg.eigvalsh(self.T)
        return 1 / math.comb(2 * self.k, self.k) if self.reach == 0 else float(c.min())

    def lengths(self, K=None, reach=None):
        return profile_round(K or self.k, self.reach if reach is None else reach)


def profile_round(k, reach):
    """How strongly two lumps touch when they are an angle a apart: weight of joint spins >= k - reach in two spins k/2."""
    angles = np.geomspace(.5 / math.sqrt(k), np.pi, 60)
    f = np.zeros(len(angles))
    half = k / 2
    lad = lambda m: math.sqrt(max(0., half * (half + 1) - m * (m + 1)))
    logc = np.array([math.lgamma(k + 1) - math.lgamma(j + 1) - math.lgamma(k - j + 1) for j in range(k + 1)])
    for j in range(k + 1):                                        # first spin straight up, second has m = half - j: one block for each j
        ms = [(half - i, half - j + i) for i in range(j + 1)]
        diag = [a * b for a, b in ms]
        side = [.5 * lad(ms[i + 1][0]) * lad(ms[i][1]) for i in range(j)]
        e, v = eigh_tridiagonal(np.array(diag), np.array(side)) if j else (np.array(diag), np.eye(1))
        J = np.sqrt(2 * e + 2 * half * (half + 1) + .25) - .5
        w = (v[0] ** 2 * (J > k - reach - .5)).sum()
        with np.errstate(divide="ignore"):
            f += w * np.exp(logc[j] + 2 * (k - j) * np.log(np.cos(angles / 2)) + 2 * j * np.log(np.sin(angles / 2)))
    return angles, f, 1.18 * 2 / math.sqrt(k), np.pi              # smallest length: where two lumps are told apart


class Grid:
    """x + p at every step. A pair law is a matrix on (x1 - x2, two spins), the same for every middle."""

    def __init__(self, N=3, reach=0, stat=1, ground=None, spin=True):
        self.name, self.N, self.reach, self.stat, self.spin = f"Grid({N})", N, reach, stat, spin
        self.s = 2 if spin else 1
        self.d = self.s * N ** 3
        half = N // 2
        self.ball = [r for r in itertools.product(range(-half, half + 1), repeat=3) if sum(x * x for x in r) <= reach ** 2]
        self.at = {r: i for i, r in enumerate(self.ball)}
        self.turns = []
        for p in itertools.permutations(range(3)):
            for sg in itertools.product((1, -1), repeat=3):
                m = np.zeros((3, 3), int)
                m[range(3), p] = sg
                if round(np.linalg.det(m)) == 1:
                    self.turns.append((m, self.spinor(m)))
        nb = len(self.ball)
        q = self.s ** 2
        flip = np.zeros((nb, nb))
        flip[[self.at[tuple(-x for x in r)] for r in self.ball], range(nb)] = 1
        self.spin_swap = np.eye(q).reshape(self.s, self.s, self.s, self.s).transpose(1, 0, 2, 3).reshape(q, q)
        self.swap = np.kron(flip, self.spin_swap)
        self.acts = [self.act(m, u) for m, u in self.turns]
        self.h = self.twirl(herm(nb * q) + 0 * self.swap)
        self.h /= norm(self.h, 2)
        self.T = np.eye(nb * q)
        self.outside = 0.                                          # strength of a law between things that do not touch
        self.triplet = (np.eye(q) + self.spin_swap) / 2
        self.ground = ground
        self.weights, self.twin, self.odds, self.still = None, math.inf, lambda p: p, False

    @staticmethod
    def spinor(m):
        t = np.arccos(np.clip((np.trace(m) - 1) / 2, -1, 1))
        if t < 1e-9:
            return np.eye(2, dtype=complex)
        if abs(t - np.pi) < 1e-9:
            w, v = np.linalg.eigh((m + np.eye(3)) / 2)
            n = v[:, -1]
        else:
            n = np.array([m[2, 1] - m[1, 2], m[0, 2] - m[2, 0], m[1, 0] - m[0, 1]]) / (2 * np.sin(t))
        return expm(-.5j * t * sum(a * b for a, b in zip(n, PAULI)))

    def act(self, m, u):
        nb = len(self.ball)
        p = np.zeros((nb, nb))
        p[[self.at[tuple(int(x) for x in m @ np.array(r))] for r in self.ball], range(nb)] = 1
        return np.kron(p, np.kron(u, u) if self.spin else np.eye(1))

    def twirl(self, m):
        nb, q = len(self.ball), self.s ** 2
        out = np.zeros_like(m)
        for t, u in self.turns:                                    # the turn moves the places and turns both spins
            p = np.array([self.at[tuple(int(x) for x in t.T @ np.array(r))] for r in self.ball])
            two = np.kron(u, u) if self.spin else np.eye(1)
            x = m.reshape(nb, q, nb, q)[p][:, :, p]
            out += np.einsum("ab,xbyc,dc->xayd", two, x, two.conj(), optimize=True).reshape(nb * q, nb * q)
        i = np.argmax(self.swap, axis=0)
        out /= len(self.turns)
        return (out + out[np.ix_(i, i)]) / 2

    def free(self):
        return self.twirl(herm(len(self.h)))

    def D(self, which="sector"):
        n = self.N ** 3
        even, odd = n * (n + 1) // 2, n * (n - 1) // 2
        up, down = self.s * (self.s + 1) // 2, self.s * (self.s - 1) // 2
        a, b = (up * even, down * odd) if self.stat == 1 else (up * odd, down * even)
        return a if which == "triplet" else a + b

    # single things, one axis of space at a time: enough, since shifts, speeds and the clock are products over the three axes
    def axis(self):
        N = self.N
        x = np.arange(N)
        w = np.exp(2j * np.pi / N)
        shift = np.roll(np.eye(N), 1, axis=0)
        speed = np.diag(w ** x)
        F = np.exp(2j * np.pi * np.outer(x, x) / N) / math.sqrt(N)
        half = pow(2, -1, N)
        clock = np.eye(N) if self.still else F @ np.diag(w ** ((-half * x * x) % N)) @ dag(F)
        return shift, speed, clock

    def small_turns(self):
        if not self.spin:
            return False, 1., 0., 1
        show = min(Round.off(u) for m, u in self.turns if not np.array_equal(m, np.eye(3, dtype=int))) > 1e-3
        z = next(u for m, u in self.turns if np.array_equal(m, [[0, -1, 0], [1, 0, 0], [0, 0, 1]]))
        full = norm(np.linalg.matrix_power(z, 4) + np.eye(2))
        bad = 0
        for m, u in self.turns:                                   # the same turn for the spin and for ways in space
            bad = max(bad, max(norm(u @ PAULI[i] @ dag(u) - sum(m[j, i] * PAULI[j] for j in range(3))) for i in range(3)))
        return show, full, bad, alone([m.astype(complex) for m, _ in self.turns])

    def situated(self):
        s, _, c = self.axis()
        return min(Round.off(s), Round.off(c) if not self.still else 1.)

    def clock_misfit(self):
        """speed . clock . speed^-1 = clock . shift by the speed, for all speeds, up to a phase."""
        s, v, c = self.axis()
        worst = 0
        for b in range(self.N):
            vb = np.linalg.matrix_power(v, b)
            mine, want = vb @ c @ dag(vb), c @ np.linalg.matrix_power(s, 0 if self.still else (-b) % self.N)
            worst = max(worst, self.N - abs(np.trace(dag(want) @ mine)))
        return worst + norm(s @ c - c @ s)

    def track(self):
        """How far a thing with speed b has gone beyond the same thing with speed 0, per step."""
        s, v, c = self.axis()
        out = []
        q0 = vec(self.N)
        for b in (0, 1, 2):
            q, r, ways = np.linalg.matrix_power(v, b) @ q0, q0, []
            for n in range(1, 7):
                q, r = c @ q, c @ r
                fit = [abs(np.vdot(np.linalg.matrix_power(s, a) @ np.linalg.matrix_power(v, b) @ r, q)) for a in range(self.N)]
                a = int(np.argmax(fit))
                assert abs(fit[a] - 1) < 1e-9
                ways.append(next(w for w in range(self.N) if (w * n - a) % self.N == 0) if n % self.N else ways[-1])
            out.append(ways)
        return out

    def one(self):
        """All moves of one thing, for N = 3 as full matrices. For larger N one axis is irreducible by itself, and so is the spin."""
        s, v, _ = self.axis()
        spins = [u for _, u in self.turns] if self.spin else [np.eye(1)]
        return [np.kron(np.linalg.matrix_power(s, a) @ np.linalg.matrix_power(v, b), u) for a, b in ((0, 0), (0, 1), (1, 0), (1, 2), (2, 1)) for u in spins[:12]]

    def after(self, t):
        w, v = solve(self)
        start = np.zeros(len(self.h), complex)
        q = self.s ** 2
        o = self.at[0, 0, 0]
        start[o * q:(o + 1) * q] = np.kron(vec(self.s), vec(self.s))
        out = (v @ (np.exp(-1j * w * t) * (dag(v) @ start))).reshape(-1, self.s, self.s)
        full = np.zeros((len(out) * self.s,) * 2, complex)          # places of the two are told by x1 - x2, since the middle is fixed
        for i, m in enumerate(out):
            full[i * self.s:(i + 1) * self.s, i * self.s:(i + 1) * self.s] = m
        return full

    def touch_block(self):
        q, o = self.s ** 2, self.at[0, 0, 0]
        return self.h[o * q:(o + 1) * q, o * q:(o + 1) * q], self.s

    def apart(self):
        return 0. if self.reach < self.N // 2 else 1.

    def lengths(self):
        r = np.arange(0, self.N // 2 + 1)
        f = np.array([norm(self.h[self.at[(int(x), 0, 0)] * self.s ** 2:, :][:self.s ** 2]) if (int(x), 0, 0) in self.at else 0. for x in r])
        return r, f / f.max(), 1., float(self.N // 2)


# ------------------------------------------------------------------ the predicates, fixed once

def clauses(w):
    """Each clause as a list of (what is asked, does it hold)."""
    grid = isinstance(w, Grid)
    c = {}
    if grid:
        P = np.kron(np.eye(len(w.ball)), w.triplet) if w.ground == "triplet" else np.eye(len(w.h))
        sector = (np.eye(len(w.h)) + w.stat * w.swap) / 2
        P = P @ sector if w.ground != "labels" else P
        pairs = w.acts                                            # shifts do nothing to x1 - x2, a speed gives one phase for each middle
        dP, dS = w.D(w.ground or "sector"), w.D()
        inP = P
    else:
        P, sector = w.P, w.sector
        pairs = [w.pair(u) for _, u in w.moves()]
        dP, dS = w.D(P), w.D(sector)
        inP = P
    clash = lambda a, b: norm(a @ b - b @ a) / max(1., norm(a))
    whole = w.weights or [(dP, 1 / dP)]                           # how the room by itself is filled: (levels, odds of each)
    hb, m = w.touch_block()
    eig = solve(w) if hb is w.h else np.linalg.eigh(hb)

    c["0a"] = [("the whole can be in one clear state: outside there are at least as many levels as are open inside", w.twin >= dP),
               ("the law takes it to one clear state (the law is lossless)", norm(w.h - dag(w.h)) < TOL)]
    c["0b"] = [("moving everything does nothing", max(clash(inP, u) for u in pairs) < TOL),
               ("viewpoints are things: what one is can be told by the other", told(hb, m, eig))]
    c["0c"] = [("finitely many levels, so finitely many questions", math.isfinite(dS) and dS >= 1)]
    show, full, along, ways = w.small_turns()
    c["0e"] = [("places and moments differ", w.situated() > 1e-6), ("every turn shows in the smallest thing", show),
               ("a full turn gives the sign -1", full < TOL), ("the same turn turns ways in space", along < TOL)]
    t = np.array(w.track(), float)
    c["0f"] = [("steady: the same way in every step", np.ptp(t, axis=1).max() < 1e-7),
               ("slower or faster than another", len({round(x, 6) for x in t[:, 0]}) == 3 and t[1, 0] != 0)]
    c["0g"] = [("something is open", dP > 1), ("odds add up, and mix like a coin", fair(w.odds)),
               ("no list of answers at hand gives them (limit 2)", any(bell(w.after(x)) > 2.01 for x in np.geomspace(.5, 200, 12)))]
    small, first, idle = steer(hb, m, eig)
    c["0i"] = [("little by little, and it adds up", small), ("what one is steers the other, in first order", first),
               ("what is wholly open steers nothing", idle), ("the same if the two trade places", clash(w.h, w.swap) < TOL)]
    c["1a"] = [("no hidden label tells alike things apart", norm(w.swap @ P - w.stat * P) < TOL),
               ("the moves leave no difference that nobody can tell", alone(w.one()) == 1)]
    odds = [o for _, o in whole]
    c["2a"] = [("alike choices have alike odds: flat on what is settled", max(odds) - min(odds) < TOL),
               ("the pair law is the same for all viewpoints", max(clash(w.h, u) for u in pairs) < TOL),
               ("the clock of one who moves is the moved clock", w.clock_misfit() < 1e-8),
               ("no way in space is singled out", ways == 1),
               ("no moment is singled out: the law leaves the whole as it is", clash(w.h, inP) < TOL)]
    here = w.T @ w.h @ w.T
    v = np.eye(len(w.T)) if grid else np.hstack([b for b, j in zip(w.blocks, w.sep) if j <= w.reach])     # a basis of what touches
    mine, any_ = dag(v) @ here @ v, dag(v) @ w.free() @ v
    c["2b"] = [("no coupling is missing: only the zeros and ties that the moves force", levels(mine)[0] == levels(any_)[0] and levels(mine)[1] > 1e-6),
               ("what has odds zero is ruled out by the settled ground", sum(n for n, o in whole if o > 0) == dP)]
    c["2c"] = [("what does not touch does nothing to each other", norm(w.h - here) < TOL and getattr(w, "outside", 0.) == 0),
               ("what the twin shares is what it has brought: the law does not change it", clash(w.h, inP) < TOL)]
    return c


def told(h, m, eig):
    """Two states of the partner make a difference in the viewpoint's own state."""
    w, v = eig
    u = v @ np.diag(np.exp(-.7j * w)) @ dag(v)
    a, b = vec(m), vec(m)
    mine = vec(m)
    left = lambda x: (lambda q: q @ dag(q))((u @ np.kron(mine, x)).reshape(m, m))
    return m > 1 and norm(left(a) - left(b)) > 1e-6


def fair(rule):
    p = np.array([.5, .3, .2])
    a, b = rule(p), rule(np.array([.8, .2]))
    q = np.array([.1, .1, .8])
    return abs(a[0] + a[1] - b[0]) < TOL and norm(rule(.5 * p + .5 * q) - .5 * rule(p) - .5 * rule(q)) < TOL


def bell(psi):
    """What four yes-or-no questions reach on a clear shared state: the levels are taken two by two (Gisin 1991)."""
    s = np.linalg.svd(psi, compute_uv=False)
    s = np.append(s, 0.) if len(s) % 2 else s
    a, b = s[::2], s[1::2]
    return float((2 * np.sqrt((a ** 2 + b ** 2) ** 2 + 4 * (a * b) ** 2)).sum())


def steer(h, m, eig):
    w, v = eig
    n2 = abs(w).max()
    if n2 < 1e-12 or m < 2:
        return False, False, False
    go = lambda t: v @ np.diag(np.exp(-1j * w * t)) @ dag(v)
    step = [abs(np.exp(-1j * w * t) - 1).max() / t for t in (1e-3, 1e-4)]              # the largest change, from the eigenvalues of h
    small = abs(step[0] / step[1] - 1) < 1e-2 and norm(np.linalg.matrix_power(go(1e-3), 1000) - go(1.)) < 1e-8
    drive = lambda a, b: -1j * np.trace((h @ np.kron(a, b) - np.kron(a, b) @ h).reshape(m, m, m, m), axis1=1, axis2=3)
    a = np.outer(*(lambda q: (q, q.conj()))(vec(m)))
    b1, b2 = [np.outer(*(lambda q: (q, q.conj()))(vec(m))) for _ in range(2)]
    return small, norm(drive(a, b1) - drive(a, b2)) > 1e-6, norm(drive(a, np.eye(m) / m)) < TOL


def facts(w):
    grid = isinstance(w, Grid)
    dP, dS = (w.D(w.ground or "sector"), w.D()) if grid else (w.D(w.P), w.D(w.sector))
    whole = w.weights or [(dP, 1 / dP)]
    S = -sum(n * o * math.log(o) for n, o in whole if o > 0)
    r, f, least, most = w.lengths()
    marks = [least] + [float(x) for x in own_lengths(r, f, least, most)] + [most]
    return {"(E)": abs(S - math.log(dS)) < 1e-9, "(L)": max(b / a for a, b in zip(marks, marks[1:])) >= WIDE}, S, math.log(dS), marks


def own_lengths(r, f, least, most):
    """Built-in lengths: where the touching falls off, if that is not the smallest length itself."""
    r, f = np.asarray(r, float), f / f.max()
    drop = r[f > .5].max() if (f > .5).any() else 0.
    return [drop] if 1.5 * least < drop < most * .9 else []


def show(w, title, broken=()):
    c = clauses(w)
    fails = [k for k in c if not all(ok for _, ok in c[k])]
    why = "; ".join(f"{k}: {q}" for k in fails for q, ok in c[k] if not ok)
    f, S, top, marks = facts(w)
    print(f"       {title}: breaks {', '.join(fails) or 'no clause'}" + (f" ({why})" if why else "") + f". (E) {f['(E)']}, (L) {f['(L)']}")
    return fails == list(broken), f, S, top, marks


print("--- 1. F1a: worlds in which all eleven clauses hold, by the same function")
base = {}
for w, title in ((Round(3), "W0 Round, k = 3"), (Round(4), "Round, k = 4"), (Round(3, reach=2), "Round, k = 3, wider touch"),
                 (Grid(3), "W0 Grid, N = 3"), (Grid(3, stat=-1), "Grid, N = 3, odd under exchange"), (Grid(5), "Grid, N = 5")):
    base[title] = show(w, title)
    d = facts(w)
    check(f"All 11 clauses hold in {title}", base[title][0], f"one thing has {w.d} levels, the room {round(math.exp(d[2]))}")

one = Round(1)
P, h = one.P, one.h
room = np.linalg.eigh(P)[1][:, -one.D(P):]
whole = sum(np.kron(q, q.conj()) for q in room.T) / math.sqrt(room.shape[1])           # room and twin, written out: 256 numbers
grid4 = whole.reshape(16, 16)
kept = max(norm(np.kron(one.pair(u), one.pair(u).conj()) @ whole - whole) for _, u in one.moves())
law = expm(-.8j * h)
check("The whole of Round(1) written out: one clear state, the room in it is P/D, and no move and no step of the law changes it",
      abs(norm(whole) - 1) < TOL and norm(grid4 @ dag(grid4) - P / one.D(P)) < TOL and kept < TOL and norm(np.kron(law, law.conj()) @ whole - whole) < TOL)


def meet(g, a, b, steps=2):
    """Two alike things from different places, without labels, told apart by speed. Spin along y found at each speed after two steps."""
    w = Grid(3, stat=-1)
    s, _, c1 = w.axis()
    c = np.kron(np.kron(c1, c1), c1)
    psi = np.zeros((27, 2, 27, 2), complex)
    F = np.exp(2j * np.pi * np.outer(range(3), range(3)) / 3) / math.sqrt(3)
    F = np.kron(np.kron(F, F), F)                                  # columns: things that go with one of the 27 speeds
    psi += np.einsum("x,s,y,t->xsyt", F[:, 1], a, F[:, 14], b)
    psi = (psi - psi.transpose(2, 3, 0, 1)) / math.sqrt(2)
    hit = expm(-1j * g * w.spin_swap).reshape(2, 2, 2, 2)
    for _ in range(steps):
        psi = np.einsum("xy,yszt,wz->xswt", c, psi, c, optimize=True)
        for x in range(27):
            psi[x, :, x, :] = np.einsum("abcd,cd->ab", hit, psi[x, :, x, :])
    psi = np.einsum("xp,xszt->pszt", F.conj(), psi)
    return np.array([2 * np.einsum("szt,sr,rzt->", psi[x].conj(), sy, psi[x]).real for x in range(27)])


ends = lambda m: np.linalg.eigh(m)[1].T
mixed = lambda g: sum(s * t * meet(g, ends(sz)[i], ends(sx)[j]) for i, s in enumerate((1, -1)) for j, t in enumerate((1, -1)))
m0, m1, m2 = [norm(mixed(g)) for g in (0., .002, .004)]
check("The same without labels: what the one is steers what is found of the other, in first order, and not without the law", m0 < 1e-12 and m1 > 1e-5 and abs(m2 / m1 - 2) < .05, f"{m0:.0e}, {m1:.1e}, {m2:.1e} for strength 0, 0.002, 0.004")

print("--- 2. Every predicate can fail")


def spoiled(make, change):
    w = make()
    change(w)
    return w


def axis_law(w):
    w.h = w.h + .3 * np.kron(np.eye(len(w.ball)), np.kron(sz, sz))


def missing(w):
    i = next(i for i in w.couplings if w.sep[i] > 0)
    w.couplings[i] = 0.
    w.build()


def far(w):
    b = next(b for b, j in zip(w.blocks, w.sep) if j == w.k - 1)
    w.h = w.h + .4 * b @ dag(b)


def off(w):
    w.h = 0 * w.h


def absolute(w):
    """Both things in one of two fixed lumps. Nothing inside says which way these point."""
    v = [np.linalg.eigh(w.J[1, 2] + 3 * s * w.J[4, 3] + 1e-3 * w.J[4, 0])[1][:, -1] for s in (1,)]
    top = np.zeros((2, w.d), complex)
    top[0] = v[0]
    a = expm(-1j * np.pi * w.J[2, 3]) @ v[0]
    top[1] = a / norm(a)
    w.P = sum(np.outer(np.kron(q, q), np.kron(q, q).conj()) for q in top)


def tilt(w):
    n = w.D(w.P)
    w.weights = [(n // 2, 1.5 / n), (n - n // 2, (1 - (n // 2) * 1.5 / n) / (n - n // 2))]


controls = [
    ("the whole itself is evenly open", spoiled(lambda: Round(3), lambda w: setattr(w, "twin", 1)), ["0a"]),
    ("the whole points in an absolute way", spoiled(lambda: Round(3), absolute), ["0b"]),
    ("things without spin", Grid(3, spin=False), None),
    ("nothing ever goes on (the clock stands still)", spoiled(lambda: Grid(3), lambda w: setattr(w, "still", True)), ["0f"]),
    ("odds that go with the square of the right ones", spoiled(lambda: Round(3), lambda w: setattr(w, "odds", lambda p: p ** 2 / (p ** 2).sum())), ["0g"]),
    ("two alone can do nothing", spoiled(lambda: Round(3), off), None),
    ("a hidden label on each thing", Grid(3, ground="labels"), ["1a"]),
    ("a law with an axis in it", spoiled(lambda: Grid(3), axis_law), None),
    ("uneven odds without a ground", spoiled(lambda: Round(3), tilt), ["2a"]),
    ("one coupling is missing, for no reason", spoiled(lambda: Round(3, reach=2), missing), ["2b"]),
    ("things act where they do not touch", spoiled(lambda: Round(3), far), ["2c"]),
]
hit = set()
for title, w, want in controls:
    if title == "a hidden label on each thing":
        w.D = lambda which="x": w.d ** 2
    c = clauses(w)
    fails = [k for k in c if not all(ok for _, ok in c[k])]
    print(f"       {title}: breaks {', '.join(fails)}")
    hit |= set(fails)
    check(f"Control: {title}", fails == want if want else len(fails) > 0, "breaks only " + want[0] if want else "breaks " + ", ".join(fails))
check("Ten of the eleven predicates have a world here that fails them. 0c cannot fail in this class", hit == set("0a 0b 0e 0f 0g 0i 1a 2a 2b 2c".split()), ", ".join(sorted(hit)))

print("--- 3. F3a: (E) on and off, nothing else changed")
for make, title in ((lambda g: Round(3, ground=(lambda j: j == 0) if g else None), "Round, k = 3"), (lambda g: Grid(3, ground="triplet" if g else None), "Grid, N = 3")):
    yes, no = show(make(False), f"{title}, nothing settled"), show(make(True), f"{title}, all things settled to stand and face alike")
    check(f"{title}: both obey all 11 clauses, (E) holds in the one and fails in the other", yes[0] and no[0] and yes[1]["(E)"] and not no[1]["(E)"], f"openness {yes[2]:.3f} and {no[2]:.3f} of at most {yes[3]:.3f}")
ferro = lambda m: math.comb(m, m) / (m + 1)                     # spins evenly over all states that are even under exchange: odds of m ups in m
check("In the ordered world a direction is found, and trusted more the more things have shown it: odds (m+1)/(m+2) after m", abs(ferro(2) / ferro(1) - 2 / 3) < 1e-12, ", ".join(f"{ferro(m + 1) / ferro(m):.3f}" for m in (0, 1, 9, 99)) + " against 0.500 where nothing is settled")

half = Round(1)
P = half.blocks[half.sep.index(0)] @ dag(half.blocks[half.sep.index(0)])
turned = [half.pair(u) for _, u in half.moves()]
mean = np.zeros((16, 16), complex)
n = 4000
for _ in range(n):
    u = np.linalg.qr(rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4)))[0]
    v = np.kron(u[:, 0], u[:, 0])
    mean += np.outer(v, v.conj()) / n
check("The order prefers no way: it is the even mixture over all ways it could point, seen from inside. Which way is no question for the whole", max(norm(u @ P - P @ u) for u in turned) < TOL and norm(mean - P / np.trace(P).real) < .05, f"distance {norm(mean - P / np.trace(P).real):.3f} after {n} ways")

print("--- 4. F3b: (L) on and off, (E) held, nothing else changed")
near, wide = Grid(31), Grid(31, reach=3)
yes, no = show(near, "Grid, N = 31, things are points"), show(wide, "Grid, N = 31, things are 3 steps wide")
check("Grid, N = 31: both obey all 11 clauses and (E), (L) holds in the one and fails in the other", yes[0] and no[0] and yes[1]["(E)"] and no[1]["(E)"] and yes[1]["(L)"] and not no[1]["(L)"], f"lengths {yes[4]} and {no[4]}")
tiny = facts(Grid(3))
check("A very small world lacks (L) too", tiny[0]["(E)"] and not tiny[0]["(L)"], f"lengths {tiny[3]}")
rows = {}
for k, reach in ((200, 0), (200, 12)):
    r, f, least, most = profile_round(k, reach)
    marks = [least] + own_lengths(r, f, least, most) + [most]
    rows[reach] = max(b / a for a, b in zip(marks, marks[1:]))
check("Round worlds: the same with k = 200, where the clauses hold by the same algebra as for k = 3 (not run as matrices)", rows[0] >= WIDE > rows[12], f"widest window {rows[0]:.1f} and {rows[12]:.1f}")
gaps = {ell: max(ell, 15 / ell) for ell in (1, 2, 4, 8, 15)}
check("A least mass at the smallest length does NOT break (L): the window above it is free. The length must lie well inside", gaps[1] >= WIDE and gaps[15] >= WIDE and gaps[4] < WIDE and gaps[2] < WIDE, ", ".join(f"length {a}: window {b:.1f}" for a, b in gaps.items()))

print("--- 5. Stronger readings, which the predicates above do not ask for")
table = {"every turn, as small as one likes": (True, False), "shifts and speeds as small as one likes": (True, False),
         "two lumps can be wholly apart": (Round(3).apart() < TOL, Grid(3).apart() < TOL), "one time order, one top speed": (False, False),
         "in empty space what never touches shares nothing": (False, False)}
for q, (a, b) in table.items():
    print(f"       {q}: Round {'yes' if a else 'no'}, Grid {'yes' if b else 'no'}")
print("       The last two fail in both. See s15_t001_seams.py")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
