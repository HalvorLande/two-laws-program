"""Sprint 15, turn 4. Harness v2, a world without a twin, and one world for each clause that it lacks.

THE CLASS. A world is a gas of registers. A register is told by things one can find: its place x, its speed w, and its
level (a or b, an inner state). So the registers are honest parts, and there is no exchange sector to leave.
  * space: the N^3 places of a closed grid, or all of Z^3 (N = None). Speeds: the same set, or a smaller one.
  * each register holds a state of dimension 2 (complex) or 3 (real). Turns: the 24 of the grid, with their action on it.
  * a step: x -> x + w for every register, then every pair that touches (distance <= touch) is changed by exp(X t),
    X antihermitian, a function of the two levels, the distance d and the relative speed r.
  * the whole: every register is paired with one other, in a stated state of the pair.
  * odds: a rule from a state and a list of answers to numbers (lowest, highest).
  * which states of the whole are counted as different.
Moves: shifts, turns, changes of speed (x -> x + b t, w -> w + b), and shifts of the moment.

The predicates stand in `clauses`. They are fixed once. No clause asks for a consequence of others (as 0i and 0b did in v1).

Run:  python -B -X utf8 -W error s15_t004_harness_v2_and_f2.py
"""
import itertools
import math
import sys
import zlib

import numpy as np
from scipy.linalg import expm

results = []
TOL, WIDE = 1e-9, 10.
norm, dag = np.linalg.norm, lambda m: m.conj().T
ORDER = "0a 0b 0c 0e 0f 0g 0i 1a 2a 2b 2c".split()
Z3 = (0, 0, 0)


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


PAULI = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1]).astype(complex)]


def spinor(m):
    t = np.arccos(np.clip((np.trace(m) - 1) / 2, -1, 1))
    if t < TOL:
        return np.eye(2, dtype=complex)
    n = np.linalg.eigh((m + np.eye(3)) / 2)[1][:, -1] if abs(t - np.pi) < TOL else np.array([m[2, 1] - m[1, 2], m[0, 2] - m[2, 0], m[1, 0] - m[0, 1]]) / (2 * np.sin(t))
    return expm(-.5j * t * sum(a * b for a, b in zip(n, PAULI)))


TURNS = []
for p in itertools.permutations(range(3)):
    for sg in itertools.product((1, -1), repeat=3):
        m = np.zeros((3, 3), int)
        m[range(3), p] = sg
        if round(np.linalg.det(m)) == 1:
            TURNS.append(m)
SPINORS = [spinor(m) for m in TURNS]
turn = lambda m, v: tuple(int(x) for x in m @ np.array(v))
add = lambda a, b, s=1: tuple(x + s * y for x, y in zip(a, b))
size2 = lambda v: sum(x * x for x in v)


class World:
    def __init__(self, N=5, **change):
        self.N, self.dim, self.real, self.inner = N, 2, False, False    # inner: turns do not show in the registers
        self.still = False                                         # only speed 0
        self.touch, self.reach = 0, 0                              # how far touching goes, and how far the law goes
        self.pairs, self.state = "levels", "opposed"               # the whole: which registers are paired, and in which state
        self.odds = born
        self.phases = False                                        # are wholes that differ by a phase counted as different?
        self.extra = None                                          # spoils the law: f(levels, d, r, x, w, t) -> antihermitian
        self.drop = self.inert = False
        self.scalar = 0.
        self.twin = False
        for k, v in change.items():
            assert hasattr(self, k), k
            setattr(self, k, v)
        if self.real:
            self.dim = 3
        d = self.dim
        self.acts = [np.eye(d) for _ in TURNS] if self.inner else [m.astype(float) for m in TURNS] if self.real else SPINORS
        self.swap = np.eye(d * d).reshape(d, d, d, d).transpose(1, 0, 2, 3).reshape(d * d, -1)
        self.kept = {}

    def wrap(self, v):
        return v if self.N is None else tuple((x + self.N // 2) % self.N - self.N // 2 for x in v)

    def group(self, same):
        """Turns, and for alike registers also the exchange, as they act on (d, r) and on pairs."""
        for m, u in zip(TURNS, self.acts):
            two = np.kron(u, u)
            yield m, two
            if same:
                yield -m, two @ self.swap

    def even(self, m, d, r, same):
        """The part of m that the moves which leave (d, r) alone allow."""
        fix = [two for g, two in self.group(same) if turn(g, d) == d and turn(g, r) == r]
        out = sum(two @ m @ dag(two) for two in fix) / len(fix)
        if self.inner:                                             # the inner turns are all of SU(2): only 1 and the swap are left
            one, s = np.eye(4) / 2, self.swap - np.eye(4) / 2
            s = s / norm(s)
            out = np.trace(out @ one) * one + np.trace(out @ s) * s
        return out

    def parts(self):
        """The simple couplings: all products of single questions, or for real registers all small real changes. The phase is left out."""
        if self.real:
            n = self.dim ** 2
            for i in range(n):
                for j in range(i):
                    m = np.zeros((n, n))
                    m[i, j], m[j, i] = 1, -1
                    yield m
        else:
            ops = [np.eye(2)] + PAULI
            for i, j in itertools.product(range(4), repeat=2):
                if i or j:
                    yield 1j * np.kron(ops[i], ops[j]) / 2

    def law(self, a, b, d, r):
        """X for two registers with levels a, b. The moves carry it from one (d, r) to all that are alike."""
        d, r = self.wrap(d), self.wrap(r)
        n = self.dim ** 2
        if size2(d) > self.reach ** 2:
            return np.zeros((n, n))
        if a > b:
            return self.swap @ self.law(b, a, add(Z3, d, -1), add(Z3, r, -1)) @ self.swap
        same = a == b
        g, two = min(((g, two) for g, two in self.group(same)), key=lambda q: (turn(q[0], d), turn(q[0], r)))
        d0, r0 = turn(g, d), turn(g, r)
        key = a, b, d0, r0
        if key not in self.kept:
            rng = np.random.default_rng(zlib.crc32(repr(key).encode()))
            m = sum(rng.choice((-1, 1)) * rng.uniform(.5, 1.5) * p for p in self.parts())
            m = self.even(m, d0, r0, same)
            if self.drop and same and r0 != Z3:                    # leave one allowed coupling out, for no reason
                s = sum(x * p for x, p in zip(r0, PAULI)) / math.sqrt(size2(r0))
                q = 1j * np.kron(s, s) / 2
                m = m - np.trace(dag(q) @ m) * q
            self.kept[key] = m
        m = dag(two) @ self.kept[key] @ two
        if self.N is None:                                         # endless speeds: a register meets endlessly many others, so the law must fade
            m = m / (1 + size2(r)) ** 3
        return 0 * m if self.inert else m + 1j * self.scalar * np.eye(n)

    def full(self, a, b, x, w, y, v, t):
        """X for register (x, w, a) and register (y, v, b) at moment t."""
        d, r = self.wrap(add(x, y, -1)), self.wrap(add(w, v, -1))
        m = self.law(a, b, d, r)
        return m if self.extra is None or size2(d) > self.reach ** 2 else m + self.extra(self, a, b, d, r, x, w, t)

    def whole(self):
        """The state of one pair in the whole."""
        n = self.dim
        if self.state == "even":
            return np.eye(n * n) / n ** 2
        if self.state == "up":
            v = np.eye(n * n)[0]
        elif self.real:
            v = np.eye(n).ravel() / math.sqrt(n)
        else:
            v = np.array([0, 1, -1, 0]) / math.sqrt(2)
        return np.outer(v, v.conj())

    def speeds(self):
        return [Z3] if self.still else [(0, 0, 0), (1, 0, 0), (2, 0, 0)]


def born(rho, answers):
    p = np.array([np.trace(rho @ q).real for q in answers])
    return p, p


# ------------------------------------------------------------------ the predicates, fixed once

def drive(w, X, act, moved):
    """How fast the one changes, in first order, when the other is in the state act."""
    n = w.dim
    q = np.kron(moved, act)
    return np.trace((X @ q - q @ X).reshape(n, n, n, n), axis1=1, axis2=3)


def clauses(w):
    rng = np.random.default_rng(4)
    n = w.dim
    far = 40 if w.N is None else w.N // 2
    some = lambda: tuple(int(x) for x in rng.integers(-far, far + 1, 3))
    quick = lambda: Z3 if w.still else tuple(int(x) for x in rng.integers(-min(far, 4), min(far, 4) + 1, 3)) if rng.random() < .7 else some()

    def vec(k):
        v = rng.normal(size=k) + (0 if w.real else 1j * rng.normal(size=k))
        return v / norm(v)

    clear = lambda k: (lambda v: np.outer(v, v.conj()))(vec(k))
    # pairs that touch: the second one is a small d away
    near = [d for d in itertools.product(range(-w.touch, w.touch + 1), repeat=3) if size2(d) <= w.touch ** 2]
    samples = []
    for i in range(40):
        x, a, b = some(), *rng.integers(0, 2, 2)
        d, v, u = near[rng.integers(len(near))], quick(), quick()
        if i < 6 and not w.still:                                  # make sure that slow ones are among them
            u, a, b = add(v, [(1, 0, 0), (0, 1, 0), (1, 1, 0)][i % 3], -1), 0, 0
        if d != Z3 or w.wrap(v) != w.wrap(u) or a != b:
            samples.append((int(a), int(b), x, v, w.wrap(add(x, d, -1)), u))
    c = {}
    pair = w.whole()

    c["0a"] = {"the whole is in one clear state": abs(np.trace(pair @ pair).real - 1) < TOL,
               "a step takes clear to clear": all(norm(X + dag(X)) < TOL for X in (w.full(*s, 0) for s in samples))}
    c["0b"] = {"no turn of everything changes the whole": max(norm(np.kron(u, u) @ pair @ dag(np.kron(u, u)) - pair) for u in w.acts) < TOL}
    c["0c"] = {"finitely many registers": w.N is not None}
    c["0e"] = {"somewhere: there is more than one place": w.N is None or w.N > 1,
               "at some moment: a step changes something": (not w.still) or any(norm(w.full(*s, 0)) > 1e-6 for s in samples),
               "facing some way: every turn shows in the smallest thing": all(norm(u - np.trace(u) / n * np.eye(n)) > 1e-3 for m, u in zip(TURNS, w.acts) if np.trace(m) != 3)}

    way = lambda v, k: w.wrap(tuple(k * q for q in v))              # x after k steps
    tracks = {v: way(v, 1) for v in w.speeds()}
    c["0f"] = {"something goes on, and some faster than others": len(set(tracks.values())) >= 3 and all(way(v, k + 1) == w.wrap(add(way(v, k), v)) for v in tracks for k in range(8))}

    # two alike registers that touch and are told apart by speed or place
    X = w.full(0, 0, Z3, Z3, w.wrap((-1, 0, 0)), Z3, 0) if w.still else w.full(0, 0, Z3, (1, 0, 0), Z3, Z3, 0)
    # two registers whose relation singles out no way at all: same place, same speed, different level
    Y = w.full(0, 1, Z3, Z3, Z3, Z3, 0)
    q1, q2, q3 = clear(n), clear(n), clear(n)
    steers = lambda M: norm(drive(w, M, q2, q1) - drive(w, M, q3, q1)) > 1e-6
    grows = lambda M: abs(np.exp(1j * np.linalg.eigvalsh(-1j * M)[:, None] * np.linspace(0, 20, 200)) - 1).max() > .5
    c["0i"] = {"what one is steers the other, in first order, and it adds up": steers(X) and grows(X),
               "also when nothing between them singles out a way": steers(Y) and grows(Y)}

    single = all(norm(np.subtract(*w.odds(clear(n), [np.eye(n) - q, q]))) < TOL for q in (clear(n) for _ in range(5)))
    fair, best = True, 0.
    for _ in range(30):
        g = [clear(n) + .1 * np.eye(n) for _ in range(4)]
        e, v = np.linalg.eigh(sum(g))
        g = [v @ np.diag(e ** -.5) @ dag(v) @ q @ v @ np.diag(e ** -.5) @ dag(v) for q in g]      # four answers that add up to 1
        p, _ = w.odds(q1, g)
        joined, _ = w.odds(q1, [g[0] + g[1], g[2] + g[3]])
        mixed, _ = w.odds(.3 * q1 + .7 * q2, g)
        fair &= abs(p.sum() - 1) < TOL and p.min() > -TOL and abs(joined - [p[0] + p[1], p[2] + p[3]]).max() < TOL and abs(mixed - .3 * p - .7 * w.odds(q2, g)[0]).max() < TOL
    for t in np.geomspace(.3, 60, 14):
        psi = expm(X * t) @ np.kron(vec(n), vec(n))
        best = max(best, bell(w, psi))
    c["0g"] = {"what is open has one price": single, "prices add up, also when answers are split, and mix like a coin": bool(fair),
               "no fixed list of answers gives them (more than 2 after two have met)": best > 2.01}

    psi = vec(n * n)
    other = psi * (-1 if w.real else np.exp(.7j))
    differ = norm(np.outer(psi, psi.conj()) - np.outer(other, other.conj())) > TOL
    c["1a"] = {"wholes are counted as different only if a question tells them apart": (norm(psi - other) > TOL if w.phases else differ) == differ}

    def moved(kind):
        worst = 0.
        for a, b, x, v, y, u in samples:
            t = int(rng.integers(0, 9))
            X0 = w.full(a, b, x, v, y, u, t)
            if kind == "place":
                s = some()
                worst = max(worst, norm(w.full(a, b, w.wrap(add(x, s)), v, w.wrap(add(y, s)), u, t) - X0))
            elif kind == "moment":
                worst = max(worst, norm(w.full(a, b, x, v, y, u, t + 1 + int(rng.integers(5))) - X0))
            elif kind == "speed" and not w.still:
                s = some()
                bt = lambda q: w.wrap(add(q, tuple(t * z for z in s)))
                worst = max(worst, norm(w.full(a, b, bt(x), w.wrap(add(v, s)), bt(y), w.wrap(add(u, s)), t) - X0))
                # one step and then the move, or the move and then one step
                one = w.wrap(add(add(x, v), tuple((t + 1) * z for z in s)))
                worst = max(worst, 0. if one == w.wrap(add(bt(x), add(v, s))) else 9.)
            elif kind == "way":
                i = int(rng.integers(24))
                m, two = TURNS[i], np.kron(w.acts[i], w.acts[i])
                worst = max(worst, norm(w.full(a, b, turn(m, x), turn(m, v), turn(m, y), turn(m, u), t) - two @ X0 @ dag(two)))
        return worst < 1e-8

    def alike_odds():
        worst = 0.
        for u in w.acts[:12]:
            rho, q = clear(n), clear(n)
            for k in (0, 1):
                worst = max(worst, abs(w.odds(rho, [q])[k] - w.odds(u @ rho @ dag(u), [u @ q @ dag(u)])[k]).max())
        return worst < 1e-8

    c["2a"] = {"no place": moved("place"), "no moment": moved("moment"), "no speed": moved("speed"), "no way": moved("way"), "alike choices have alike odds": alike_odds()}

    missing = 0
    for a, b, x, v, y, u in samples[:12] + [(0, 1, Z3, Z3, Z3, Z3)]:
        d, r = w.wrap(add(x, y, -1)), w.wrap(add(v, u, -1))
        have = w.law(a, b, d, r)
        for q in w.parts():
            even = w.even(q, d, r, a == b)
            even = even - np.trace(even) / n ** 2 * np.eye(n * n)
            missing += norm(even) > 1e-6 and abs(np.trace(dag(even) @ have)) <= 1e-7 * norm(even) * norm(have)
    c["2b"] = {"no simple coupling that the moves allow is missing": missing == 0}
    apart = [d for d in itertools.product(range(-min(far, 3), min(far, 3) + 1), repeat=3) if size2(w.wrap(d)) > w.touch ** 2]
    c["2c"] = {"what does not touch does nothing to each other": all(norm(w.full(a, b, d, quick(), Z3, quick(), 0)) < TOL for d in apart for a, b in ((0, 0), (0, 1)))}
    return c


def bell(w, psi):
    """Four yes-or-no questions on the two best shared levels, with the odds of this world."""
    n = w.dim
    u, s, vh = np.linalg.svd(psi.reshape(n, n))
    P = lambda th, b: np.outer(*(lambda q: (q, q.conj()))(math.cos(th) * b[0] + math.sin(th) * b[1]))
    f, g = [u[:, 0], u[:, 1]], [vh[0], vh[1]]
    ph = .5 * math.atan2(2 * s[0] * s[1], s[0] ** 2 + s[1] ** 2)
    rho, tot = np.outer(psi, psi.conj()), 0.
    for i, th in enumerate((0., math.pi / 4)):
        for j, tj in enumerate((ph, -ph)):
            no = [P(th + math.pi / 2, f), P(tj + math.pi / 2, g)]       # the answer no; all else is yes
            yes = [np.eye(n) - q for q in no]
            p, _ = w.odds(rho, [np.kron(x, y) for x in (yes[0], no[0]) for y in (yes[1], no[1])])
            tot += (-1 if i and j else 1) * (p[0] - p[1] - p[2] + p[3])
    return tot


def broken(w):
    c = clauses(w)
    return [k for k in ORDER if not all(c[k].values())], [f"{k}: {q}" for k in ORDER for q, ok in c[k].items() if not ok]


def facts(w):
    """(E): openness of what the room holds, per place and speed, against the most there is. (L): lengths of the law."""
    per = {("levels", False): 0., ("twin", True): 2 * math.log(w.dim)}[w.pairs, w.twin]
    half = w.N // 2
    f = [norm(w.law(0, 1, (k, 0, 0), (1, 0, 0))) for k in range(half + 1)]
    last = max(k for k, x in enumerate(f) if x > .01 * max(f))
    marks = [1., *([float(last)] if 1 < last < half else []), float(half)]
    return {"(E)": per > 2 * math.log(w.dim) - TOL, "(L)": max(b / a for a, b in zip(marks, marks[1:])) >= WIDE}, marks


print("--- 1. F1a again: a world without a twin")
base = World()
fails, why = broken(base)
check("Gas(5): all 11 clauses. The whole is one clear state of the room alone, and nothing is out of reach", not fails, "; ".join(why) or "250 000 honest parts of dimension 2 / 8 of them for each place and pair of speeds".split(" / ")[0].replace("250 000", f"{2 * 5 ** 6}"))
for title, w in (("Gas(3)", World(3)), ("Gas(5), things that touch at a distance of 1", World(5, touch=1, reach=1))):
    fails, why = broken(w)
    check(f"{title}: all 11 clauses", not fails, "; ".join(why))
small = [World(3, scalar=s) for s in (0., 2.)]
check("A phase in the law changes no verdict (W6)", broken(small[0]) == broken(small[1]) == ([], []))


def distort(rho, answers):
    p, _ = born(rho, answers)
    if len(p) == 2:
        p = p * (1 + (p - .2) ** 2 * (p - .8) ** 2 * (1 + p))
        p = p / p.sum()
    return p, p


fails, why = broken(World(odds=distort))
check("Astra's bent odds are found out by 0g (W5)", "0g" in fails, "; ".join(why))
fails, why = broken(World(inert=True))
check("A law that does nothing is found out by 0i (W4)", "0i" in fails, ", ".join(fails))


print("--- 2. F2a: a world for each clause, that lacks it")


def swing(rho, answers):
    """What is open has no single price: the share of an answer swings for ever between two bounds. The bounds are the same for all who are alike."""
    p, _ = born(rho, answers)
    return .95 * p, .95 * p + .05


def tilted(rho, answers):
    """Honest odds, but of a state that always leans a little to one fixed way."""
    n = len(rho)
    up = np.zeros((n, n))
    up[0, 0] = 1
    return born(.95 * rho + .05 * up, answers)


axis = lambda w, a, b, d, r, x, v, t: .3j * np.kron(PAULI[2], PAULI[2])
there = lambda f: lambda w, a, b, d, r, x, v, t: .3 * f(x, v, t) * w.law(a, b, d, r)
lacks = {
    "0a": ("nothing is settled about the whole", World(state="even")),
    "0b": ("the whole points up, and that is a fact about it", World(state="up")),
    "0c": ("endless space and all speeds", World(None)),
    "0e": ("things with an inner arrow that points nowhere in space", World(inner=True)),
    "0f": ("fixed things that touch their neighbours", World(5, still=True, touch=1, reach=1)),
    "0g": ("open answers whose shares swing for ever", World(odds=swing)),
    "0i": ("quantum theory with real numbers", World(real=True)),
    "1a": ("the phase of the whole is counted as a fact", World(phases=True)),
    "2a": ("a law that likes one way", World(extra=axis)),
    "2b": ("one coupling is left out", World(drop=True)),
    "2c": ("things act on their neighbours and do not touch them", World(reach=1)),
}
for k in ORDER:
    title, w = lacks[k]
    fails, why = broken(w)
    check(f"Lacks {k}: {title}", fails == [k], "; ".join(why))

print("--- 3. F2b: parts of 2a, 0e and 0i")
part = {
    "no moment": World(extra=there(lambda x, v, t: t % 3 == 0)),
    "no speed": World(extra=there(lambda x, v, t: size2(v) > 3)),
    "no way": World(extra=axis),
    "alike choices have alike odds": World(odds=tilted),
}


def only(w, k):
    c = clauses(w)
    return [q for q, ok in c[k].items() if not ok], [j for j in ORDER if j != k and not all(c[j].values())]


for q, w in part.items():
    got, rest = only(w, "2a")
    check(f"2a without '{q}'", got == [q] and not rest, f"fails {got}, other clauses {rest or 'hold'}")
got, rest = only(World(extra=there(lambda x, v, t: size2(x) <= 3)), "2a")
check("2a: places near one middle that count for more bring a speed that counts for more. It cannot fail alone", got == ["no place", "no speed"] and not rest, f"fails {got}")
back = []
for _ in range(50):
    g = np.random.default_rng(_)
    x, v, s = [tuple(int(q) for q in g.integers(-9, 10, 3)) for _ in range(3)]
    on = lambda x, v, k: (add(x, tuple(k * q for q in v)), v)        # k steps
    push = lambda x, v, s: (x, add(v, s))                            # a change of speed at moment 0
    x1, v1 = push(*on(*push(x, v, s), 1), add(Z3, s, -1))
    x1, v1 = on(x1, v1, -1)
    back.append((x1, v1) == (add(x, s), v))
check("The reason: change speed, wait one step, change back, take the step back. That is a shift of place", all(back))
one = clauses(World(1, still=True))
check("0e: with a single place 0f fails, too. So 0f brings 'somewhere' and 'at some moment' with it", not one["0e"]["somewhere: there is more than one place"] and not all(one["0f"].values()))
c = clauses(lacks["0i"][1])["0i"]
check("0i: with real numbers two things steer each other after all, if they pass each other. Only without any way between them they cannot", list(c.values()) == [True, False])
w = lacks["0i"][1]
L = lambda n: np.array([[0, -n[2], n[1]], [n[2], 0, -n[0]], [-n[1], n[0], 0.]])
r = np.array([1., 0, 0])
G = np.kron(L(r), np.outer(r, r))
turned = max(norm(np.kron(m, m) @ G @ np.kron(m, m).T - np.kron(L(m @ r), np.outer(m @ r, m @ r))) for m in TURNS)
b1, b2 = np.outer(r, r), np.diag([0, 1., 0])
check("By hand: 'turn about the way we pass, if the other faces along it' is real, fair and steers", turned < TOL and norm(G + G.T) < TOL and norm(drive(w, G, b1, b2) - drive(w, G, b2, b2)) > .5)

print("--- 4. What 0c and 0i give, and what they do not")
stuck = []
for k in range(2, 6):                                             # finitely many settled ways: a change with halves, thirds, ... is none
    for g in itertools.permutations(range(k)):
        roots = math.lcm(*range(1, k + 1))
        q = tuple(range(k))
        for _ in range(roots):
            q = tuple(g[i] for i in q)
        stuck.append(q == tuple(range(k)))
check("With finitely many settled ways nothing changes little by little. So 0c and 0i give openness", all(stuck), f"{len(stuck)} rules")
fails, _ = broken(lacks["0g"][1])
lo, hi = swing(np.diag([.5, .5]), [np.diag([1., 0]), np.diag([0, 1.])])
runs = np.concatenate([np.random.default_rng(1).random(2 ** k) < (lo[0] if k % 2 else hi[0]) for k in range(6, 18)])
share = np.cumsum(runs) / np.arange(1, len(runs) + 1)
ends = [share[sum(2 ** j for j in range(6, k + 1)) - 1] for k in range(12, 18)]
check("But not one price. The swinging world keeps 0c and 0i, and the share never comes to rest", fails == ["0g"] and min(abs(np.diff(ends))) > .01, "shares " + ", ".join(f"{x:.3f}" for x in ends))
check("Strictly 'faster than' has no top. If every speed can be added, a finite world has none: speeds come round", all(any((k * b) % N == 0 for k in range(1, N + 1)) for N in (3, 5, 31) for b in range(1, N)))

law = World(None)
total = [sum(norm(law.law(0, 1, Z3, r)) for r in itertools.product(range(-k, k + 1), repeat=3)) for k in (2, 4, 8)]
check("In endless space the law is well defined: all that one register meets at a place adds up to something finite", total[2] - total[1] < .2 * (total[1] - total[0]) + .05 * total[0], ", ".join(f"{x:.2f}" for x in total) + " for speeds up to 2, 4, 8")

print("--- 5. F3 on honest parts")
a, b, c5 = World(31), World(31, touch=3, reach=3), World(5)
fa, fb, fc = facts(a), facts(b), facts(c5)
check("Without any twin: three worlds with all 11 clauses. None has (E), and (L) holds in one only", broken(a)[0] == broken(b)[0] == broken(c5)[0] == [] and [f[0]["(E)"] for f in (fa, fb, fc)] == [False] * 3 and [f[0]["(L)"] for f in (fa, fb, fc)] == [True, False, False], "Gas(31) points, Gas(31) 3 wide, Gas(5)")
open_, tied = World(5, pairs="twin", twin=True), World(5)
fo, ft = facts(open_), facts(tied)
check("(E) on: each part is paired with one of a twin that never touches. Off: the two levels are paired with each other. The law is the same", broken(open_)[0] == broken(tied)[0] == [] and fo[0]["(E)"] and not ft[0]["(E)"]
      and norm(open_.law(0, 0, Z3, (1, 0, 0)) - tied.law(0, 0, Z3, (1, 0, 0))) == 0, "openness of the room: all, and none")
near, wide = World(31, pairs="twin", twin=True), World(31, pairs="twin", twin=True, touch=3, reach=3)
fn, fw = facts(near), facts(wide)
check("(L) on and off, (E) held: the same rule, with things that are points or 3 wide", broken(near)[0] == broken(wide)[0] == [] and fn[0] == {"(E)": True, "(L)": True} and fw[0] == {"(E)": True, "(L)": False}, f"lengths {fn[1]} and {fw[1]}")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
