"""Sprint 5, turn 35. A third fresh reader read the pages. Each find is checked here, and so is each repair.

Part 1  Sharp: a room that is open at the start can settle more than N fair answers. The bound is N + its openness at the start.
Part 2  A room that has waited for ever, and then is reached by something from elsewhere: it has no odds.
Part 3  Something that began elsewhere by the same rule. What the rule says of it is order for me, too. What nothing says of it is not.
Part 4  The two halves of 0h ask for different things. And "order" of a room at a moment is not order in the mean.
Part 5  A rule that is constant at one size of the room only.
Part 6  The first copy of a fact that is open in itself.

Run:  python -B -X utf8 -W error s5_t035_third_reader.py [seed]
"""
import itertools
import math
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def H(p):
    p = np.asarray(p, float).reshape(-1)
    p = p[p > 1e-14]
    return float(-(p * np.log2(p)).sum())


def S(rho):
    return H(np.linalg.eigvalsh(rho))


print("--- 1. Sharp")
turn = np.array([[1, 1], [1, -1]]) / np.sqrt(2)


def fair_answers(m, open_at_start):
    """m things of two ways, one paper and a counter. Ask each thing two questions, count the answer, and clean the paper again."""
    c = int(np.ceil(np.log2(2 * m + 1)))
    room = m + 1 + c
    psi = np.zeros((2,) * m + ((2,) * m) + (2, 2 ** c))
    for b in itertools.product((0, 1), repeat=m):
        if open_at_start:
            psi[b + b + (0, 0)] = 2 ** (-m / 2)                                    # the other halves are outside, and are never touched
    if not open_at_start:
        psi[(0,) * (2 * m) + (0, 0)] = 1.
    paper, fair = 2 * m, 0
    for a in range(m):
        for q in (0, 1):
            if q:
                psi = np.moveaxis(np.tensordot(turn, psi, axes=(1, a)), 0, a)
            for act in ("write", "count", "clean"):
                if act == "count":
                    t = np.moveaxis(psi, (paper, paper + 1), (0, 1)).copy()
                    fair += abs((t[1] ** 2).sum() - .5) < 1e-9
                    t[1] = np.roll(t[1], 1, axis=0)
                    psi = np.moveaxis(t, (0, 1), (paper, paper + 1))
                else:
                    t = np.moveaxis(psi, (a, paper), (0, 1)).copy()
                    t[1] = t[1][::-1].copy()
                    psi = np.moveaxis(t, (0, 1), (a, paper))
    count = (np.moveaxis(psi, paper + 1, 0) ** 2).reshape(2 ** c, -1).sum(1)
    return room, fair, count


room, fair, count = fair_answers(6, True)
binomial = np.array([math.comb(12, k) for k in range(16)]) / 2 ** 12
check("A room of 11 bits that is open by 6 bits at the start settles 12 fair answers", room == 11 and fair == 12 and np.abs(count - binomial).max() < 1e-12, "more than 11, and not more than 11 + 6")
room, fair, _ = fair_answers(6, False)
check("The same room, settled at the start: 6 of the 12 answers are fair, and the bound N holds", fair == 6 and fair <= room)


def rows(n, m, k):
    """n fair questions in a row to a room of m bits that is open by k bits. The 2^n rows, as states of the room and its other halves."""
    D, K = 2 ** m, 2 ** k
    start = np.zeros((D, K), complex)
    start[np.arange(K), np.arange(K)] = K ** -.5
    a = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
    all_rows = [np.linalg.qr(a)[0] @ start]
    for _ in range(n):
        a = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
        u = np.linalg.qr(a)[0]
        yes = u[:, :D // 2] @ u[:, :D // 2].conj().T
        all_rows = [r for s in all_rows for r in (yes @ s, s - yes @ s)]
    return np.array([r.reshape(-1) for r in all_rows])


worst = 9.
for m, k in ((1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 1)):
    for n in range(1, 8):
        v = rows(n, m, k)
        rank = np.linalg.matrix_rank(v, tol=1e-10)
        worst = min(worst, 2 ** (m + k) - rank)
check("Rows that leave the room and its other halves in different ways are never more than 2^(N + openness)", worst == 0, "six kinds of rooms, up to 7 questions. The bound is reached")

print("--- 2. A room that has waited for ever")
odds = []
for _ in range(50):
    ways = int(rng.integers(2, 8))
    p = np.zeros(ways)
    p[rng.integers(ways)] = rng.uniform(.01, 1)                                    # the chance that something comes now, by the state of the room
    odds.append(np.exp(np.log1p(-np.minimum(p, 1 - 1e-12)).sum() * (20000 // ways)))
check("If it can come at all, the odds to have waited 20 000 steps for it are nothing. After an endless wait it cannot come", max(odds) < 1e-10, f"50 rooms, at most {max(odds):.0e}")

print("--- 3. Something that began elsewhere by the same rule")
q = np.linalg.qr(rng.normal(size=(8, 8)) + 1j * rng.normal(size=(8, 8)))[0][:, 0]
mine, theirs = np.outer(q, q.conj()), np.outer(q, q.conj())
gain = lambda other: 3 - (S(np.kron(mine, other)) - S(mine))
sx, sy, sz = np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])
mean = np.zeros((8, 8), complex)
for _ in range(4000):
    x = rng.normal(size=4)
    x /= np.linalg.norm(x)
    u = x[0] * np.eye(2) - 1j * (x[1] * sx + x[2] * sy + x[3] * sz)
    u3 = np.kron(np.kron(u, u), u)
    lies = u3 @ np.eye(8)[0]                                                       # three arrows, all one way. Which way, nothing says
    mean += np.outer(lies, lies.conj()) / 4000
some = gain(mean)
check("If the rule says all of it, it brings all it can hold: 3 bits", abs(gain(theirs) - 3) < 1e-9 and abs(S(np.kron(mine, theirs)) - S(mine) - S(theirs)) < 1e-9, "and the two share nothing")
check("If nothing says how it lies to me, it brings less. If nothing says anything, none", .98 < some < 1.02 and abs(gain(np.eye(8) / 8)) < 1e-9, f"{some:.2f} bits, and 0")

print("--- 4. The two halves of 0h")
still = np.eye(3)[0]
check("Three ways, settled, and nothing ever changes: there is order, and a trace better than chance. But nothing gets settled", abs(np.log2(3) - H(still) - np.log2(3)) < 1e-12 and still[0] == 1 > .5)
# a world that goes round all its ways: a fact of 2, a paper that is blank, 0 or 1, and 4 further ways
ways = [(f, s, z) for f in range(2) for s in (None, 0, 1) for z in range(4)]
follow = {(f, None, 0): (f, f, 1) for f in range(2)}                                # the paper is written according to the fact
left = [w for w in ways if w not in follow and w not in follow.values()]
rng.shuffle(left)
ring = [(0, None, 0), (0, 0, 1)] + left[:7] + [(1, None, 0), (1, 1, 1)] + left[7:]
ring = [(int(f), None if s is None else int(s), int(z)) for f, s, z in ring]
after = {ring[i]: ring[(i + 1) % len(ring)] for i in range(len(ring))}
one_ring = sorted(map(str, ring)) == sorted(map(str, ways))
writes = all(after[(f, None, 0)] == (f, f, 1) for f in range(2))
mean = np.zeros(len(ways))
w = ring[0]
for _ in range(len(ways) * 5):
    mean[ways.index(w)] += 1 / (len(ways) * 5)
    w = after[w]
says = [ways[i] for i in range(len(ways)) if ways[i][1] == 1]
true = sum(mean[ways.index(x)] for x in says if x[0] == 1) / sum(mean[ways.index(x)] for x in says)
check("A world that goes round all its ways: it is settled at every moment, and papers get written. But in the mean there is no order, and no trace is better than chance", one_ring and writes and abs(np.log2(len(ways)) - H(mean)) < 1e-9 and abs(true - .5) < 1e-9, f"{len(ways)} ways, a paper is true with {true:.2f}")

print("--- 5. A rule that is constant at one size only")
keep = np.zeros((5, 5))
keep[:2, :2] = np.eye(2)                                                           # a room of two ways loses nothing
crush = [np.outer(np.eye(5)[2], np.eye(5)[j]) for j in (2, 3, 4)]                  # a room of three ways goes over into one way
kraus = [keep] + crush
step = lambda rho: sum(k @ rho @ k.T for k in kraus)
pure = lambda v: np.outer(v, v) / (v @ v)
both = S(step(pure(np.array([1., 0, 1, 0, 0]))))
check("It keeps what is settled at either size. But a room that is open between the two sizes gets more open, so the whole does not stay settled", S(step(pure(np.eye(5)[1]))) < 1e-9 and S(step(pure(np.eye(5)[4]))) < 1e-9 and abs(both - 1) < 1e-9 and np.allclose(sum(k.T @ k for k in kraus), np.eye(5)), f"{both:.0f} bit")

print("--- 6. A copy")
pair = np.array([1, 0, 0, 1]) / np.sqrt(2)
one = S(pair.reshape(2, 2) @ pair.reshape(2, 2).T)
three = np.zeros((2, 2, 2))
three[0, 0, 0] = three[1, 1, 1] = 2 ** -.5
places = sum(S(np.moveaxis(three, i, 0).reshape(2, 4) @ np.moveaxis(three, i, 0).reshape(2, 4).T) for i in range(3))
check("The first copy of a fact that was open in itself makes two bits. Each further copy makes one", abs(2 * one - 2) < 1e-9 and abs(places - 2 * one - 1) < 1e-9)

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
