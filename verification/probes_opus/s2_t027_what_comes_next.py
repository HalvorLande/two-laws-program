"""Sprint 2, turn 27. Gemini's two worlds, and some numbers for the answers to the five objections.

Part 1  Two worlds that pass our list and are loaded all the same. For viewpoints they are caught
        as soon as "what comes next, and how likely" is on the list.
Part 2  For alternatives that would be too much: then nothing could ever happen.
Part 3  Left and right: no viewpoint is the mirror image of another, so handedness is allowed.
Part 4  Small errors add up. How far that reaches.

Run:  python -B -X utf8 -W error s2_t027_what_comes_next.py [seed]
"""
import sys
from itertools import permutations

import numpy as np
from scipy.linalg import expm

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 27
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. Gemini's two worlds")


def ring(rates):
    """Jumps on a ring: rates[i] between place i and place i + 1, the same both ways."""
    n = len(rates)
    Q = np.zeros((n, n))
    for i, r in enumerate(rates):
        Q[i, (i + 1) % n] += r
        Q[(i + 1) % n, i] += r
    return expm(.05 * (Q - np.diag(Q.sum(1))))


def circle(n, stay, cw, ccw):
    return sum(p * np.roll(np.eye(n), s, axis=1) for p, s in ((stay, 0), (cw, 1), (ccw, -1)))


def old_list(T):
    """Odds, what can be reached, what can be told apart: are all places alike in these?"""
    n = len(T)
    odds = np.linalg.matrix_power(T, 4096)[0]
    return np.allclose(odds, 1 / n) and (T > 0).all()


def viewpoints_alike(T):
    """A viewpoint has a place and faces one of two ways. Is there a move between any two that keeps what comes next?"""
    n = len(T)
    seen = {(x, s): tuple(np.round([T[x, (x + s * k) % n] for k in range(n)], 9)) for x in range(n) for s in (1, -1)}
    return len(set(seen.values())) == 1


worlds = {"even ring": ring([1, 1, 1, 1]), "fast and slow links": ring([10, 1, 10, 1]), "one way round": circle(3, .1, .8, .1), "both ways round": circle(3, .2, .4, .4)}
table = {k: (bool(old_list(T)), viewpoints_alike(T)) for k, T in worlds.items()}
for k, v in table.items():
    print(f"         {k:20s} old list: {'fair' if v[0] else 'loaded'}   with 'what comes next': {'fair' if v[1] else 'loaded'}")
check("Both of Gemini's worlds pass the old list, and fail when viewpoints also compare what comes next",
      [*table.values()] == [(True, True), (True, False), (True, False), (True, True)])

print("--- 2. The same demand on alternatives")


def spread(U, tries=400):
    """Over many clear pairs x, y: the least and the greatest odds of finding y after x."""
    n = len(U)
    _, V = np.linalg.eig(U)
    ang = np.angle(np.linalg.eigvals(U))
    i, j = max(((i, j) for i in range(n) for j in range(n)), key=lambda p: abs(np.exp(1j * ang[p[0]]) - np.exp(1j * ang[p[1]])))
    pairs = [(V[:, 0], V[:, 1]), ((V[:, i] + V[:, j]) / 2 ** .5, (V[:, i] - V[:, j]) / 2 ** .5)]
    for _ in range(tries):
        q, _ = np.linalg.qr(rng.normal(size=(n, 2)) + 1j * rng.normal(size=(n, 2)))
        pairs.append((q[:, 0], q[:, 1]))
    odds = [abs(np.vdot(y, U @ x)) ** 2 for x, y in pairs]
    return min(odds), max(odds), abs(np.exp(1j * ang[i]) - np.exp(1j * ang[j])) ** 2 / 4


ok, worst = True, 1.
for n in (2, 3, 4, 5):
    for _ in range(5):
        H = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
        low, high, formula = spread(expm(-.3j * (H + H.conj().T)))
        ok &= low < 1e-20 and high > 1e-3 and abs(high - formula) < 1e-9
        worst = min(worst, high)
check("Whatever happens, some clear pair is never linked and another one is. So if all pairs had to have the same odds of 'next', nothing could happen",
      ok, f"20 laws of motion, largest odds never below {worst:.3f}")
still = spread(np.exp(.7j) * np.eye(3))
check("Only a world that stands still passes", still[1] < 1e-20)
swap = np.eye(4)[[0, 2, 1, 3]]
U = expm(-.4j * swap)
up_down, down_up = np.eye(4)[1], np.eye(4)[2]
single = (up_down - down_up) / 2 ** .5
rest = lambda s: 1 - abs(np.vdot(s, U @ s)) ** 2
check("It would also forbid what two alike things do to each other: one clear state of the pair stays, another moves",
      rest(single) < 1e-14 and rest(up_down) > .1, f"moves with odds {rest(up_down):.2f}")
places = 6
line = np.array([[1. if abs(i - j) == 1 else 0 for j in range(places)] for i in range(places)])
keep_all = [p for p in permutations(range(places)) if np.array_equal(line[np.ix_(p, p)], line)]
check("And it would forbid near and far: on a line no exchange that keeps 'next' takes a neighbour to a place far away",
      len(keep_all) == 2 and not any((p[2], p[3]) == (0, 5) for p in keep_all))

print("--- 3. Left and right")


def turn():
    q, _ = np.linalg.qr(rng.normal(size=(3, 3)))
    M = np.eye(4)
    M[1:, 1:] = expm((lambda a: a - a.T)(rng.normal(size=(3, 3))))
    return M


def boost():
    v = rng.normal(size=3) * .5
    K = np.zeros((4, 4))
    K[0, 1:] = K[1:, 0] = v
    return expm(K)


mirror = np.diag([1., -1, 1, 1])
ends = []
for _ in range(200):
    M = np.eye(4)
    for step in rng.integers(0, 2, 6):
        M = (turn() if step else boost()) @ M
    ends.append((np.linalg.det(M), M[0, 0]))
ends = np.array(ends)
check("200 long chains of turns and changes of speed: none is a mirror image, and none turns time round",
      abs(ends[:, 0] - 1).max() < 1e-6 and ends[:, 1].min() >= 1 - 1e-9 and np.linalg.det(mirror) < 0)
spin, motion = rng.normal(size=3), rng.normal(size=3)
R = turn()[1:, 1:]
F = mirror[1:, 1:]
handed = lambda s, p: s @ p / np.linalg.norm(s) / np.linalg.norm(p)
check("'Spin along the motion' is the same for all who turn, and changes sign in a mirror. So a world may prefer it",
      abs(handed(R @ spin, R @ motion) - handed(spin, motion)) < 1e-12 and abs(handed(np.linalg.det(F) * F @ spin, F @ motion) + handed(spin, motion)) < 1e-12)

print("--- 4. Small errors")


def distance(p, q):
    return abs(p - q).sum() / 2


d, eps = 40, 1e-3
worst_ratio = 0
for _ in range(30):
    p = rng.dirichlet(np.ones(d))
    q, used = p.copy(), 0.
    for _ in range(50):
        new = np.abs(q + eps / d * rng.normal(size=d))
        new /= new.sum()
        used += distance(q, new)
        q = new
    worst_ratio = max(worst_ratio, distance(p, q) / used)
drift = p.copy()
for _ in range(50):
    drift = drift + eps * (np.eye(d)[0] - np.eye(d)[1]) * drift[1] * .5
check("Errors in odds add up at most one by one: n steps of size e give at most n times e, and steps in one direction reach nearly that",
      worst_ratio <= 1 + 1e-12 and distance(p, drift) > .97 * sum(eps * .5 * p[1] * (1 - .5 * eps) ** k for k in range(50)))
L_dS, l_P = 1.6e26, 1.6e-35
speed_range = np.log(L_dS / 1.)
fastest = np.log(2 * 3e20 / 9.4e8)
print(f"         For a laboratory of one metre: speeds may be changed {speed_range:.0f} steps of e before the size of the room shows.")
print(f"         The fastest particle ever seen (3e20 eV, as a proton) is at {fastest:.0f}.")
check("The range in which all speeds are alike is much larger than any speed ever seen", speed_range > 2 * fastest > 50)

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
