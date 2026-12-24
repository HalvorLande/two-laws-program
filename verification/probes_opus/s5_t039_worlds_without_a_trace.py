"""Sprint 5, turn 39. Which worlds obey the laws without 0h? The fifth fresh reader's objection, and two worlds that stand.

2c: what does not touch shares only what it has brought with it. To touch is to be able to act on each other. What has never been together shares nothing.
Part 1  Gemini's ring (turn 38). If neighbours do not act on each other, they share without ever having been together. If they do, there is order.
Part 2  A room that has always been empty, and its mirror image outside. The same two choices.
Part 3  The same room, but with a beginning: one step from one way to be, then the two part. Now they have a past in common, and 2c allows it. There is never a true trace.
        Not tested: viewpoints that fly past each other, light (L), an edge with an area (E). So this does not prove that 0h is independent of the rest.
Part 4  A room that has no outside, and goes round all its ways for ever. It is settled at every moment, and in the mean all its ways are alike.
Part 5  Order as a whole and order place by place are two things.

Run:  python -B -X utf8 -W error s5_t039_worlds_without_a_trace.py [seed]
"""
import sys
from itertools import combinations

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def S(rho):
    w = np.linalg.eigvalsh(rho)
    w = w[w > 1e-13]
    return float(-(w * np.log2(w)).sum())


def part(psi, keep):
    m = np.moveaxis(psi, keep, range(len(keep))).reshape(2 ** len(keep), -1)
    return m @ m.conj().T


def order(psi, keep):
    return len(keep) - S(part(psi, keep))


def on(psi, op, *axes):
    k = len(axes)
    t = np.tensordot(op.reshape((2,) * (2 * k)), psi, axes=(range(k, 2 * k), axes))
    return np.moveaxis(t, range(k), axes)


def generic(strength=.4):
    g = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
    w, v = np.linalg.eigh(g + g.conj().T)
    return (v * np.exp(-1j * strength * w)) @ v.conj().T


pair = np.array([[0, 1], [-1, 0]], complex) / np.sqrt(2)
swap = np.eye(4)[[0, 2, 1, 3]]
step = lambda a: np.cos(a) * np.eye(4) - 1j * np.sin(a) * swap                     # two alike things change each other, little by little
touch = np.diag([1, 1j]).astype(complex)                                          # someone does something to one half

print("--- 1. The ring")
N = 12                                                                             # place k has the halves 2k and 2k + 1. Pairs: (1, 2), (3, 4), ..., (11, 0)
ring = pair
for _ in range(5):
    ring = np.multiply.outer(ring, pair)
ring = np.moveaxis(ring, 11, 0)
share = 2 * S(part(ring, [0, 1])) - S(part(ring, [0, 1, 2, 3]))
check("All ways of a place are alike, and neighbours share two bits", abs(order(ring, [0, 1])) < 1e-9 and abs(share - 2) < 1e-9)
inside = lambda psi: on(on(psi, step(.3), 0, 1), step(.3), 2, 3)
across = lambda psi: on(on(psi, step(.3), 1, 2), step(.3), 11, 0)
felt = lambda rule: np.abs(part(rule(on(ring, touch, 2)), [0, 1]) - part(rule(ring), [0, 1])).max()
check("If neighbours do not act on each other, nothing done there is felt here. So they share against 2c", felt(inside) < 1e-12)
check("If they do, it is felt. Then the room so far has both pairs whole, and four bits of order", felt(across) > .05 and abs(order(ring, [1, 2, 11, 0]) - 4) < 1e-9, f"{felt(across):.2f}")

print("--- 2. A room that has always been empty, and its mirror image")
M = 5                                                                              # the room has the halves 0 .. 4, the mirror image 5 .. 9
both = pair
for _ in range(M - 1):
    both = np.multiply.outer(both, pair)
both = np.moveaxis(both, range(0, 2 * M, 2), range(M))
ways = np.eye(2 ** M) / 2 ** M
room = list(range(M))
rule = [(*rng.choice(M, 2, replace=False), step(rng.uniform(.2, 1.3))) for _ in range(40)]   # acts between two alike things, which prefer no direction


def go(psi, shift=0, coupling=0.):
    for i, j, u in rule:
        psi = on(psi, u, i + shift, j + shift)
        if coupling:
            psi = on(psi, step(coupling), i, M + j)
    return psi


kicked = on(on(both, touch, M), generic(), M + 1, M + 2)                            # someone in the image does something
gap = lambda c: np.abs(part(go(kicked, 0, c), room) - part(go(both, 0, c), room)).max()
check("They share all that the room can hold, and nothing done in the image is ever felt in the room. Against 2c, if it was always so", abs(S(part(both, room)) - M) < 1e-9 and gap(0) < 1e-12)
check("If they act on each other, it is felt. Then the room so far has the image too, and is in full order", gap(.2) > 1e-3 and abs(order(both, list(range(2 * M))) - 2 * M) < 1e-9, f"{gap(.2):.3f}")

print("--- 3. One step from nothing, then the two part")
forth = both.reshape(-1, 1)                                                        # a step from one way to be: one column
check("The step loses nothing, and what comes forth is settled as a whole", abs((forth.conj().T @ forth)[0, 0] - 1) < 1e-12)
at = [part(both, room)]
psi = both
for _ in range(5):
    psi = go(go(psi), M)
    at.append(part(psi, room))
g = np.linalg.qr(rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)))[0]
g = g / np.sqrt(np.linalg.det(g))
turned = psi
for h in range(2 * M):
    turned = on(turned, g, h)
check("The whole faces no way, then and later", abs(np.vdot(psi, turned) - 1) < 1e-9 and abs(np.vdot(both, psi)) < .99)
check("From then on all ways of the room are alike at every moment, and wherever one goes in it", max(np.abs(r - ways).max() for r in at) < 1e-12 and max(abs(order(psi, list(c))) for k in range(1, M + 1) for c in combinations(room, k)) < 1e-9)


def some(rank):
    q = np.linalg.qr(rng.normal(size=(2 ** M, 2 ** M)) + 1j * rng.normal(size=(2 ** M, 2 ** M)))[0][:, :rank]
    return q @ q.conj().T


def odds(rho, past, trace):
    return float(np.real(np.trace(trace @ past @ rho @ past) / np.trace(rho @ trace)))


off = 0.
for _ in range(30):
    past, trace = some(rng.integers(1, 2 ** M)), some(rng.integers(1, 2 ** M))
    off = max(off, abs(odds(at[-1], past, trace) - odds(ways, past, trace)))
check("So there is never a true trace: the odds of any past, given any trace, are chance", off < 1e-12)
warm = np.diag(np.exp(-np.arange(2 ** M) / 8.))
warm /= np.trace(warm)
rich, poor = np.zeros((2 ** M,) * 2), np.zeros((2 ** M,) * 2)
rich[0, 0] = poor[-1, -1] = 1
check("In a room with order there is one", odds(warm, rich, rich + poor) - odds(ways, rich, rich + poor) > .3, f"{odds(warm, rich, rich + poor):.2f} against {odds(ways, rich, rich + poor):.2f}")

print("--- 4. A room that goes round for ever")
K = 8                                                                              # eight things, which as a whole face no way
where = lambda op, i: np.kron(np.kron(np.eye(2 ** i), op), np.eye(2 ** (K - 1 - i)))
sig = [np.array(m, complex) for m in ([[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]])]
spin = [[where(s, i) for s in sig] for i in range(K)]
J2 = sum((sum(spin[i][a] for i in range(K)) / 2) @ (sum(spin[i][a] for i in range(K)) / 2) for a in range(3))
w, v = np.linalg.eigh(J2)
still = v[:, w < .1]
H = sum(rng.normal() * sum(spin[i][a] @ spin[j][a] for a in range(3)) for i, j in combinations(range(K), 2)) / 4
e, z = np.linalg.eigh(still.conj().T @ H @ still)
D = len(e)
state = lambda t, weight=np.ones(D) / D, phase=rng.uniform(0, 2 * np.pi, D): z @ (np.sqrt(weight) * np.exp(1j * (phase - e * t)))
check("Eight things that as a whole face no way have 14 ways, and the rule of acts between two leads from each to others", D == 14 and np.abs(H @ still - still @ (still.conj().T @ H @ still)).max() < 1e-9 and np.diff(e).min() > 1e-6)
seen = [state(t) for t in range(1, 6)]
check("It is settled at every moment, so it shares nothing with anything. And each step changes it", max(abs(S(np.outer(s, s.conj()))) for s in seen) < 1e-9 and abs(np.vdot(seen[0], seen[1])) < .999)


def mean(weight, T):
    s = np.exp(-1j * np.subtract.outer(e, e))
    np.fill_diagonal(s, 0)
    run = np.where(np.abs(1 - s) > 0, (1 - s ** T) / np.where(np.abs(1 - s) > 0, 1 - s, 1), 0) / T
    np.fill_diagonal(run, 1)
    a = np.sqrt(weight)
    return z @ (np.outer(a, a) * run) @ z.conj().T


even = np.ones(D) / D
errs = [np.abs(mean(even, T) - np.eye(D) / D).max() for T in (10 ** 4, 10 ** 8, 10 ** 12)]
check("In the mean all its ways are alike. So there is no true trace", errs[2] < 1e-6 and errs[2] < errs[0], ", ".join(f"{x:.0e}" for x in errs))
one = still @ np.outer(seen[2], seen[2].conj()) @ still.conj().T
check("No thing in it faces any way either", max(abs(np.trace(one @ spin[i][a])) for i in range(K) for a in range(3)) < 1e-9)
uneven = rng.dirichlet(np.ones(D))
check("Uneven weights would stand for ever as well, with order. That they are this way and no other has no ground", np.log2(D) - S(mean(uneven, 10 ** 12)) > .1, f"{np.log2(D) - S(mean(uneven, 10 ** 12)):.2f} bits")

print("--- 5. Two kinds of order")
grown = np.ones(1, complex).reshape(())
for n in range(1, 13):
    grown = np.multiply.outer(grown, np.array([1, 0], complex))
    if n > 1:
        for _ in range(6 * n):
            grown = on(grown, generic(1.), *rng.choice(n, 2, replace=False))
places = sum(order(grown, [k]) for k in range(12))
check("A room that has grown by twelve blank places and is stirred hard has twelve bits of order as a whole, and hardly any place by place", abs(np.linalg.norm(grown) - 1) < 1e-9 and places < .1, f"{places:.3f}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
