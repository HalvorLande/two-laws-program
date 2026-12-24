"""Sprint 5, turn 37. Gemini mended the proof of *sharp* (turn 36), and a fourth fresh reader read the pages. Checks of the finds and the repairs.

Part 1  Sharp for a room that is unevenly open: bits, and not a count of ways.
Part 2  The empty room as a witness. If all its ways are alike it has no true trace. If they are uneven, as in a warm room without its edge, it has order.
Part 3  A past without a first moment that is short by the clock. Counted in steps that can be told apart it has a first step, or it is endless.
Part 4  A "true trace" need not share anything with the past.
Part 5  How far a room that only looks empty in the mean is from having all ways alike: a factor of about ln D, and not e^2.
Part 6  The share that is filled when light was set free: by the formula, and counted directly.

Run:  python -B -X utf8 -W error s5_t037_fourth_reader.py [seed]
"""
import sys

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


def rule(D):
    q, r = np.linalg.qr(rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D)))
    return q * (np.diag(r) / abs(np.diag(r)))


print("--- 1. Sharp, unevenly open")
slack, above, moved = 9., 0., 0.
for _ in range(150):
    m = int(rng.integers(1, 4))
    D = 2 ** m
    p = rng.dirichlet(np.ones(D) * rng.choice([.05, .3, 2]))
    rows = [np.diag(np.sqrt(p)).astype(complex)]                                   # room x other halves
    for _ in range(int(rng.integers(1, 6))):
        u = rule(D)[:, :D // 2]
        yes = u @ u.conj().T
        rows = [r for s in rows for r in (yes @ s, s - yes @ s)]
    both = sum(np.outer(r.reshape(-1), r.reshape(-1).conj()) for r in rows)
    halves = sum(r.T @ r.conj() for r in rows)
    moved = max(moved, np.abs(halves - np.diag(p)).max())
    slack = min(slack, m + S(np.diag(p)) - S(both))
    above = max(above, S(both) - m)
check("The rows of answers are open by at most N + the openness at the start, however uneven that was", slack > -1e-9 and moved < 1e-12, f"150 rooms. Up to {above:.1f} bits more than N")

print("--- 2. The empty room as a witness")
D = 8
alike = np.eye(D).reshape(-1) / np.sqrt(D)                                         # room and rest, all ways alike, the whole settled
u = rule(D)
later = np.kron(u, u.conj()) @ alike
room = alike.reshape(D, D) @ alike.reshape(D, D).conj().T
check("A settled whole in which all ways of the room are alike stays for ever as it is. The room has no order", np.abs(later - alike).max() < 1e-12 and abs(np.log2(D) - S(room)) < 1e-9)
warm = np.exp(-np.arange(D) / 1.5)
warm /= warm.sum()
best, least = warm.max(), warm.min()
check("A warm room counted without its edge also stays as it is, but it has order. So by page 4 it has a true trace, and it is no witness", np.log2(D) - S(np.diag(warm)) > .5 and best / (best + least) > .9, f"{np.log2(D) - S(np.diag(warm)):.1f} bits, odds {best / (best + least):.3f} against 1/2")
ways = np.maximum(1, np.round(1e6 * warm)).astype(int)                             # ... with as many ways of the edge as the warmth gives
check("If the ways of the edge are counted, all ways are alike again", np.abs(warm / ways * ways.sum() - 1).max() < 1e-3)

print("--- 3. Moments come in steps")


def steps(phase, start, end=1., fine=200_000):
    """Three ways, a settled state that goes on. How many steps are there between two moments, if a step is the time until the state can be told from the last one better than not?"""
    t = np.exp(np.linspace(np.log(end), np.log(start), fine))
    amp = np.exp(-1j * np.outer(phase(t), np.arange(3))) / np.sqrt(3)
    count, last = 0, amp[0]
    for a in amp[::20]:
        if abs(np.vdot(last, a)) ** 2 < .5:
            count, last = count + 1, a
    return count


calm = [steps(lambda t: 9 * t, s) for s in (1e-2, 1e-4, 1e-8)]
wild = [steps(lambda t: 9 * np.log(t), s) for s in (1e-2, 1e-4, 1e-8)]
check("A past from 0 to 1 without a first moment, in which the change is calm: only so many steps. So there is a first one", calm[0] == calm[1] == calm[2] > 0, f"{calm} steps back to 1/100, 1/10 000, 1/10^8")
check("If ever more happens towards 0, the steps never end, though the time does", wild[0] < wild[1] < wild[2] and abs(wild[2] / wild[1] - 2) < .1, f"{wild}")

print("--- 4. A true trace that shares nothing")
a, b = np.array([.9, .1]), np.array([.5, .5])
joint = np.multiply.outer(a, b)
odds = joint[0, 1] / joint[:, 1].sum()
check("A fact with odds 0.9 and a paper that has nothing to do with it: by the definition the paper is a true trace", abs(odds - .9) < 1e-12 and abs(np.linalg.matrix_rank(joint) - 1) < 1e-12, "0.9 against 0.5, and nothing is shared")
rho, plus = np.diag([.9, .1]), np.ones((2, 2)) / 2
first = np.diag([1., 0.])
odds = np.trace(plus @ first @ rho @ first) / sum(np.trace(plus @ q @ rho @ q) for q in (first, np.eye(2) - first))
check("With two ways it can happen, too, if the trace is a question of another kind", abs(odds - .9) < 1e-12)

print("--- 5. Empty in the mean")
rows, big = [], []
for D in (64, 256, 1024, 4096):
    v = rng.normal(size=(400, D)) + 1j * rng.normal(size=(400, D))
    w = abs(v) ** 2
    w /= w.sum(1, keepdims=True)
    rows.append((D, (w.max(1) * D).mean(), np.log(D) + .577))
check("The most likely way is about ln D times as likely as if all were alike", all(abs(x / y - 1) < .06 for _, x, y in rows), ", ".join(f"{D}: {x:.1f}" for D, x, _ in rows))

print("--- 6. The share that is filled when light was set free")
R, warmth, lp = 6e21, .26, 1.616e-35
formula = 4 / 3 * (1.973e-7 / (2 * np.pi * R)) / warmth
quanta = 411e6 * 1090 ** 3 * (1 + 3 * 7 / 8 * (4 / 11))                             # light and neutrinos, per cubic metre
direct = 3.6 * quanta * 4 / 3 * np.pi * R ** 3 / (np.pi * R ** 2 / lp ** 2)
check("The formula is off by about 4 there, since dust rules", 3 < formula / direct < 5, f"{formula:.1e} against {direct:.1e}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
