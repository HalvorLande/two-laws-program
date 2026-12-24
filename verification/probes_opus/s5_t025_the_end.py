"""Sprint 5, turn 25. Does whoever has a true trace also have an end? No, not from 0h alone.

Part 1  What has come once comes again for ever, in every finite room that lasts for ever. So traces of an early time are drowned.
Part 2  Two worlds that began, last for ever in one finite room, and keep true traces for ever.
Part 3  What can still be told in an endless time: only what is kept for ever. The bound, for every room.
Part 4  How exactly must a thing be kept, for its trace to last for ever?

Run:  python -B -X utf8 -W error s5_t025_the_end.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def turn(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / abs(np.diag(r)))


def rule(n):
    h = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return (h + h.conj().T) / (2 * n ** .5)


print("--- 1. What has come once comes again")
least, rooms = np.inf, 0
for _ in range(20):
    D = int(rng.integers(8, 25))
    K = int(rng.integers(2, D + 1))
    levels = np.concatenate([np.arange(K), rng.integers(0, K, D - K)])            # K different energies, some of them shared
    V = turn(D)
    g = rng.normal(size=(D, 3)) + 1j * rng.normal(size=(D, 3))
    now = g @ g.conj().T
    now /= np.trace(now).real
    inside = V.conj().T @ now @ V
    mean = V @ (inside * (levels[:, None] == levels[None, :])) @ V.conj().T       # the mean over an endless time
    least = min(least, np.linalg.eigvalsh(K * mean - now)[0])
    rooms += 1
check("The mean state over an endless time is at least (state now) / (number of energies). So a trace that has come once comes again for ever, and the share of any early time goes to nothing", least > -1e-10, f"{rooms} rooms, least eigenvalue {least:.0e}")

print("--- 2. Two worlds that remember for ever")
D, k = 1024, 8
step = np.arange(D)
others = rng.permutation(np.arange(k, D))
step[:k] = np.roll(np.arange(k), -1)                                              # eight states go round
step[others] = np.roll(others, -1)                                                # all others go round, too, in one long circle
trace = np.zeros(D, bool)
trace[[1, *others[:15]]] = True                                                   # sixteen states, one of them in the small circle
past = np.zeros(D, bool)
past[0] = True
mean = np.zeros(D)
mean[:k] = 1 / k                                                                  # it began in the small circle and stays there


def told(mean, step, past, trace):
    """Odds that the past was there one step ago, given the trace now."""
    return (past * mean)[trace[step]].sum() / mean[trace[step]].sum()


odds = told(mean, step, past, trace)
bits = lambda s: -np.log2(s.mean())
order = np.log2(D * mean.max())
rarity = -np.log2(mean[trace].sum())
check("Eight states that go round for ever (Gemini). The past costs four bits more than its trace, is there at one moment in eight, and the trace is true for ever", odds > 1 - 1e-12 and bits(past) - bits(trace) == 4 and abs(mean[past].sum() - 1 / 8) < 1e-12, f"odds {odds:.3f}, chance {past.sum() / D:.4f}")
check("It is paid for with order that is kept for ever: 7 bits, and the trace is rare by 3. The past costs 10", abs(order + rarity - bits(past)) < 1e-9, f"{order:.0f} + {rarity:.0f} = {bits(past):.0f}")
n = 7


def remembers(H):
    """A fact, a paper and other things. At the start the fact is copied onto the blank paper, once. Then the rule H for ever.
    Odds that the fact was 1, given that the paper says 1 at a moment that nobody knows."""
    dim = H.shape[0]
    rest = dim // 4
    e, V = np.linalg.eigh(H)
    out = []
    for fact in (0, 1):
        start = np.zeros((dim, dim), complex)
        at = (2 * fact + fact) * rest                                             # the paper says what the fact says
        psi = rng.normal(size=(rest, 2)) + 1j * rng.normal(size=(rest, 2))
        start[at:at + rest, at:at + rest] = psi @ psi.conj().T / (abs(psi) ** 2).sum()
        weight = np.einsum("ij,jk,ki->i", V.conj().T, start, V).real
        says = np.kron(np.kron(np.ones(2), [0, 1]), np.ones(rest))
        out.append(float(weight @ (abs(V.T) ** 2 @ says)))
    return out[1] / sum(out)


def kept_rule(dim):
    """A rule that never changes the fact nor the paper, and stirs all else."""
    H = np.zeros((dim, dim), complex)
    q = dim // 4
    for j in range(4):
        H[j * q:(j + 1) * q, j * q:(j + 1) * q] = rule(q) + rng.normal() * np.eye(q)
    return H


still = remembers(kept_rule(2 ** n))
lost = np.mean([remembers(rule(2 ** n)) for _ in range(6)])
check("A thing that has happened once, written in something that the rule never changes: the trace is true for ever. If the rule stirs everything, it says nothing in the end", still > 1 - 1e-9 and abs(lost - .5) < .06, f"odds {still:.3f} and {lost:.3f}, without a trace 0.500")

print("--- 3. What can still be told")
worst, tried, close = -np.inf, 0, 0
for _ in range(400):
    size = 64
    m = np.arange(size)
    cuts = np.sort(rng.choice(np.arange(1, size), int(rng.integers(0, 6)), replace=False))
    circles = np.split(rng.permutation(size), cuts)
    go = np.empty(size, int)
    for c in circles:
        go[c] = np.roll(c, -1)
    share = rng.dirichlet(np.full(len(circles), .4))                              # how likely the beginning left the world in each circle
    mean = np.empty(size)
    for c, w in zip(circles, share):
        mean[c] = w / len(c)
    R = np.zeros(size, bool)
    R[rng.choice(size, int(rng.integers(2, 17)), replace=False)] = True
    back = int(rng.integers(1, 9))
    where = m.copy()
    for _ in range(back):
        where = go[where]                                                         # where each state is after `back` steps
    source = m[R[where]]                                                          # the states whose trace is there later
    A = np.zeros(size, bool)
    best = source[np.argsort(-mean[source])][:max(1, R.sum() // 2)]               # the half of them that is most likely: the best past for this trace
    A[best] = True
    p = mean[A & R[where]].sum() / mean[R].sum()
    bound = np.log(size * mean.max()) - np.log(mean[R].sum()) - np.log(size / A.sum())
    worst = max(worst, np.log(max(p, 1e-300)) - bound)
    close += bound < np.log(1.01) + np.log(max(p, 1e-300))
    tried += 1
check("In an endless time ln(odds of the past) is never above (order that is kept for ever) + (rarity of the trace) - (cost of the past)", worst < 1e-9 and close > 0, f"{tried} rooms with their best past, {close} of them within 1 % of the bound")
even = []
for _ in range(200):                                                              # any past and any trace in a world that has always been even
    go = rng.permutation(64)
    A, R = rng.random(64) < .3, rng.random(64) < .3
    if R.any():
        even.append((told(np.full(64, 1 / 64), go, A, R), (A & R[go]).sum() / R.sum()))
better = []
for _ in range(200):                                                              # and in a world with a little order
    size = int(rng.integers(3, 65))
    p = rng.dirichlet(np.full(size, 50.))
    go = rng.permutation(size)
    A, R = np.zeros(size, bool), np.zeros(size, bool)
    A[np.argmax(p)] = True                                                        # the past is the likeliest way
    source = np.zeros(size, bool)
    source[[np.argmax(p), np.argmin(p)]] = True                                   # the trace is true of it, and of the least likely one
    R[go[source]] = True
    better.append(told(p, go, A, R) - .5)
check("There is a trace that is better than chance exactly where there is order", max(abs(a - b) for a, b in even) < 1e-12 and min(better) > 0, f"{len(even)} even worlds, {len(better)} others, least gain {min(better):.0e} over one half")

print("--- 4. How exactly must it be kept?")
print("       ways   leak that makes the trace useless   distance between energies")
halves, gaps = [], []
leaks = np.geomspace(.01, 2, 12)
for size in (16, 32, 64, 128, 256):
    curve = np.zeros(len(leaks))
    times = {16: 40, 32: 30, 64: 20, 128: 12, 256: 5}[size]
    for _ in range(times):
        H0, H1 = kept_rule(size), rule(size)
        curve += np.array([remembers(H0 + x * H1) for x in leaks]) / times
    k = np.nonzero(curve < .75)[0][0]
    part = (curve[k - 1] - .75) / (curve[k - 1] - curve[k])
    halves.append(np.exp(np.log(leaks[k - 1]) + part * np.log(leaks[k] / leaks[k - 1])))
    gaps.append(np.mean(np.diff(np.linalg.eigvalsh(kept_rule(size)))))
    print(f"       {size:4d}   {halves[-1]:.4f}                              {gaps[-1]:.4f}")
power = np.polyfit(np.log([16, 32, 64, 128, 256]), np.log(halves), 1)[0]
check("The larger the room, the smaller the leak that drowns the trace. It falls about like 1/root(ways)", -.7 < power < -.3 and halves[-1] < halves[0] / 2, f"power {power:.2f}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
