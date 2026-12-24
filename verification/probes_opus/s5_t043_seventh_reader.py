"""Sprint 5, turn 43. The sums behind four finds of the seventh fresh reader.

Part 1  Heat and order, if someone counts in how an answer came out.
Part 2  A room that is settled at every moment has even odds in the mean only if no two of its ways go round at the same pace.
Part 3  A world that has grown, stops, and is stirred for ever keeps a little order. So it keeps true traces, worth little.
Part 4  An account that starts anywhere tells nothing. One that starts blank does.

Run:  python -B -X utf8 -W error s5_t043_seventh_reader.py [seed]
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
    return float(-(w * np.log2(w)).sum()) + 0.


def part(rho, keep):
    r = rho.reshape((2,) * 6)
    for i in sorted(set(range(3)) - set(keep), reverse=True):
        r = np.trace(r, axis1=i, axis2=i + r.ndim // 2)
    return r.reshape(2 ** len(keep), -1)


print("--- 1. One half of a pair is written on a blank paper")
psi = np.zeros((2, 2, 2))                                                          # the half, its other half elsewhere, the paper
psi[0, 0, 0] = psi[1, 1, 0] = 2 ** -.5
before = np.outer(psi.ravel(), psi.ravel())
write = np.zeros((8, 8))
for q in (0, 1):
    for r in (0, 1):
        for p in (0, 1):
            write[4 * q + 2 * r + (p ^ q), 4 * q + 2 * r + p] = 1
after = write @ before @ write.T
heat = lambda rho: S(part(rho, [0])) + S(part(rho, [2]))
order = lambda rho: 2 - S(part(rho, [0, 2]))
check("The half and the paper share nothing before", abs(heat(before) - S(part(before, [0, 2]))) < 1e-9)
check("If nobody counts in the answer, the heat of the two does not fall, and their order stays", heat(after) >= heat(before) - 1e-9 and abs(order(after) - order(before)) < 1e-9, f"heat {heat(before):.0f} to {heat(after):.0f}, order {order(before):.0f} to {order(after):.0f}")
told = []
for a in (0, 1):
    p = np.kron(np.eye(4), np.diag([1 - a, a]))
    c = p @ after @ p
    told.append(c / np.trace(c))
check("For one who counts it in, the heat falls to nothing and the order rises, though the two shared nothing", all(heat(c) < 1e-9 and abs(order(c) - 2) < 1e-9 for c in told))

print("--- 2. A room that is settled at every moment")


def least(pace, tries=2000):
    c = rng.normal(size=(tries, len(pace))) + 1j * rng.normal(size=(tries, len(pace)))
    c = np.vstack([np.ones(len(pace)), c])
    c /= np.linalg.norm(c, axis=1)[:, None]
    same = np.isclose(pace[:, None], pace[None, :])
    return min(np.log2(len(pace)) - S(np.outer(x, x.conj()) * same) for x in c)


apart = rng.uniform(0, 2 * np.pi, 8)
still = np.tile(rng.uniform(0, 2 * np.pi, 4), 2)
check("If no two of its ways go round at the same pace, its odds in the mean can be even", abs(least(apart)) < 1e-9)
check("If the rule leaves one bit alone, at least one bit of order is left, whatever the state", least(still) > 1 - 1e-9, f"{least(still):.3f}")

print("--- 3. Grown, stopped, and stirred for ever")
left = {}
for D in (64, 256, 1024):
    c = rng.normal(size=(60, D)) + 1j * rng.normal(size=(60, D))
    p = np.abs(c) ** 2
    p /= p.sum(1, keepdims=True)
    left[D] = np.log2(D) + (p * np.log2(p)).sum(1).mean()
check("About 0.6 bits of order are left, however many ways there are. So some trace is still a little better than chance", all(abs(x - (1 - np.euler_gamma) / np.log(2)) < .06 for x in left.values()), ", ".join(f"{D} ways: {x:.2f}" for D, x in left.items()))

print("--- 4. Accounts")


def account(start, chance, rounds=200):
    d = start.copy()
    for _ in range(rounds):
        d = chance * np.roll(d, 1) + (1 - chance) * np.roll(d, -1)
    return d


m = 1024
anywhere, blank = np.ones(m) / m, np.eye(m)[m // 2]
same = max(np.abs(account(anywhere, a) - account(anywhere, b)).sum() for a in (.1, .5) for b in (.5, .9))
differ = np.abs(account(blank, .1) - account(blank, .9)).sum() / 2
check("An account that starts anywhere says the same, whatever came. One that starts blank tells", same < 1e-9 and differ > .99, f"{same:.0e} and {differ:.2f}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
