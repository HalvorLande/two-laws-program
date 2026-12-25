"""Sprint 13, turn 7 (Opus). G2b: 'whatever can be asked in a part is enough to reach any state' (row reach) in a finite room.

Ring of N places, half-filled hopping fermions. c+(f), f in the part B, has operator norm |f| and makes the wave (1-E) f.
So the best approach to a wave t at a given norm is a least-squares problem, solved exactly here.

Part 1  Counting: which parts can reach everything at all.
Part 2  Long waves: the error against the norm that is paid.
Part 3  What stays when the room grows.
        Not computed: the error left for long waves when the norm is not limited. Double precision cannot tell.

Run:  python -B -X utf8 -W error s13_t007_reach.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. Counting")
ok = []
for dB, dR in ((2, 2), (2, 4), (3, 9), (4, 2), (2, 8)):
    v = rng.normal(size=(dB, dR)) + 1j * rng.normal(size=(dB, dR))       # empty state as a matrix B x rest
    span = np.array([np.outer(np.eye(dB)[i], v[j]).ravel() for i in range(dB) for j in range(dB)])
    ok.append(np.linalg.matrix_rank(span) == dB * min(dB, dR))
check("Questions in a part with b ways reach at most b x min(b, rest) of b x rest dimensions. With b < rest NOT everything, whatever the state is", all(ok))
print("     So in a finite room 'reach' is false as it stands for a cone or any part with less than half the ways. A share b/rest is reached.")

print("--- 2. Long waves")


def waves(N):
    k = 2 * np.pi * (np.arange(N) + .5) / N
    emp = np.cos(k) < 0
    return np.exp(1j * np.outer(np.arange(N) + .5, k[emp])) / np.sqrt(N), k[emp]


def packet(N, x0, wid, k0):
    U, k = waves(N)
    x = np.arange(N) + .5
    dist = (x - x0 + N / 2) % N - N / 2
    t = U.conj().T @ (np.exp(-dist ** 2 / (2 * wid ** 2)) * np.exp(1j * k0 * dist))
    return U, t / np.linalg.norm(t)


def approach(U, t, B):
    """singular values of f -> (1-E) f on B, and the parts of t along them"""
    a, s, _ = np.linalg.svd(U[B].conj().T, full_matrices=False)
    return s, np.abs(a.conj().T @ t) ** 2


def error_at_norm(s, c, nrm):
    """least |(1-E) f - t| with |f| <= nrm"""
    rest = max(0., 1 - c.sum())
    f2 = lambda m: np.sum(s ** 2 * c / (s ** 2 + m) ** 2)
    lo, hi = 1e-18, 1e6
    if f2(lo) > nrm ** 2:
        for _ in range(200):
            mid = np.sqrt(lo * hi)
            lo, hi = (mid, hi) if f2(mid) > nrm ** 2 else (lo, mid)
    m = hi if f2(1e-18) > nrm ** 2 else 1e-18
    return np.sqrt(rest + np.sum(c * (m / (s ** 2 + m)) ** 2))


def setup(N, b, d, soft):
    """part = b N places. Target: a packet of width N/32 centred d N beyond the end of the part. soft: long waves, else short ones"""
    U, t = packet(N, (b + d) * N, N / 32, np.pi / 2 + 2 * np.pi * 8 / N if soft else np.pi)
    return approach(U, t, np.arange(int(b * N)))


norms = (1, 10, 100, 1e4, 1e6)
print("     N = 256, part = a quarter of the ring. Error left at operator norm" + "".join(f"{n:>9g}" for n in norms))
tabl = {}
for d in (1 / 32, 1 / 16, 1 / 8, 1 / 4):
    s, c = setup(256, .25, d, True)
    tabl[d] = [error_at_norm(s, c, n) for n in norms]
    print(f"       packet {d:.4f} of the ring away                              " + "".join(f"{v:9.3f}" for v in tabl[d]))
check("Near waves are reached cheaply, far ones hardly at all: at norm 100 the error grows steadily with distance", all(np.diff([tabl[d][2] for d in tabl]) > 0) and tabl[1 / 4][4] > .5 and tabl[1 / 32][3] < tabl[1 / 32][0])
sm = [np.log(1 / setup(N, .25, 1 / 16, True)[0].min()) for N in (32, 48, 64)]
check("The dearest direction costs a norm that grows exponentially with the number of places in the part", np.all(np.diff(sm) > .2), "log norm at 8, 12, 16 places: " + ", ".join(f"{v:.1f}" for v in sm))

print("--- 3. A larger room")
Ns = (64, 128, 256, 512)
soft = [error_at_norm(*setup(N, .25, 1 / 16, True), 100) for N in Ns]
hard = [error_at_norm(*setup(N, .25, 1 / 16, False), 1e6) for N in Ns]
dear = [error_at_norm(*setup(N, .25, 1 / 16, True), 1e6) for N in Ns]
rand_ = []
for N in Ns:
    U, _ = waves(N)
    t = rng.normal(size=U.shape[1]) + 1j * rng.normal(size=U.shape[1])
    s, c = approach(U, t / np.linalg.norm(t), np.arange(N // 4))
    rand_.append(np.sqrt(max(0, 1 - c.sum())))
print("     places                                    " + "".join(f"{N:9d}" for N in Ns))
print("     long wave, norm 100                       " + "".join(f"{v:9.3f}" for v in soft))
print("     long wave, norm 1e6                       " + "".join(f"{v:9.3f}" for v in dear))
print("     shortest waves, norm 1e6                  " + "".join(f"{v:9.3f}" for v in hard))
print("     typical wave, any norm                    " + "".join(f"{v:9.3f}" for v in rand_))
check("At a FIXED norm the error settles at a value above zero. It is a price of physics and not of the grid", abs(soft[-1] / soft[-2] - 1) < .01 and abs(dear[-1] / dear[-2] - 1) < .02 and dear[-1] > .1, f"{soft[-1]:.3f} at norm 100, {dear[-1]:.3f} at norm 1e6")
check("For a typical wave, or a short one, the error stays near sqrt(1 - share) = 0.71 or above, however large the room is", abs(rand_[-1] - np.sqrt(.5)) < .05 and hard[-1] > .7)
half = [np.linalg.svd(waves(N)[0][:N // 2].conj().T, compute_uv=False).min() for N in (8, 12, 16)]
check("Exactly half the ring does reach everything (row 5, 6 and 7 use such sides), at a growing price", min(half) > 1e-9 and half[2] < half[0], ", ".join(f"norm {1 / v:.0e}" for v in half))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
