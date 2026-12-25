"""Sprint 15, turn 7. A small world where alike things do steer each other, all the time, and one light cone comes out.

A ring of N spins one half. Neighbours exchange: h = S.S, and second neighbours with J2 = 0.241167, where the slow corrections are known to vanish.
This is not the family W(L). It has one dimension, and its spins do not face a way in that dimension.

Run:  python -B -X utf8 -W error s15_t007_interacting_chain.py
"""
import math
import sys

import numpy as np
from scipy.linalg import expm
from scipy.sparse import csr_matrix, identity
from scipy.sparse.linalg import eigsh

results = []
few = lambda xs, f=".3f": ", ".join(format(float(x), f) for x in xs)


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. Two of them")
s = [np.array([[0, 1], [1, 0]]) / 2, np.array([[0, -1j], [1j, 0]]) / 2, np.diag([.5, -.5])]
one = np.eye(2)
h = sum(np.kron(a, a) for a in s)
SWAP = np.eye(4)[[0, 2, 1, 3]]
check("The law is the same for both, and for all turns of the two", max(np.abs(SWAP @ h @ SWAP - h).max(), *(np.abs(h @ (np.kron(a, one) + np.kron(one, a)) - (np.kron(a, one) + np.kron(one, a)) @ h).max() for a in s)) < 1e-14)
steer = lambda rho: np.trace((h @ np.kron(one, rho)).reshape(2, 2, 2, 2), axis1=1, axis2=3)
up = np.diag([1., 0])
check("What the one is steers the other, in first order. One that is wholly open steers nothing", np.abs(steer(up) - s[2] / 2).max() < 1e-14 and np.abs(steer(one / 2)).max() < 1e-14)
turned = []
for n in (10, 40, 160):
    rho = np.array([[.5, .5], [.5, .5]], complex)
    U = expm(-1j * math.pi / n * h)
    for _ in range(n):                                                 # each time with a fresh partner
        rho = np.trace((U @ np.kron(rho, up) @ U.conj().T).reshape(2, 2, 2, 2), axis1=1, axis2=3)
    turned.append(float(np.angle(rho[1, 0])))
check("Small pieces add up, also when each has a fresh partner", all(abs(abs(t) - math.pi / 2) < 3 / n for t, n in zip(turned, (10, 40, 160))), few(turned))

print("--- 2. The ring")


def ring(N, J2):
    st = np.array([x for x in range(1 << N) if bin(x).count("1") == N // 2])
    pos = np.full(1 << N, -1)
    pos[st] = i = np.arange(len(st))
    r, c, v, dg = [i], [i], [], np.zeros(len(st))
    for d, J in ((1, 1.), (2, J2)):
        for a in range(N):
            b = (a + d) % N
            x = (st >> a & 1) != (st >> b & 1)
            dg += J * np.where(x, -.25, .25)
            r.append(i[x])
            c.append(pos[st[x] ^ (1 << a | 1 << b)])
            v.append(np.full(x.sum(), J / 2))
    H = csr_matrix((np.concatenate([dg] + v), (np.concatenate(r), np.concatenate(c))), shape=(len(st),) * 2)
    T = csr_matrix((np.ones(len(st)), (pos[((st << 1) & ((1 << N) - 1)) | (st >> (N - 1))], i)), shape=(len(st),) * 2)
    return H, T, st


def low(H, T, k, count, vec=False):
    """Lowest energies among the waves with momentum k. All others are lifted."""
    A = H + 30 * (identity(H.shape[0]) - (T * np.exp(-1j * k) + T.T * np.exp(1j * k)) / 2)
    e, v = eigsh(A.tocsr(), k=count, which="SA", v0=np.random.default_rng(1).normal(size=H.shape[0]).astype(complex))
    o = np.argsort(e)
    return (e[o], v[:, o]) if vec else e[o]


SIZES, table, share = (8, 10, 12, 14, 16), {}, {}
for J2 in (0., .241167):
    for N in SIZES:
        H, T, st = ring(N, J2)
        q, kg = 2 * math.pi / N, 0 if N % 4 == 0 else math.pi
        (e0,), g = low(H, T, kg, 1, True)
        e1 = low(H, T, kg + math.pi, 2)
        speeds = (low(H, T, kg + q, 1)[0] - e0) / q, (low(H, T, kg + 2 * q, 1)[0] - e0) / (2 * q), (low(H, T, kg + math.pi + q, 1)[0] - e1[0]) / q
        table[J2, N] = speeds, (e1[0] - e0) / q, (e1[1] - e1[0]) / q
        if J2:
            p = abs(g[:, 0]) ** 2
            z = lambda d: float((p * np.where((st & 1) == (st >> d & 1), 1, -1)).sum())     # all three directions are alike
            I = lambda c: sum(w * math.log(4 * w) for w in [(1 + c) / 4] * 3 + [(1 - 3 * c) / 4])
            share[N] = [I(z(d)) for d in (1, N // 4, N // 2)]
J2 = .241167
spread = [np.ptp(table[J2, N][0]) / np.mean(table[J2, N][0]) for N in SIZES]
check("Three kinds of low waves, three speeds. The larger the ring, the more they are one", all(a > b for a, b in zip(spread, spread[1:])), "spread " + few(spread))
limit = [b + (b - a) * 14 ** 2 / (16 ** 2 - 14 ** 2) for a, b in zip(table[J2, 14][0], table[J2, 16][0])]      # errors like 1/N^2
check("Carried on to an endless ring they agree to half a per cent", np.ptp(limit) / np.mean(limit) < .005, few(limit, ".4f"))
v = float(np.mean(limit))
check("The lowest step up is half of what a wave costs with that speed, as in the known scale-free theory: a gap like 1/N, so no built-in length", abs(table[J2, 16][1] / v - .5) < .01 and table[J2, 16][2] < .01, f"{table[J2, 16][1] / v:.4f}, split {table[J2, 16][2]:.4f}")
check("Without the second neighbours the errors go away much more slowly", np.ptp(table[0., 16][0]) / 1.5 > .05 and abs(table[0., 16][1] / (math.pi / 2) - .5) > .05, f"{table[0., 16][1] / (math.pi / 2):.3f} instead of .5")
check("Two spins share less, the longer the distance and the larger the ring", all(x[0] > x[1] > x[2] for n, x in share.items() if n >= 12) and share[16][2] < share[8][2], "N = 16, distance 1, 4, 8: " + few(share[16], ".4f"))

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
