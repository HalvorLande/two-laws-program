"""Sprint 18, turn 7 (Opus). Audit of turn 6.

Part 1  The sign in the rotation test. Turn 6 picks the sign of J R^-1 J from the numbers. Here it is derived, and checked on Fock space.
Part 2  How sharply does the ramp of turn 6 see 2 pi? The same trace distance for other slopes.

Run:  python -B -X utf8 -W error s18_t007_audit.py
"""
import sys
from functools import reduce

import numpy as np

import s18_t007_forces as F

pi = np.pi
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. Four odd modes, two on each side, filled modes chosen at random with complex phases")
rng = np.random.default_rng(1)
I2, Z, a = np.eye(2), np.diag([1., -1.]), np.array([[0., 1.], [0., 0.]])
cs = [reduce(np.kron, [Z] * j + [a] + [I2] * (3 - j)) for j in range(4)]
cd = lambda f: sum(f[j] * cs[j].T for j in range(len(f)))
V = np.linalg.qr(rng.normal(size=(4, 2)) + 1j * rng.normal(size=(4, 2)))[0]
vac = np.zeros(16)
vac[0] = 1
W = cd(V[:, 0]) @ cd(V[:, 1]) @ vac
u, r, vh = np.linalg.svd(W.reshape(4, 4))                                 # side = first two modes = first factor
G = reduce(np.kron, [Z] * 4)


def J(v):
    x = u.conj().T @ v.reshape(4, 4) @ vh.conj().T
    return (u @ x.conj().T @ vh).ravel()


C = V @ V.conj().T
q, m = np.linalg.eigh(C[:2, :2])
M = np.zeros((4, 4), complex)
M[2:, :2] = (C[2:, :2] @ m / np.sqrt(q * (1 - q))) @ m.conj().T            # the partner map, as turn 6 has it
M[:2, 2:] = M[2:, :2].conj().T
f, g = np.zeros((2, 4), complex)
f[:2], g[2:] = rng.normal(size=2) + 1j * rng.normal(size=2), rng.normal(size=2) + 1j * rng.normal(size=2)
c = lambda f: cd(f).conj().T
back, there = cd(M @ f), c(M @ f)
d1 = np.linalg.norm(J(cd(f) @ W) - there @ W)
d2 = np.linalg.norm(J(c(f) @ W) - cd(M @ f) @ W), np.linalg.norm(J(c(f) @ W) + cd(M @ f) @ W)
check("J c+(f) W = + c(Mf) W, but J c(f) W = - c+(Mf) W. The two steps of J R^-1 J have opposite signs", d1 < 1e-12 and d2[1] < 1e-12 < d2[0], f"off by {d1:.0e} and {d2[1]:.0e}; with the other sign {d2[0]:.2f}")
print("     So J R^-1 J on c+(f) W is c+(-M R^-1 M f) W. Turn 6 leaves the minus out, finds a defect of 2.0000, and turns the sign to the smaller defect.")
print("     With the minus the defect is the one it prints (5e-11, 0.019, 0.036). The result stands, now without a choice.")

print("--- 2. The ramp of turn 6 with the slope left free: trace distance between the side and exp(-kap ramp)")
rows = []
for N in (8, 10, 12, 14, 16):
    ch = F.Chain(N, .5, .1)
    l = N // 2
    b = np.arange(2 ** l)
    sz = np.array([((b >> j) & 1) - .5 for j in range(l)])
    H = np.zeros((2 ** l, 2 ** l))
    for d, w in ((1, 1.), (2, .1)):
        for j in range(l - d):
            x = N / (2 * pi) * np.sin(2 * pi * (j + (d + 1) / 2) / N) * w / ch.v
            H[b, b] += .5 * x * sz[j] * sz[j + d]
            i = np.where(sz[j] != sz[j + d])[0]
            H[i ^ (1 << j) ^ (1 << (j + d)), i] += .5 * x
    X = np.zeros((2 ** l, 2 ** l))
    X[ch.st & (2 ** l - 1), ch.st >> l] = ch.W
    rho = X @ X.T
    e, U = np.linalg.eigh(H)
    ks = np.arange(.7, 1.301, .01)
    td = []
    for k in ks:
        p = np.exp(-2 * pi * k * (e - e[0]))
        td.append(.5 * abs(np.linalg.eigvalsh(rho - (U * (p / p.sum())) @ U.T)).sum())
    td = np.array(td)
    one = td[np.argmin(abs(ks - 1))]
    near = ks[td <= one + 1e-12]
    rows.append((N, one, ks[np.argmin(td)], td.min(), near.min(), near.max()))
    print(f"     N = {N}: at 2 pi {one:.4f}; best slope {rows[-1][2]:.2f} x 2 pi gives {td.min():.4f}; as good as 2 pi or better: {near.min():.2f} to {near.max():.2f}")
rows = np.array(rows)
check("Turn 6's distances are reproduced", np.allclose(rows[:4, 1], [.0599, .0247, .0377, .0222], atol=2e-4))
check("They fall within N/2 even and within N/2 odd, but not from size to size", rows[0, 1] > rows[2, 1] > rows[4, 1] and rows[1, 1] > rows[3, 1] and rows[2, 1] > rows[1, 1])
check("The distance prefers a slope below 2 pi at every size. So it supports 2 pi to some per cent, and does not single it out", np.all(rows[:, 2] < 1), "best " + ", ".join(f"{v:.2f}" for v in rows[:, 2]))

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
