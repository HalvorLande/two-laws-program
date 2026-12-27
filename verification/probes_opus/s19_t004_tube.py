"""Sprint 19, turn 4 (Opus). C2: from the line to space.

Part 1  Speed instead of direction (answer to W10). Weight of density waves with energy up to A|p|: |k_R - k_L| <= 2 pi C/A for every A. No statement on which way anything goes is used.
Part 2  A long tube with magnetic flux through it is a line with large places. So the two-sided count holds in it at any strength of the forces.
        If the waves in it are nearly free, each kind gives (its handedness) x q^3 x flux. That is the balance of cubes.

Run:  python -B -X utf8 -W error s19_t004_tube.py
"""
import itertools

import numpy as np

pi, results = np.pi, []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


print("--- 1. Speed instead of direction")


def ring(N, V, skew):
    st = np.array(sorted(sum(1 << i for i in c) for c in itertools.combinations(range(N), N // 2)))
    n = (st[:, None] >> np.arange(N)) & 1
    H = np.diag((V * (n * np.roll(n, -1, 1)).sum(1)).astype(complex))
    for x in range(N):
        for r, a, dress in ((1, -1., None), (2, .25j * skew, None), (2, .3j * skew, (x + 1) % N)):
            y = (x + r) % N
            i = np.nonzero((n[:, y] == 1) & (n[:, x] == 0))[0]
            j = np.searchsorted(st, st[i] - (1 << y) + (1 << x))
            amp = a * (-1.) ** n[i][:, min(x, y) + 1:max(x, y)].sum(1) * (1 if y > x or (N // 2) % 2 else -1)
            if dress is not None:
                amp = amp * (n[i, dress] - .5)
            np.add.at(H, (j, i), amp); np.add.at(H, (i, j), np.conj(amp))
    return H, n


ok, txt = True, []
for V in (0., 1.8):
    N, p = 12, 2 * pi / 12
    H, n = ring(N, V, 1)
    e, u = np.linalg.eigh(H)
    w = []
    for s in (1, -1):
        f = (n * np.exp(1j * s * p * np.arange(N))).sum(1) * u[:, 0]
        w.append(abs(u.conj().T @ f) ** 2)
    E = e - e[0]
    C = ((w[0] + w[1]) * E).sum() / (N * p * p)
    k = lambda i, A: 2 * pi / (N * p) * w[i][E <= A * p].sum()
    for A in np.linspace(1.5, 40, 78):
        ok &= abs(k(0, A) - k(1, A)) <= 2 * pi * C / A + 1e-12
    txt.append(f"V = {V}: A = 5: {k(0, 5):.4f}, {k(1, 5):.4f}, A = 12: {k(0, 12):.4f}, {k(1, 12):.4f}, all: {k(0, 1e9):.4f}, C = {C:.2f}")
check("The bound 2 pi C/A holds for every A, on a ring where right is faster than left (12 places, every level computed)", ok, "; ".join(txt))

print("--- 2. The tube")


def tube(L, q, flux, Lz, K=pi / 2):
    """one kind of charge q: near kz = +K one handedness, near -K the other. L x L places across, flux in whole units, Lz places along. Returns light weight from each corner at +p and -p, and all weight"""
    x, y = np.divmod(np.arange(L * L), L)
    a = 2 * pi * q * flux / L ** 2
    Tx, Ty = np.zeros((L * L,) * 2, complex), np.zeros((L * L,) * 2, complex)
    for i in range(L * L):
        Tx[((x[i] + 1) % L) * L + y[i], i] = np.exp(-1j * a * L * y[i]) if x[i] == L - 1 else 1
        Ty[x[i] * L + (y[i] + 1) % L, i] = np.exp(1j * a * x[i])
    one, S = np.eye(L * L), lambda T: (T - T.conj().T) / 2j
    Cc = lambda T: (T + T.conj().T) / 2
    sx, sy, sz = np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])
    base = np.kron(sx, S(Tx)) + np.kron(sy, S(Ty)) + np.kron(sz, 2 * one - Cc(Tx) - Cc(Ty))
    kz = 2 * pi * (np.arange(Lz) + .5) / Lz - pi
    ev = [np.linalg.eigh(base + (np.cos(k) - np.cos(K)) * np.kron(sz, one)) for k in kz]
    M = .5 * np.sqrt(4 * pi * abs(q) * flux / L ** 2)                              # half the way to the next level in the field
    light, total = np.zeros((2, 2)), np.zeros(2)
    for s, col in ((1, 0), (-1, 1)):
        for i in range(Lz):
            (e0, v0), (e1, v1) = ev[i], ev[(i + s) % Lz]
            W = q * q * abs(v1[:, e1 > 0].conj().T @ v0[:, e0 < 0]) ** 2
            total[col] += W.sum()
            light[int(kz[i] > 0), col] += W[e1[e1 > 0][:, None] - e0[e0 < 0][None, :] < M].sum()
    return light, total


rows = {}
for q in (1, 2, 3, -2):
    rows[q] = tube(8, q, 1, 96)
    l, t = rows[q]
    print(f"     q = {q:+d}: corner +K gives {l[1, 0]:.3f} at +p and {l[1, 1]:.3f} at -p; corner -K gives {l[0, 0]:.3f} and {l[0, 1]:.3f}; all states {t[0]:.6f}, {t[1]:.6f}")
sign = {q: (rows[q][0][1, 0] - rows[q][0][1, 1]) for q in rows}
unit = np.sign(sign[1])
check("Each kind gives handedness x q^3 for one unit of flux", all(abs(unit * sign[q] / q ** 3 - 1) < .02 for q in rows), ", ".join(f"q = {q}: {unit * sign[q]:+.3f}" for q in rows))
check("Light weights at +p and -p are equal, and so are all weights", all(abs(l[:, 0].sum() - l[:, 1].sum()) < 1e-6 and abs(t[0] - t[1]) < 1e-9 * t[0] for l, t in rows.values()))
two = tube(8, 1, 2, 96)[0]
check("Two units of flux: twice as much", abs((two[1, 0] - two[1, 1]) / sign[1] - 2) < .02, f"{(two[1, 0] - two[1, 1]) / sign[1]:.3f}")
fam = [(6, 1), (3, -4), (3, 2), (2, -3), (1, 6)]
check("For the known family in sixths the sum is zero, without the positron it is not", sum(n * q ** 3 for n, q in fam) == 0 != sum(n * q ** 3 for n, q in fam[:-1]), f"without: {sum(n * q ** 3 for n, q in fam[:-1])}")

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
