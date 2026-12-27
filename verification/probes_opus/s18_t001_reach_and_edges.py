"""Sprint 18, turn 1 (Opus). F2, second half: warm rooms, massive waves, and whether 'reach' and the count at an edge (row D) can both hold.

Part 1  Warm empty state (free, light-like): the same law with the view taken in a strip of width beta/2.
Part 2  Massive waves (free, 1+1).
Part 3  Reach forces shared entropy: if A in O with |A| <= L makes B W up to error e (B outside with |B| <= 1, <W, B W> = 0, q = |B W|),
        then I(O : outside part) >= [q (q - e)/L]^2 / 2.   Any finite room. Tested on two spin chains.
Part 4  What two half-spaces share across a gap d, free massless Dirac field in 3+1: c A/d^2. Against A/4 l^2 at the edge.

Run:  python -B -X utf8 -W error s18_t001_reach_and_edges.py
"""
import sys

import numpy as np
from scipy.special import expit

from s18_t001_solver import chain, least, one

pi = np.pi
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def errors(D, t, Ls):
    """least |D f - t| at |f| <= L, one creator"""
    u, s, _ = np.linalg.svd(D, full_matrices=False)
    t = t / np.linalg.norm(t)
    ok = s > 1e-14
    c = abs(u[:, ok].conj().T @ t) ** 2
    return np.array([one(s[ok], c, max(0, 1 - c.sum()), L) for L in Ls]), np.linalg.norm(D.conj().T @ t)


Ls = 10. ** np.array([1, 2, 4, 6, 8])
print("--- 1. A warm empty state. Part r = 64, T = 64, s = 16, ring 4096. beta = 1/temperature")


def strip(T, s, r, beta):
    z = np.exp(2 * pi * (T + 1j * s) / beta)
    return (np.angle(z - np.exp(pi * r / beta)) - np.angle(z - np.exp(-pi * r / beta))) / pi


ra = []
for beta in (1e6, 512, 256, 128):
    N, r, T, sg = 4096, 64, 64, 16
    k = -pi / 2 + 2 * pi * (np.arange(N) + .5) / N
    e = k - pi / 2
    up = np.sqrt(expit(np.clip(beta * e, -700, 700)))
    j = np.arange(r) - (r - 1) / 2
    er, _ = errors(up[:, None] * np.exp(-1j * np.outer(k, j)) / np.sqrt(N), up * np.exp(-sg * e - 1j * k * T), Ls)
    h = strip(T, sg, r, beta)
    m = -np.polyfit(np.log(Ls[:4]), np.log(er[:4]), 1)[0]
    ra.append(m * (1 - h) / h)
    print(f"     beta = {beta:9.0f}: h = {h:.4f}. Error at norm 10, 1e4, 1e8: {er[0]:.3f}, {er[2]:.3f}, {er[4]:.3f}. Power {m:.4f}, h/(1-h) = {h / (1 - h):.4f}")
check("Warmth keeps the law and shrinks the view. Down to norm 1e6 no floor appears, only a higher price", max(abs(np.array(ra) - 1)) < .03, "measured/stated " + ", ".join(f"{v:.3f}" for v in ra))
v = [np.log(1 / strip(T, 16, 64, 128)) for T in (128, 256, 384)]
check("Beyond the thermal length ln(1/h) grows as 2 pi T/beta: the norm grows as the exponential of an exponential", np.allclose(np.diff(v), 2 * pi * 128 / 128, rtol=.02))

print("--- 2. Massive waves in 1+1 (both directions). Part r = 32, width 16, distance R. Second line: half the spacing")


def massive(c, R, m):
    N, r, sg, R, m = 2048 * c, 32 * c, 16 * c, R * c, m / c
    k = -pi + 2 * pi * (np.arange(N) + .5) / N
    e = np.hypot(np.sin(k), m)
    nx, nz = np.sin(k) / e, m / e
    ph = np.exp(-1j * np.outer(k, np.arange(r) - (r - 1) / 2)) / np.sqrt(N)
    P = lambda a, b: .5 * np.concatenate([(1 + nz)[:, None] * a + nx[:, None] * b, nx[:, None] * a + (1 - nz)[:, None] * b])
    t = (np.exp(-sg * e - 1j * k * R) * (np.cos(k) > 0))[:, None]
    return errors(np.hstack([P(ph, 0 * ph), P(0 * ph, ph)]), P(t, 0 * t)[:, 0], Ls)


tO, cl = {}, []
for m in (0., 1 / 32, 1 / 16, 1 / 8):
    for c in (1, 2) if m == 1 / 16 else (1,):
        row = []
        for R in (32, 64, 96):
            er, tO[m, R, c] = massive(c, R, m)
            cl.append(np.all(1 - er <= Ls * tO[m, R, c] + 1e-9))
            row.append(f"R = {R}: {er[0]:.3f}, {er[2]:.3f}, {er[4]:.3f}")
        print(f"     m = {m:.4f}. Error at norm 10, 1e4, 1e8.  " + ";  ".join(row))
        if m == 1 / 16:
            tO["er", c] = er
rt = [np.log(tO[m, 64, 1] / tO[m, 96, 1]) / (32 * m) for m in (1 / 16, 1 / 8)]
check("What a far packet shares with the part falls as e^(-mR), and 1 - error <= norm x this", all(1 <= v < 1.25 for v in rt) and all(cl), "rate/m " + ", ".join(f"{v:.2f}" for v in rt))
check("The numbers are those of the waves and not of the lattice", np.max(abs(tO["er", 1] - tO["er", 2])[:4]) < .01)

print("--- 3. Reach forces shared entropy. Chains of 10 spins, part = first 4, target = spin at the far side of a gap")


def S(p):
    p = p[p > 1e-15]
    return -np.sum(p * np.log(p))


def entropy(W, keep, n):
    keep = list(keep)
    X = np.transpose(W.reshape((2,) * n), keep + [i for i in range(n) if i not in keep]).reshape(2 ** len(keep), -1)
    return S(np.linalg.svd(X, compute_uv=False) ** 2)


ok, tight = [], []
for g, hz, nm in ((1., 0., "critical, solvable"), (1.4, .5, "gapped, not solvable")):
    n = 10
    H, _ = chain(n, g, hz)
    E, V = np.linalg.eigh(H)
    W = V[:, 0]
    X = W.reshape(16, -1)
    for site in (5, 7, 9):
        z = 1. - 2 * ((np.arange(2 ** n) >> (n - 1 - site)) & 1)
        B = z - np.sum(W ** 2 * z)
        B /= abs(B).max()
        Y = (B * W).reshape(16, -1)
        q = np.linalg.norm(Y)
        I = entropy(W, range(4), n) + entropy(W, [site], n) - entropy(W, [0, 1, 2, 3, site], n)
        row = []
        for L in (.3, 1, 10, 100):
            e, _ = least(X @ X.T, Y @ X.T, q * q, L, it=1200)
            f = (q * max(0, q - e) / L) ** 2 / 2
            ok.append(f <= I + 1e-9)
            row.append(f / I)
        tight.append(max(row))
        print(f"     {nm}, gap of {site - 4} spins: shares I = {I:.2e}. Forced share of I at norm 0.3, 1, 10, 100: " + ", ".join(f"{v:.2g}" for v in row))
check("The statement holds, and at small norm it is not empty: up to a good part of I is forced", all(ok) and max(tight) > .1, f"up to {max(tight):.2f}")
print("     So 'reach' needs I > 0 and no more: a tiny I is allowed and makes reach dear, norm >= q (q - e)/sqrt(2 I).")

print("--- 4. The count at an edge, free Dirac field")


def ent(C):
    l = np.clip(np.linalg.eigvalsh(C), 1e-16, 1 - 1e-16)
    return -np.sum(l * np.log(l) + (1 - l) * np.log(1 - l))


def shared(n, d, m):
    """two blocks of n places, gap d, mass m, in 1+1. Two species on the lattice, so half of it is returned"""
    L = 2 * n + d
    N = 4 * L
    k = 2 * pi * (np.arange(N) + .5) / N
    e = np.hypot(np.sin(k), m)
    D = np.exp(1j * np.outer(np.arange(-L + 1, L), k)) / N
    i = np.subtract.outer(np.arange(L), np.arange(L)) + L - 1
    x, z = (D @ (np.sin(k) / e))[i], (D @ (m / e))[i]
    C = .5 * (np.eye(2 * L) - np.block([[z, x], [x, -z]]))
    a, s = np.arange(n), np.r_[0:n, n + d:L]
    at = lambda s: C[np.ix_(np.r_[s, s + L], np.r_[s, s + L])]
    return (2 * ent(at(a)) - ent(at(s))) / 2, ent(at(a)) / 2


us = np.array([.15, .3, .5, .75, 1, 1.4, 1.9, 2.5, 3.2, 4.])
co = {}
for d, n in ((6, 72), (10, 120)):
    I = np.array([shared(n, d, u / d)[0] for u in us])
    y = us * I
    co[d] = 2 * (np.trapezoid(np.r_[0, y], np.r_[0, us]) + y[-1] / 2) / (2 * pi)   # sum over waves along the edge: each is a 1+1 field of mass k
    print(f"     gap {d} places: I at u = mass x gap = 0.5, 1, 2.5: {I[2]:.4f}, {I[4]:.4f}, {I[7]:.5f}.  c = {co[d]:.4f}")
check("Two half-spaces share c A/d^2 with c about 0.02 for one massless Dirac field, the same at two spacings", abs(co[10] / co[6] - 1) < .03 and .018 < co[10] < .025)
lp = 1.616e-35
for d in (1e-15, 1.):
    print(f"     gap {d:g} m: share of the edge count A/4 l^2 is 4 c (l/d)^2 = {4 * co[10] * (lp / d) ** 2:.0e} for each such field")
I1, S1 = shared(120, 10, 1e-4)
check("In 1+1 without a mass the same share is not small: there it falls only with the logarithm of the spacing", I1 / S1 > .1, f"I/S = {I1 / S1:.2f} for blocks of 120 and a gap of 10")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
