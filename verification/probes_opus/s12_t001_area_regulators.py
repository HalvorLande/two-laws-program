"""Sprint 12, turn 1 (Opus). Target J1a: C/S of the area term under many ways to cut the short waves.

Part 1  Spin 0 and a naive fermion on a lattice, exactly (corner transfer matrix), against brute force.
Part 2  One dial: the spacing across the edge over the spacing along it. The long waves do not know it.
Part 3  A brick wall, solved exactly, with two kinds of wall, and counted by volume.
Part 4  Two local lattices for the same free fermion with spin (Wilson).
Part 5  Heavy pairs across the edge: any ratio, with the same long waves.

Run:  python -B -X utf8 -W error s12_t001_area_regulators.py
"""
import sys

import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.special import ellipk, ellipkm1

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def bose(e):
    m = 1 / np.expm1(e)
    return (e * m - np.log1p(-np.exp(-e))).sum(-1), (e * e * m * (m + 1)).sum(-1)


def fermi(e):
    q = 1 / (np.exp(e) + 1)
    return (e * q + np.log1p(np.exp(-e))).sum(-1), (e * e * q * (1 - q)).sum(-1)


def exact(m2, kind):
    """Half of an endless chain with mass^2 m2 in units of its spacing. Levels of K from the corner transfer matrix."""
    m2 = np.asarray(m2, float)
    d = m2 / 2 if kind == "b" else 2 * m2                                           # k + 1/k = 2 + 2d
    less = np.sqrt(d * (2 + d)) - d                                                # 1 - k, without loss near k = 1
    rest = less * (2 - less)                                                       # 1 - k^2
    gap = np.pi * ellipk(np.minimum(rest, 1 - 1e-16)) / ellipkm1(rest)
    j = np.arange(int(45 / gap.min()) + 3)                                         # what is left out is below e^-45
    if kind == "b":
        return bose(np.minimum((2 * j + 1) * gap[..., None], 600))
    return fermi(np.minimum(np.abs(np.concatenate([2 * j - .5, -2 * j - 2.5])) * gap[..., None], 600))


print("--- 1. Exact levels against brute force")
L = 300


def brute_b(m2):
    v = np.diag(np.full(L, 2 + m2)) - np.diag(np.ones(L - 1), 1) - np.diag(np.ones(L - 1), -1)
    w, u = np.linalg.eigh(v)
    x, p = (u / np.sqrt(w)) @ u.T / 2, (u * np.sqrt(w)) @ u.T / 2
    nu = np.sqrt(np.maximum(np.linalg.eigvals(x[:L // 2, :L // 2] @ p[:L // 2, :L // 2]).real, .25))
    nu = nu[nu > .5 + 1e-9]
    return bose(np.log((nu + .5) / (nu - .5)))


def brute_f(m):
    hop = np.diag(np.ones(L - 1), 1) / 2
    w, u = np.linalg.eigh(np.diag(m * (-1.) ** np.arange(L)) + hop + hop.T)
    u = u[:L // 2, w < 0]
    q = np.clip(np.linalg.eigvalsh(u @ u.T), 1e-14, 1 - 1e-14)
    return fermi(np.abs(np.log((1 - q) / q)))


off = max(abs(np.subtract(exact(m2, "b"), brute_b(m2))).max() for m2 in (.03, .3, 2.))
off = max(off, max(abs(np.subtract(exact(m * m, "f"), brute_f(m))).max() for m in (.1, .4, 1.5)))
check("Levels (2j+1) for spin 0 and (2j - 1/2) for the fermion, times pi K'/K, agree with brute force", off < 1e-6, f"off by {off:.0e}")

print("--- 2. One dial")


def lattice(dial, kind, N=300):
    k = (np.arange(N) + .5) * np.pi / N
    s = 4 * np.sin(k / 2) ** 2 if kind == "b" else np.sin(k) ** 2
    s, c = exact(dial ** 2 * np.add.outer(s, s), kind)
    return s.mean(), c.mean() / s.mean()


u = np.linspace(-12, 9, 3001)
s, c = exact(np.exp(2 * u), "b")
radial = (np.exp(2 * u) * c).sum() / (np.exp(2 * u) * s).sum()
dials = (1e-12, 1e-3, .1, .3, 1, 3, 10)
table = {k: [lattice(d, k)[1] for d in dials] for k in "bf"}
print("      spacing across / along:", dials)
print("      spin 0:   ", " ".join(f"{x:.3f}" for x in table["b"]), f" -> {radial:.3f} if only the direction across is cut")
print("      fermion:  ", " ".join(f"{x:.3f}" for x in table["f"]), " -> no upper end")
check("Cubic lattice: 4.21 for spin 0, 2.07 for the naive fermion", abs(table["b"][4] - 4.209) < 2e-3 and abs(table["f"][4] - 2.073) < 2e-3, f"entropy {lattice(1, 'b')[0]:.4f} per square: Srednicki's 0.30/(4 pi) = {.30 / 4 / np.pi:.4f}")
check("The ratio runs from 1 upward with the dial, though the long waves are the same", all(np.all(np.diff(x) > 0) for x in table.values()) and table["b"][0] < 1.1 and abs(table["f"][0] - 1) < 1e-6)
check("Cut only across: 5.02, as de Boer and others found with rings (about 5)", abs(radial - 5.02) < .01)
check("Grid is fine enough", all(abs(lattice(1, k)[1] - lattice(1, k, 150)[1]) < 1e-3 for k in "bf"))

print("--- 3. A brick wall at the distance eps from a flat edge")


def wall(kind, h, du=.05, top=7.):
    """-psi'' + e^(2y) psi = w^2 psi for y > ln x, x = (wave number along the edge) x eps. Sum over x dx."""
    S = C = 0.
    for x in np.exp(np.arange(-6, np.log(top) + du / 2, du)):
        y0, y1 = np.log(x), np.log(top + 14)
        N = int(np.ceil((y1 - y0) / h))
        g = (y1 - y0) / N
        y = y0 + g * (np.arange(1, N) if kind == "D" else np.arange(N) + .5)
        d = 2 / g ** 2 + np.exp(2 * y)
        d[0] -= (kind == "N") / g ** 2
        w2 = eigh_tridiagonal(d, np.full(len(y) - 1, -1 / g ** 2), select="v", select_range=(0., top ** 2), eigvals_only=True)
        if len(w2):
            s, c = bose(2 * np.pi * np.sqrt(w2))
            S, C = S + x * x * du * s, C + x * x * du * c
    return S / 2 / np.pi, C / S


walls = {k: wall(k, .01) for k in "DN"}
rough = {k: wall(k, .02) for k in "DN"}
print(f"      S x eps^2/A and C/S: field zero at the wall {walls['D'][0]:.2e}, {walls['D'][1]:.3f}; free at the wall {walls['N'][0]:.2e}, {walls['N'][1]:.3f}; by volume {1 / 360 / np.pi:.2e}, 3")
check("Even 'the' brick wall gives three ratios for spin 0: 3 by volume, 6.26 and 4.40 solved exactly", abs(walls["D"][1] - 6.258) < .01 and abs(walls["N"][1] - 4.402) < .01)
check("Step is fine enough", all(abs(walls[k][1] / rough[k][1] - 1) < 1e-3 for k in "DN"))

print("--- 4. Two local lattices with Wilson's term. The long waves are free massless fermions in both")
s0, sx, sy, sz = np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1.])
G, G0 = [np.kron(sx, x) for x in (sx, sy, sz)], np.kron(sz, s0)


def wilson(M, L, N):
    hop = G[0] / 2j - G0 / 2
    shift = np.diag(np.ones(L - 1), 1).astype(complex)
    shift[-1, 0] = -1                                                              # a ring, so two edges
    H0 = np.kron(shift, hop)
    H0 = H0 + H0.conj().T
    k = (np.arange(N) + .5) * np.pi / N
    S = C = 0.
    for i in range(N):
        on = np.array([G[1] * np.sin(k[i]) + G[2] * np.sin(k[j]) + G0 * (M + 3 - np.cos(k[i]) - np.cos(k[j])) for j in range(i, N)])
        w, u = np.linalg.eigh(H0 + np.array([np.kron(np.eye(L), o) for o in on]))
        u = u[:, :2 * L, :2 * L]
        q = np.clip(np.linalg.eigvalsh(u @ u.conj().transpose(0, 2, 1)), 1e-14, 1 - 1e-14)
        s, c = fermi(np.abs(np.log((1 - q) / q)))
        f = np.where(np.arange(i, N) == i, 1, 2)
        S, C = S + (f * s).sum() / 2, C + (f * c).sum() / 2
    return S / N ** 2, C / S


one, three = wilson(0, 20, 14), wilson(-2, 20, 14)
print(f"      one cone: S {one[0]:.4f}, C/S {one[1]:.3f}; three cones: S {three[0]:.4f} ({three[0] / 3:.4f} each), C/S {three[1]:.3f}")
check("Same fermion, two local lattices: 3.1 and 1.5", abs(one[1] - 3.1) < .05 and abs(three[1] - 1.5) < .05)
check("Neither the ring nor the grid matters", abs(wilson(0, 14, 10)[1] / one[1] - 1) < .02 and abs(wilson(-2, 14, 10)[1] / three[1] - 1) < .03)

print("--- 5. Heavy pairs")
S0, r0 = lattice(1, "b")
C0 = r0 * S0
pair = lambda e: tuple(float(x) for x in fermi(np.array([float(e)])))              # one heavy pair across the edge, odds 1 : e^-e
check("A pair with even odds has S = ln 2 and C = 0. A lopsided one has C/S as large as one likes", abs(pair(1e-9)[0] - np.log(2)) < 1e-9 and pair(1e-9)[1] < 1e-15 and pair(60)[1] / pair(60)[0] > 50)
hit = []
for goal in (.05, .21, .853, 1., 2., 3., 5., 20.):
    e = 1e-9 if goal < r0 else 4 * goal
    s, c = pair(e)
    amount = (goal * S0 - C0) / (c - goal * s)                                     # pairs per square
    hit.append(amount >= 0 and abs((C0 + amount * c) / (S0 + amount * s) - goal) < 1e-9)
check("With so and so many heavy pairs per square, spin 0 on the cubic lattice gets any ratio, and no long wave changes", all(hit), "0.05, 0.21, 0.853, 1, 2, 3, 5, 20")

print(f"\n{sum(results)}/{len(results)} passed")
sys.exit(0 if all(results) else 1)
