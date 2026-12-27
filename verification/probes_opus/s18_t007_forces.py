"""Sprint 18, turn 7 (Opus). F1 with forces: a spin ring that nobody can solve, up to 18 spins. Does 2 pi come out?

H = sum of h(j,j+1) + J2 h(j,j+2), h = S.S with Delta on the z part. Side = half the ring. K is exact, from the lowest state of H.
Straight shift: P = (energy - current)/2 with the same weight everywhere. Curved shift: weight u(x) = cos^2(pi x/N), see s18_t007_curved_shift.py.
Current of energy with weight u:  j_u = -i sum over pairs of terms (distance) u(middle) [h_a, h_b].  P = (H_u/v - j_u/v^2)/2, counted from its lowest level.
The speed v is not fitted to K: it is read off from the lowest wave on the same ring.
C = slow packet of S^z, sin^4 over the side, so that it is zero at both edges.  psi = D^(1/4) C W.  kap = -i <psi,[K,S] psi>/(s <psi, P S psi>), S = e^(-sP).

Run:  python -B -X utf8 -W error s18_t007_forces.py
"""
import sys

import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh, expm_multiply

pi = np.pi
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


class Chain:
    def __init__(self, N, Dz, J2):
        self.N, self.l = N, N // 2
        b = np.arange(2 ** N)
        cnt = sum((b >> j) & 1 for j in range(N))
        self.st = st = b[cnt == N // 2]
        self.D = len(st)
        self.sz = np.array([((st >> j) & 1) - .5 for j in range(N)])
        self.terms = []                                                   # (place on the ring, matrix). Place j = j + 1/2 from the cut
        for r, c in ((1, 1.), (2, J2)):
            if c:
                for j in range(N):
                    k = (j + r) % N
                    i = np.where(self.sz[j] != self.sz[k])[0]
                    to = np.searchsorted(st, st[i] ^ (1 << j) ^ (1 << k))
                    m = sp.csr_matrix((np.full(len(i), .5 * c), (to, i)), shape=(self.D,) * 2) + sp.diags(c * Dz * self.sz[j] * self.sz[k])
                    self.terms.append((j + (r + 1) / 2, m.tocsr(), {j, k}))
        self.H = sum(m for _, m, _ in self.terms).tocsr()
        v0 = np.ones(self.D) * np.where(sum(self.sz[0::2]) % 2 == 0, 1, -1)
        w, U = eigsh(self.H, k=8, which="SA", v0=v0)
        o = np.argsort(w)
        self.E, self.W = w[o], U[:, o[0]]
        sh = np.searchsorted(st, ((st << 1) & (2 ** N - 1)) | (st >> (N - 1)))
        t0 = self.W @ self.W[sh]
        z = self.sz.T @ np.exp(2j * pi * np.arange(N) / N) * self.W        # lowest wave of S^z: one step of momentum
        z /= np.linalg.norm(z)
        ov = [abs(np.vdot(U[:, o[a]], z)) ** 2 for a in range(8)]
        best = [a for a in range(8) if ov[a] > .1]
        self.v = (self.E[best[0]] - self.E[0]) * N / (2 * pi)
        lo, hi = st & (2 ** self.l - 1), st >> self.l
        self.K = np.zeros(self.D)
        self.blk = []
        cl = sum((lo >> j) & 1 for j in range(self.l))
        self.smin = 1
        for n in range(self.l + 1):
            i = np.where(cl == n)[0]
            a, ia = np.unique(lo[i], return_inverse=True)
            c, ic = np.unique(hi[i], return_inverse=True)
            X = np.zeros((len(a), len(c)))
            X[ia, ic] = self.W[i]
            u, r, vh = np.linalg.svd(X)
            self.smin = min(self.smin, r.min())
            self.blk.append((i, ia, ic, u, np.maximum(r, 1e-14), vh))

    def mod(self, vec, fun):
        """fun(k_side - k_other) on a vector, K = -log(weights)"""
        out = np.zeros_like(vec)
        for i, ia, ic, u, r, vh in self.blk:
            X = np.zeros((len(u), len(vh)), vec.dtype)
            X[ia, ic] = vec[i]
            k = -2 * np.log(r)
            out[i] = (u @ ((u.T @ X @ vh.T) * fun(k[:, None] - k[None, :])) @ vh)[ia, ic]
        return out

    def P(self, u):
        N, v = self.N, self.v
        Hu = sum(u(x) * m for x, m, _ in self.terms)
        ju = sp.csr_matrix((self.D,) * 2)
        for a, (x, m, A) in enumerate(self.terms):
            for y, n, B in self.terms:
                d = (y - x + N / 2) % N - N / 2
                if 0 < d <= 3 and A & B:
                    c = m @ n
                    ju = ju + d * u(x + d / 2) * (c - c.T)                # -i[h_a, h_b] = -i (c - c^T)
        P = (Hu / v - 1j * ju / v ** 2) / 2                               # sign: e^(isP) moves things into the side
        P = P.tocsr()
        w = eigsh(P, k=1, which="SA", v0=self.W.astype(complex), return_eigenvectors=False)[0]
        return P - w * sp.identity(self.D)


def ray(c):
    """the curved shift for a side of half the ring, and what the empty state has of it"""
    P = c.P(lambda x: np.cos(pi * x / c.N) ** 2)
    return P, (c.W @ (P @ c.W)).real


def kappa(c, P, s, f):
    psi = c.mod((f @ c.sz[:c.l]) * c.W, lambda k: np.exp(-k / 4)).astype(complex)
    psi /= np.linalg.norm(psi)
    Sp = expm_multiply(-s * P, psi)
    return np.vdot(c.mod(psi, lambda k: k), Sp).imag / (s * np.vdot(psi, P @ Sp).real) / pi


if __name__ == "__main__":
    print("--- 1. kap/2 pi from the curved shift. Free: Delta = 0, J2 = 0. With forces, not solvable: Delta = 0.5, J2 = 0.1")
    sizes = (8, 10, 12, 14, 16, 18)
    tab = {}
    for name, Dz, J2 in (("free", 0., 0.), ("forces", .5, .1)):
        for N in sizes:
            c = Chain(N, Dz, J2)
            P, pW = ray(c)
            x = 2 * pi * (np.arange(c.l) + .5) / N
            tab[name, N] = kappa(c, P, N / 8, np.sin(x) ** 4), kappa(c, P, N / 8, np.exp(-(x - pi / 2) ** 2 / (2 * (pi / 5) ** 2))), pW, c.D
            if N == 8:
                flat = kappa(c, c.P(lambda x: 1.), 1., np.sin(x) ** 4)
        print(f"     {name}, speed {c.v:.3f}: " + ", ".join(f"N = {N}: {tab[name, N][0]:.3f}" for N in sizes))
        print("       wider packet: " + ", ".join(f"{tab[name, N][1]:.3f}" for N in sizes) + "; <W, P W>: " + ", ".join(f"{tab[name, N][2]:.3f}" for N in sizes))
    er = {n: np.array([1 - tab[n, N][0] for N in sizes]) for n in ("free", "forces")}
    pw = {n: np.log(er[n][:-1] / er[n][1:]) / np.log(np.array(sizes[1:]) / sizes[:-1]) for n in er}
    check("With forces the error falls at every step, and never slower than 1/N", np.all(np.diff(er["forces"]) < 0) and pw["forces"].min() > 1, "powers " + ", ".join(f"{v:.2f}" for v in pw["forces"]) + f"; left at N = 18: {er['forces'][-1]:.3f}")
    check("It stays close to the free ring, and closer at every step", np.all(np.diff(er["forces"] - er["free"]) < 0) and er["forces"][-1] - er["free"][-1] < .04, "forces minus free: " + ", ".join(f"{v:+.3f}" for v in er["free"] - er["forces"]))
    check("The straight shift gives nothing in the middle of the side: there it carries both edges alike", abs(flat) < 1e-6, f"{flat:.1e} at N = 8")

    print("--- 2. A chain where it fails: Delta = -0.4, J2 = 0.1")
    bad = []
    for N in (8, 10, 12, 14, 16):
        c = Chain(N, -.4, .1)
        P, pW = ray(c)
        bad.append((kappa(c, P, N / 8, np.sin(2 * pi * (np.arange(c.l) + .5) / N) ** 4), pW))
    print(f"     speed {c.v:.3f}: kap/2 pi " + ", ".join(f"{a:.3f}" for a, _ in bad) + "; <W, P W> " + ", ".join(f"{b:.3f}" for _, b in bad))
    check("Here the shift that fits the slow waves has levels far below the empty state. Its floor is not at W, and 2 pi does not come out", bad[-1][1] > 20 * abs(tab["forces", 16][2]) and bad[-1][1] > bad[0][1] and bad[-1][0] < .5, f"<W, P W> = {bad[-1][1]:.3f} at N = 16, against {tab['forces', 16][2]:.4f}")

    print(f"\n{sum(results)}/{len(results)} checks passed")
    sys.exit(0 if all(results) else 1)
