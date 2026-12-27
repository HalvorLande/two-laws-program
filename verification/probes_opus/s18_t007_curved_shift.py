"""Sprint 18, turn 7 (Opus). F1: the room-size error of turn 1 belongs to the straight shift, not to the theorem.

Ring of N places, side = places 0 .. l-1. Free hopping, half filled, W = lowest state of H. K is exact, from the cut.
Straight shift:  P = sum over the ring of (energy - current)/2, the same weight everywhere. It carries the far edge along.
Curved shift:    the same with the weight u(x) = sin^2(pi(l-x)/N)/sin^2(pi l/N): 1 at the near edge, zero (twice) at the far edge.
By hand, with b(x) = the weight of K/2 pi on the ring:  b u' - b' u = -u.  So in the scaling limit [K, P] = 2 pi i P with no room-size error.

P is not diagonal together with H, so W is not its lowest state. All is Gaussian:
   <W c(g) e^(-sP) c+(h) W> = det(V+ m V) g+ [m - m V (V+ m V)^-1 V+ m] h,   m = e^(-sp), V = filled modes, done by a QR step.
kap = -i <psi,[K,S] psi>/(s <psi, P S psi>), P counted from its lowest level, psi = D^(1/4) c+(f) W.

Run:  python -B -X utf8 -W error s18_t007_curved_shift.py
"""
import sys

import numpy as np
from scipy.linalg import eigh_tridiagonal, solve_triangular

pi = np.pi
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


class Ring:
    def __init__(self, N, l):
        self.N, self.l = N, l
        j = np.arange(N)
        k = 2 * pi * (np.arange(N) + .5) / N
        F = np.exp(1j * np.outer(j, k)) / np.sqrt(N)
        self.V = F[:, np.cos(k) > 1e-12]                                  # H = -1/2 sum (c+c + h.c.), top speed 1
        i = np.arange(1, l)                                               # the modes of the cut from the matrix that commutes with it, exact to rounding
        n = min(l // 2, int(8 * np.log(N)) + 20)
        _, u = eigh_tridiagonal(np.zeros(l), np.sin(pi * i / N) * np.sin(pi * (l - i) / N), select="i", select_range=(l // 2 - n, l // 2 + n - 1))
        G = self.V[:l].conj().T @ u
        E = F[:l][:, np.cos(k) < -1e-12].conj().T @ u
        kk = np.log(np.sum(abs(E) ** 2, 0) / np.sum(abs(G) ** 2, 0))      # K of an added particle
        ok = abs(kk) < 40
        self.u, self.k = u[:, ok], kk[ok]
        self.v = (self.V[l:] @ G[:, ok]).real * 2 * np.cosh(self.k / 2)   # partner modes

    def P(self, weight, sign):
        """one-body matrix: sum of weight(x) (energy + sign * current)/2. Bond j sits at x = j + 1, place j at j + 1/2, counted from the near edge"""
        N = self.N
        p = np.zeros((N, N), complex)
        for j in range(N):
            a, b = j, (j + 1) % N
            t = -1. if b < a else 1.                                      # the ring closes with a sign
            w = weight(j + 1.)
            p[a, b] += -w * t / 4
            p[b, a] += -w * t / 4
            b2 = (j + 2) % N                                              # current of energy: (i/4)(c+_j c_(j+2) - h.c.), around place j + 1
            t2 = -1. if b2 < a else 1.
            w2 = weight(j + 1.5)
            p[a, b2] += sign * 1j * w2 * t2 / 8
            p[b2, a] += -sign * 1j * w2 * t2 / 8
        return p

    def psi(self, x0, wd):
        """psi = c+(g) W, a slow packet at x0, width wd in the flow of K. Returns g, K g and h, where J psi = c(h) W"""
        x = np.arange(self.l) + .5
        y = np.log(np.sin(pi * x / self.N) / np.sin(pi * (self.l - x) / self.N) / np.sin(pi * x0 / self.N) * np.sin(pi * (self.l - x0) / self.N))
        f = np.exp(-y ** 2 / (2 * wd ** 2) - 1j * pi / 2 * x) / np.sqrt(x)   # e^(isP) moves it into the side
        a = self.u.T @ f * np.exp(-self.k ** 2 / 50)
        g, kg, h = np.zeros((3, self.N), complex)
        g[:self.l], kg[:self.l], h[self.l:] = self.u @ a, self.u @ (self.k * a), self.v @ a
        n = np.linalg.norm(g - self.V @ (self.V.conj().T @ g))
        return g / n, kg / n, h / n


class Shift:
    """e^(-s(P - lowest level)) between states with one thing added to W or taken away. Half of the exponential goes to each side"""

    def __init__(self, R, p):
        self.V, (self.e, U) = R.V, np.linalg.eigh(p)                      # rising levels: largest factors first, as the triangular step wants
        self.B, self.U = U.conj().T @ R.V, U
        self.E0 = self.e[self.e < 0].sum()

    def at(self, s):
        self.h = np.exp(-s * self.e / 2)
        self.Q, self.R = np.linalg.qr(self.h[:, None] * self.B)
        self.f = np.exp(2 * np.sum(np.log(abs(np.diag(self.R)))) + s * self.E0)
        return self

    def add(self, g, h):
        g, h = (self.h * (self.U.conj().T @ (v - self.V @ (self.V.conj().T @ v))) for v in (g, h))
        return self.f * (g.conj() @ h - (self.Q.conj().T @ g).conj() @ (self.Q.conj().T @ h))

    def take(self, h):
        return self.f * np.linalg.norm(solve_triangular(self.R, self.V.conj().T @ h, trans="C")) ** 2


def kappa(R, p, s, x0):
    g, kg, _ = R.psi(x0, .5)
    S = Shift(R, p)
    c = 2 * S.at(s).add(kg, g).imag                                       # -i(<K psi, S psi> - <psi, S K psi>)
    f, d = lambda t: S.at(t).add(g, g).real, .02 * s                      # slope at s, five points
    slope = (f(s - 2 * d) - 8 * f(s - d) + 8 * f(s + d) - f(s + 2 * d)) / (12 * d)
    return c / (-s * slope) / (2 * pi), -s * slope, S.at(s).f


def curved(N, l):
    return lambda x: np.sin(pi * (l - x) / N) ** 2 / np.sin(pi * l / N) ** 2


straight = lambda x: 1.

print("--- 1. Side = half the ring")
tab = {}
for N in (64, 128, 256, 512):
    R = Ring(N, N // 2)
    u = curved(N, N // 2)
    for part in (8, 5):
        x0, sh = N / part, N / part / 4
        a, b = kappa(R, R.P(straight, -1), sh, x0), kappa(R, R.P(u, -1), sh, x0)
        tab[N, part] = a[0], b[0]
        print(f"     N = {N}, packet at N/{part}: kap/2 pi straight {a[0]:.4f}, curved {b[0]:.5f}, signal {b[1]:.3f}, <W, S W> curved {b[2]:.4f}")
fl = [tab[512, p][0] for p in (8, 5)]
check("Straight shift: at a fixed share of the room the error stays, however fine the lattice", all(abs(tab[512, p][0] - tab[256, p][0]) < .01 for p in (8, 5)) and max(fl) < .75, f"{fl[0]:.3f} at N/8, {fl[1]:.3f} at N/5")
pw = [np.log2((1 - tab[256, p][1]) / (1 - tab[512, p][1])) for p in (8, 5)]
check("Curved shift: the error at a fixed share goes to zero as (spacing/distance)^2, that is as 1/log^2 D", max(abs(np.array(pw) - 2)) < .25 and max(abs(1 - tab[512, p][1]) for p in (8, 5)) < 2e-3, f"powers {pw[0]:.2f}, {pw[1]:.2f}; left at N = 512: {1 - tab[512, 8][1]:.1e}, {1 - tab[512, 5][1]:.1e}")

print("--- 2. Side = a quarter. No mirror takes it to the rest")
rows = []
for N in (64, 128, 256, 512):
    l = N // 4
    R = Ring(N, l)
    x0, sh = N / 16, N / 64
    k = kappa(R, R.P(curved(N, l), -1), sh, x0)[0]
    g, _, h = R.psi(x0, .5)
    d = []
    for w in (straight, curved(N, l)):
        S = Shift(R, R.P(w, 1) + R.P(w, -1))                              # both directions: the energy, with this weight
        S.at(sh)
        d.append(S.add(g, g).real - S.take(h))
    rows.append((k, *d))
    print(f"     N = {N}, packet at N/16: kap/2 pi curved {k:.5f}; <e^(-sH)> particle minus image: straight {d[0]:+.4f}, curved {d[1]:+.5f}")
rows = np.array(rows)
pq = np.log2((1 - rows[-2, 0]) / (1 - rows[-1, 0]))
check("Curved shift gives 2 pi there too, with the same power", abs(1 - rows[-1, 0]) < .01 and abs(pq - 2) < .25, f"power {pq:.2f}, left {1 - rows[-1, 0]:.1e} at 32 places from the cut")
check("W8 of turn 4 is the same thing: with the curved energy the particle and its image match, at a fixed share of the room", abs(rows[-1, 2]) < .02 * abs(rows[-1, 1]) and np.all(np.diff(abs(rows[:, 2])) < 0) and abs(rows[-1, 1]) > .9 * abs(rows[-2, 1]), f"straight stays at {rows[-1, 1]:+.4f}, curved falls {', '.join(f'{v:+.1e}' for v in rows[:, 2])}")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
