"""Sprint 18, turn 4 (Opus). F3a: the mirror image of a particle has the opposite charge and, up to the leak, the same energy.

Any finite room. One cut, W with full support, Dl, J. P1, P2 >= 0 commuting (light-ray energies, H = P1 + P2). C in the side.
phi = C' W (any), anti = J phi. Write phi = Dl^(1/4) C W. V(x) = exp(is (x P1 - P2/x)): a shift INTO the side, boosted by x.
Leak e(x) = F - G as in turn 1, with V(x) for the shift and t = log(x)/2 pi.

Identity   <phi, e^(-sH) phi> - <anti, e^(-sH) anti> = (2/pi) Int_0^inf Re e(x) / (1 + x^2) dx,   for every s > 0
           (the same with P1 alone). No scaling law, no geometry of J, no reach.
Charge     Q = Q_side + Q_other, Q W = 0:  Q anti = -q anti, exactly.

Part 1  Random rooms.   Part 2  An uneven chain with forces.   Part 3  A free ring cut unevenly: rates, and where the image sits.
Part 4  The sign in s18_t001_two_pi_on_a_ring.py, part 5.

Run:  python -B -X utf8 -W error s18_t004_antiparticle.py [seed]
"""
import sys

import numpy as np
from scipy.linalg import eigh_tridiagonal

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
pi = np.pi
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


xg, wg = np.polynomial.legendre.leggauss(16)


def grid(X):
    ed = np.concatenate([np.linspace(1, 30, 200), np.geomspace(30, X, 900)[1:]])
    h = (ed[1:] - ed[:-1])[:, None] / 2
    x, w = ((ed[:-1] + ed[1:])[:, None] / 2 + h * xg).ravel(), (h * wg).ravel()
    return np.concatenate([1 / x[::-1], x]), np.concatenate([(w / x ** 2)[::-1], w])


X, WX = grid(600.)


class Room:
    """vectors are matrices side x other, W = diag(r) in the Schmidt basis. C given in that basis"""

    def __init__(self, r, C, U, p1, p2, s):
        self.r, self.C, self.U, self.p1, self.p2, self.s = r, C, U, p1, p2, s
        self.lD = 2 * np.subtract.outer(np.log(r), np.log(r)).ravel()
        Cd = C.conj().T
        self.v = dict(A=C * r, As=Cd * r, Ap=r[:, None] * Cd, Aps=r[:, None] * C)
        self.phi = np.sqrt(r)[:, None] * C * np.sqrt(r)
        self.anti = self.phi.conj().T

    def ex(self, v, s):
        c = abs(v.ravel() @ self.U.conj()) ** 2
        return c @ np.exp(-s * (self.p1 + self.p2))

    def leak(self, x):
        out = []
        for i in range(0, len(x), 4000):
            y = x[i:i + 4000]
            f = lambda n: (np.exp(-1j * np.outer(np.log(y) / (2 * pi), self.lD)) * self.v[n].ravel()) @ self.U.conj()
            ph = np.exp(1j * self.s * (np.outer(y, self.p1) - np.outer(1 / y, self.p2)))
            out.append(np.sum(f("Aps").conj() * f("A") * ph, 1) - np.sum(f("As").conj() * f("Ap") * ph.conj(), 1))
        return np.concatenate(out)

    def sides(self):
        e = self.leak(X)
        return self.ex(self.phi, self.s) - self.ex(self.anti, self.s), 2 / pi * np.sum(WX * e.real / (1 + X ** 2)), abs(e).max()


print("--- 1. Random rooms with a charge")
miss, size, chg = [], [], []
for d, one_ray in ((2, False), (3, False), (4, False), (3, True)):
    q = rng.integers(-1, 2, d) if d > 2 else np.array([0, 1])
    q = np.sort(q)
    q[-1] = q[0] + 1
    r = rng.dirichlet(np.ones(d)) + .05
    r = np.sqrt(r / r.sum())
    Q = np.subtract.outer(q, q).ravel()                                  # other side carries -q, so Q W = 0
    U = np.zeros((d * d, d * d), complex)
    for c in np.unique(Q):
        i = np.where(Q == c)[0]
        U[np.ix_(i, i)] = np.linalg.qr(rng.normal(size=(len(i),) * 2) + 1j * rng.normal(size=(len(i),) * 2))[0]
    C = (rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))) * (np.subtract.outer(q, q) == 1)
    R = Room(r, C / np.linalg.norm(C, 2), U, rng.uniform(0, 2, d * d), rng.uniform(0, 2, d * d) * (not one_ray), rng.uniform(.5, 1.5))
    a, b, m = R.sides()
    miss.append(abs(a - b))
    size.append(abs(a))
    chg.append((np.linalg.norm((Q - 1) * R.phi.ravel()), np.linalg.norm((Q + 1) * R.anti.ravel())))
check("Identity, with both light rays and with one", max(miss) < 4 / pi * 2 / X[-1] and max(miss) < .05 * max(size), f"largest miss {max(miss):.0e}, largest difference {max(size):.2f}")
check("phi has charge 1 and its image has charge -1, exactly", np.max(chg) < 1e-13)

print("--- 2. An uneven chain with forces: 8 spins, couplings and fields differ from place to place, charge = spin")
n, D = 8, 256
bits = (np.arange(D)[:, None] >> np.arange(n - 1, -1, -1)) & 1
sz = bits - .5
H = np.zeros((D, D))
jx, jz, hz = 1 + .3 * rng.uniform(-1, 1, n - 1), .6 + .3 * rng.uniform(-1, 1, n - 1), .2 * rng.uniform(-1, 1, n)
H[np.arange(D), np.arange(D)] = (sz[:, :-1] * sz[:, 1:]) @ jz + sz @ hz
for j in range(n - 1):
    i = np.where(bits[:, j] != bits[:, j + 1])[0]
    H[i, i ^ (3 << (n - 2 - j))] -= jx[j] / 2
E, V = np.linalg.eigh(H)
E -= E[0]
u, r, vh = np.linalg.svd(V[:, 0].reshape(16, 16))
Us = np.einsum("ai,ijn,bj->abn", u.conj().T, V.reshape(16, 16, D), vh.conj()).reshape(D, D)   # levels in the Schmidt basis
Sp = np.zeros((16, 16))
a = np.arange(16)
Sp[a[(a >> 1) & 1 == 0] | 2, a[(a >> 1) & 1 == 0]] = 1                    # raises the third spin, next to last on the side
C0 = u.conj().T @ Sp @ u
damp = np.exp(-np.subtract.outer(np.log(r), np.log(r)) ** 2 / 8)          # drops the dearest parts, stays in the side
rows = []
for s in (.5, 1., 2.):
    R = Room(r, C0 * damp / np.linalg.norm(C0 * damp, 2), Us, E, 0 * E, s)
    a, b, m = R.sides()
    rows.append((a, b, R.ex(R.phi, s)))
    print(f"     s = {s}: particle {rows[-1][2]:.5f}, image {rows[-1][2] - a:.5f}, difference {a:+.5f}, from the leak {b:+.5f}")
check("Identity on a chain with forces and no symmetry between the sides", r.min() > 1e-9 and max(abs(a - b) for a, b, _ in rows) < 8 / pi / X[-1] and all(abs(a - b) < .05 * abs(a) for a, b, _ in rows), f"smallest Schmidt weight {r.min():.0e}, largest miss {max(abs(a - b) for a, b, _ in rows):.0e}")

print("--- 3. A free ring (hopping, half filled), side = a quarter. No mirror takes the side to the rest")


class Ring:
    def __init__(self, N, l, kmax=44):
        i = np.arange(1, l)
        m = min(l // 2, int(8 * np.log(N)) + 20)
        _, V = eigh_tridiagonal(np.zeros(l), np.sin(pi * i / N) * np.sin(pi * (l - i) / N), select="i", select_range=(l // 2 - m, l // 2 + m - 1))
        self.N, self.l, self.k = N, l, 2 * pi * (np.arange(N) + .5) / N
        self.tw = np.exp(-1j * pi * np.arange(N) / N)
        self.occ = np.cos(self.k) > 0
        W = (np.fft.fft(np.concatenate([V, np.zeros((N - l, V.shape[1]))]) * self.tw[:, None], axis=0) / np.sqrt(N)).T
        lo, hi = np.sum(abs(W[:, self.occ]) ** 2, 1), np.sum(abs(W[:, ~self.occ]) ** 2, 1)
        kk = np.log(hi / lo)
        keep = abs(kk) < kmax
        self.V, self.kk, self.W = V[:, keep], kk[keep], W[keep]
        self.p1, self.p2 = -np.cos(self.k) * (1 - np.sin(self.k)) / 2, -np.cos(self.k) * (1 + np.sin(self.k)) / 2

    def packet(self, x0, sy=.35, damp=5.):
        x = np.arange(self.l) + .5
        y = np.log(np.sin(pi * x / self.N) / np.sin(pi * (self.l - x) / self.N) / np.sin(pi * x0 / self.N) * np.sin(pi * (self.l - x0) / self.N))
        u = np.exp(-y ** 2 / (2 * sy ** 2)) * np.cos(pi * x / 2 + .3) / np.sqrt(x)
        g = self.V.T @ u * np.exp(-self.kk ** 2 / (2 * damp ** 2))
        psi = np.where(self.occ, 0, g @ self.W)
        return g / np.linalg.norm(psi)

    def pair(self, g, s):
        a, b = abs(np.where(self.occ, 0, g @ self.W)) ** 2, abs(np.where(self.occ, (g * np.exp(self.kk / 2)) @ self.W, 0)) ** 2
        h = abs(np.cos(self.k))
        return a @ np.exp(-s * h), b @ np.exp(-s * h), a @ h, b @ h, a.sum(), b.sum()

    def leak(self, g, s, x):
        f = np.exp(self.kk / 4) * g
        ft = np.exp(1j * np.outer(np.log(x) / (2 * pi), self.kk)) * f
        mir = np.where(self.occ, -((ft * np.exp(self.kk / 2)) @ self.W), (ft * np.exp(-self.kk / 2)) @ self.W)
        return np.sum(mir.conj() * (ft @ self.W) * np.exp(1j * s * (np.outer(x, self.p1) - np.outer(1 / x, self.p2))), 1)

    def image(self, g):
        """the packet on the side and its image on the rest, as weights over places"""
        c = g * 1.
        full = np.where(self.occ, -((c * np.exp(self.kk / 2)) @ self.W), (c * np.exp(-self.kk / 2)) @ self.W)
        return abs(self.V @ c) ** 2, abs(np.fft.ifft(full) * np.sqrt(self.N) / self.tw) ** 2


R = Ring(512, 128)
g = R.packet(12)
a = R.pair(g, 1.)
s = 1 / a[2]
a = R.pair(g, s)
x = np.concatenate([1 / np.linspace(40, 1, 1500)[:-1], np.linspace(1, 40, 1500)])
e = R.leak(g, s, x)
I = 2 / pi * np.trapezoid(e.real / (1 + x ** 2), x)
print(f"     512 places, packet at 12: <e^(-sH)> particle {a[0]:.5f}, image {a[1]:.5f}, difference {a[0] - a[1]:+.5f}, from the leak {I:+.5f}")
check("Identity on the uneven ring. Both have length 1", abs(a[0] - a[1] - I) < 4e-3 and abs(a[4] - 1) < 1e-9 and abs(a[5] - 1) < 1e-6)
tab = []
for N, x0 in ((2048, 8), (2048, 16), (2048, 32), (2048, 64), (1024, 16), (4096, 16), (4096, 64)):
    R = Ring(N, N // 4)
    g = R.packet(x0)
    a = R.pair(g, 1.)
    pa, pb = R.image(g)
    mir = pb[::-1][:N // 2]
    pa = np.pad(pa, (0, N // 2 - len(pa)))
    tab.append((N, x0, 1 - a[3] / a[2], .5 * np.sum(abs(pa / pa.sum() - mir / pb.sum()))))
    print(f"     {N} places, packet at {x0:3d}: image has {100 * tab[-1][2]:+.2f} % less energy, its place is off the mirror place by {100 * tab[-1][3]:.2f} % of its weight")
T = {(N, x0): (a, b) for N, x0, a, b in tab}
pw = np.log(T[2048, 64][0] / T[2048, 32][0]) / np.log(2)
check("The energy differs by a fixed multiple of (distance to the cut)/(room): it depends on the share alone", abs(T[4096, 64][0] / T[2048, 32][0] - 1) < .05 and .85 < pw < 1.3, f"power {pw:.2f}; at share 1/64: {T[1024, 16][0]:.4f}, {T[2048, 32][0]:.4f}, {T[4096, 64][0]:.4f}")
check("So a larger lattice at the same shares does NOT cure it. A room that grows around a fixed packet does", T[4096, 16][0] < T[2048, 16][0] < T[1024, 16][0], ", ".join(f"{T[N, 16][0]:.4f}" for N in (1024, 2048, 4096)))
check("The image sits at the mirror place up to the same small share", T[4096, 16][1] < T[2048, 16][1] < T[1024, 16][1] < .1, ", ".join(f"{T[N, 16][1]:.4f}" for N in (1024, 2048, 4096)))

print("--- 4. The sign in the massive case of turn 1")


def massive(N, m, x0, ray, damp=3., sy=.5):
    k = 2 * pi * (np.arange(N) + .5) / N
    e, h = np.hypot(np.sin(k), m), N // 2
    nx, nz = np.sin(k) / e, m / e
    D = np.exp(1j * np.outer(np.arange(-h + 1, h), k)) / N
    i = np.subtract.outer(np.arange(h), np.arange(h)) + h - 1
    Ax, Az = (D @ nx)[i], (D @ nz)[i]
    lam, V = np.linalg.eigh(.5 * (np.eye(N) - np.block([[Az, Ax], [Ax, -Az]])))
    keep = (lam > 1e-13) & (lam < 1 - 1e-13)
    kk, V, tw = np.log((1 - lam[keep]) / lam[keep]), V[:, keep], np.exp(-1j * pi * np.arange(N) / N)

    def up(c):
        a = np.zeros((2, N), complex)
        a[:, :h] = (V @ c).reshape(2, -1)
        a = np.fft.fft(a * tw, axis=1) / np.sqrt(N)
        return .5 * np.array([(1 + nz) * a[0] + nx * a[1], nx * a[0] + (1 - nz) * a[1]])
    x = np.arange(h) + .5
    u = np.exp(-np.log(x / x0) ** 2 / (2 * sy ** 2)) / np.sqrt(x)
    g = V.conj().T @ np.concatenate([u, ray * u]) * np.exp(-kk ** 2 / (2 * damp ** 2))
    psi, Kp, P = up(g), up(kk * g), (e + ray * np.sin(k)) / 2
    q = np.sum(abs(psi) ** 2, 0)
    s = q.sum() / (q @ P)
    pl = (np.arange(N) + h) % N - h
    d = [np.sum(abs(np.fft.ifft(psi * np.exp(1j * b * P), axis=1)) ** 2, 0) for b in (0, 6)]
    S = np.exp(-s * P)
    return 2 * np.imag(np.sum(Kp.conj() * S * psi)) / (s * (q @ (P * S))) / (2 * pi), (d[1] - d[0]) @ pl / d[0].sum()


o, i = massive(512, 8 / 512, 16, 1), massive(512, 8 / 512, 16, -1)
check("K was right. The ray was the other one: with K untouched, the ray that moves out of the side gives -2 pi, the ray that moves in gives +2 pi", o[0] < -.99 and i[0] > .99 and o[1] < -4 and i[1] > 4, f"out: {o[0]:.4f}, moved {o[1]:+.1f} places; in: {i[0]:+.4f}, moved {i[1]:+.1f}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
