"""Sprint 18, turn 1 (Opus). F1 on a lattice: the finite statement of s18_t001_two_pi_theorem.py, all premises measured, no kappa fitted.

FREE fermions in 1+1 dimensions only. Ring of N places, D = 2^N. Side = half the ring.
Massless: half-filled hopping. P = (energy -+ energy flow)/2 is exactly >= 0 and exactly kills the empty state.
The side has a matrix that commutes with its modular one and has three diagonals. So only the ~100 modes that count are computed.
Massive:  h = sin k sx + m sz (no Wilson term), P = (|h| +- sin k)/2 >= 0.

Run:  python -B -X utf8 -W error s18_t001_two_pi_on_a_ring.py
"""
import sys

import numpy as np
from scipy.linalg import eigh_tridiagonal

pi = np.pi
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


class Ring:
    def __init__(self, N, kmax=62):
        l = N // 2
        m = min(l // 2, int(8 * np.log(N)) + 20)
        _, V = eigh_tridiagonal(np.zeros(l), .5 * np.sin(2 * pi * np.arange(1, l) / N), select="i", select_range=(l // 2 - m, l // 2 + m - 1))
        self.N, self.l, self.k = N, l, 2 * pi * (np.arange(N) + .5) / N
        self.occ = np.cos(self.k) > 0
        pad = np.concatenate([V, np.zeros((N - l, V.shape[1]))]) * np.exp(-1j * pi * np.arange(N) / N)[:, None]
        W = np.fft.fft(pad, axis=0).T / np.sqrt(N)
        lo, hi = np.sum(abs(W[:, self.occ]) ** 2, 1), np.sum(abs(W[:, ~self.occ]) ** 2, 1)
        kk = np.log(hi / lo)                                             # both shares come as sums of squares, so 1e-27 is still exact
        keep = abs(kk) < kmax
        self.V, self.kk, self.W, self.lo, self.hi = V[:, keep], kk[keep], W[keep], lo[keep], hi[keep]

    def packet(self, x0, sy=.5, damp=4., chir=-1):
        x = np.arange(self.l) + .5
        y = np.log(np.tan(pi * x / self.N)) - np.log(np.tan(pi * x0 / self.N))
        u = np.exp(-y ** 2 / (2 * sy ** 2) + .5j * chir * pi * x) / np.sqrt(np.sin(2 * pi * x / self.N))
        return self.V.T @ u * np.exp(-self.kk ** 2 / (2 * damp ** 2))     # psi = Dl^(1/4) c+(f) W with f = e^(k/4) g

    def kappa(self, g, chir=-1, sE=1.):
        psi, Kpsi = np.where(self.occ, 0, g @ self.W), np.where(self.occ, 0, (self.kk * g) @ self.W)
        self.eps = -np.cos(self.k) * (1 + chir * np.sin(self.k)) / 2
        q = abs(psi) ** 2
        n2, e = q.sum(), np.where(self.occ, 0, self.eps)
        p = q @ e / n2
        s = sE / p
        S = np.exp(-s * e)
        sig = s * (q @ (e * S)) / n2
        M2 = np.sum(abs(np.exp(self.kk / 4) * g) ** 2) / n2
        return dict(kap=2 * np.imag(np.vdot(Kpsi, S * psi)) / n2 / sig, p=p, s=s, sig=sig, M2=M2, L=(q @ S) / n2, n2=n2)

    def leak(self, g, o, xs):
        f = np.exp(self.kk / 4) * g
        out = np.empty(len(xs), complex)
        for i in range(0, len(xs), 200):
            ft = np.exp(1j * np.outer(np.log(xs[i:i + 200]) / (2 * pi), self.kk)) * f
            mir = np.where(self.occ, -((ft * np.exp(self.kk / 2)) @ self.W), (ft * np.exp(-self.kk / 2)) @ self.W)   # mirror image, on the other side
            out[i:i + 200] = np.sum(mir.conj() * (ft @ self.W) * np.exp(1j * np.outer(xs[i:i + 200] * o["s"], self.eps)), axis=1)
        return out / o["n2"]


rel = lambda o: o["kap"] / (2 * pi) - 1
print("--- 1. Which premises hold on the ring")
R = Ring(512)
eps = -np.cos(R.k) * (1 - np.sin(R.k)) / 2
check("P >= 0 and P W = 0 exactly: waves above the empty state cost >= 0, holes too", np.min(eps[~R.occ]) >= -1e-15 and np.max(eps[R.occ]) <= 1e-15)
check("No odds are zero or one on the side (modes kept)", R.lo.min() > 0 and R.hi.min() > 0, f"smallest share {min(R.lo.min(), R.hi.min()):.0e}")
G = R.V.T @ R.V
check("The modes are orthonormal and their shares add to one", np.allclose(G, np.eye(len(R.kk)), atol=1e-9) and np.allclose(R.lo + R.hi, 1))

print("--- 2. The identity, and where the leak sits. x = shift in units of s, packet 32 places from the cut")
R = Ring(1024)
g = R.packet(32)
o = R.kappa(g)
t = np.linspace(-3, 0, 241)
x1, x2 = np.exp(2 * pi * t), np.linspace(1, 50, 1501)
e1, e2 = R.leak(g, o, x1), R.leak(g, o, x2)
ker = lambda e, x: 2 * (e.real * (x ** 2 - 1) - 2 * x * e.imag) / (x ** 2 + 1) ** 2
fl = lambda e, x: -(x * e.real - e.imag) / (x * (x ** 2 + 1)) / pi
I = np.trapezoid(ker(e1, x1) * 2 * pi * x1, t) + np.trapezoid(ker(e2, x2), x2)
F = np.trapezoid(fl(e1, x1) * 2 * pi * x1, t) + np.trapezoid(fl(e2, x2), x2)
check("Identity on the ring: kappa read off directly against the integral of the leak", abs(o["kap"] - 2 * pi - I / o["sig"]) < 5e-3, f"{o['kap'] - 2 * pi:.4f} against {I / o['sig']:.4f}")
check("The floor on the ring: 1 - L against the integral of the leak", abs(1 - o["L"] - F) < 1e-3, f"{1 - o['L']:.4f} against {F:.4f}")
print("     packet sits at place " + "".join(f"{32 * np.exp(2 * pi * v):9.2f}" for v in (-1.2, -1, -.8, -.6, -.4, -.2, 0)))
print("     leak                 " + "".join(f"{abs(e1[np.argmin(abs(t - v))]):9.4f}" for v in (-1.2, -1, -.8, -.6, -.4, -.2, 0)))
print("     shift / ring         " + "".join(f"{v * o['s'] / 1024:9.2f}" for v in (2, 4, 8, 16, 32)))
print("     leak                 " + "".join(f"{abs(e2[np.argmin(abs(x2 - v))]):9.4f}" for v in (2, 4, 8, 16, 32)))
pk = 32 * np.exp(2 * pi * t[np.argmax(abs(e1))])
check("The leak is of order one at two moments only: when the packet is one place from the cut, and when the shift is as long as the ring", .2 < pk < 4 and abs(e1).max() > .3 and abs(e2[x2 * o["s"] > 512]).max() > 1 and abs(e2[x2 * o["s"] < 80]).max() < .05, f"peak at place {pk:.1f}")

print("--- 3. How the error falls (massless). kappa/2 pi - 1")
rings = {N: Ring(N) for N in (512, 2048, 8192, 16384)}
uv = [rel(rings[16384].kappa(rings[16384].packet(x))) for x in (8, 16, 32)]
ir = [rel(rings[16384].kappa(rings[16384].packet(16384 / q))) for q in (128, 64, 32)]
print("     16384 places. Packet at place 8, 16, 32: " + ", ".join(f"{v:.2e}" for v in uv) + ".   At 1/128, 1/64, 1/32 of the ring: " + ", ".join(f"{v:.2e}" for v in ir))
far = abs(ir[0]) * 128 ** 2                                               # coefficient of the far end, from the packet at 1/128 alone
uv0 = np.abs(uv) - far * (np.array([8, 16, 32]) / 16384) ** 2             # it is already a third of the error at place 32
a, b = -np.diff(np.log(uv0)) / np.log(2), np.diff(np.log(np.abs(ir))) / np.log(2)
check("Far end: error ~ (x/ring)^2. Lattice end, with the far end taken out: error ~ (spacing/x)^2", np.all(abs(a - 2) < .35) and np.all(abs(b - 2) < .2), "powers " + ", ".join(f"{v:.2f}" for v in (*b, *a)) + f"; far end {far:.0f} (x/ring)^2")
best = [rel(rings[N].kappa(rings[N].packet(.32 * np.sqrt(N)))) for N in rings]
print("     best place 0.32 sqrt(N):  " + ",  ".join(f"N = {N}: {v:.2e} (x N = {v * N:.1f})" for N, v in zip(rings, best)))
sl = np.polyfit(np.log(list(rings)[1:]), np.log(np.abs(best[1:])), 1)[0]
check("At the best place the error falls as 1/N, and N = log2 D. So the rate is 1/log D, not a power of D", abs(sl + 1) < .1 and abs(best[-1]) < 2e-3, f"power {sl:.2f}")
en = [(q, rel(rings[8192].kappa(rings[8192].packet(64), sE=q))) for q in (.25, 1, 4)]
nm = [(q, rings[8192].kappa(rings[8192].packet(64, damp=q))) for q in (2, 3, 4, 6)]
print("     energy: s p = " + ", ".join(f"{q}: {v:.1e}" for q, v in en) + ".   Price |C|^2/|psi|^2: " + ", ".join(f"{v['M2']:.1f}: {rel(v):.1e}" for q, v in nm))
check("It does depend on both: a longer shift (lower energy scale) feels the size of the ring, and a cheap, blunt state feels the cut", abs(en[0][1]) < abs(en[1][1]) < abs(en[2][1]) and all(abs(rel(nm[i + 1][1])) < abs(rel(nm[i][1])) for i in range(3)))

print("--- 4. The bound, with nothing but the leak")
x1, x2 = np.exp(2 * pi * np.linspace(-2.5, 0, 200)), np.concatenate([np.linspace(1, 20, 400), np.linspace(20, 100, 800)[1:]])
bounds = []
for N, x0 in ((512, 16), (2048, 32), (8192, 64)):
    R = rings[N]
    g = R.packet(x0)
    o = R.kappa(g)
    e1, e2 = abs(R.leak(g, o, x1)), abs(R.leak(g, o, x2))
    B = (np.trapezoid(2 * e1 / (1 + x1 ** 2), x1) + np.trapezoid(2 * e2 / (1 + x2 ** 2), x2) + 2 * o["M2"] * (1 / x2[-1] + x1[0])) / o["sig"]
    bounds.append((B, abs(o["kap"] - 2 * pi)))
    print(f"     {N} places, packet at {x0}: bound |kappa - 2 pi| <= {B:.3f}, true {bounds[-1][1]:.4f}")
check("The bound holds and falls as the ring grows. At 8192 places it is below pi, so no other multiple of pi is possible", all(t <= B for B, t in bounds) and bounds[2][0] < bounds[1][0] < bounds[0][0] and bounds[2][0] < pi)
o2 = R.kappa(R.packet(64, chir=1), chir=1)
el = abs(R.leak(R.packet(64, chir=1), o2, np.array([.3, 1., 2., 3.])))
check("The other light ray, moved the wrong way, goes OUT of the side: there kappa = -2 pi and the leak is of order one", abs(o2["kap"] / (2 * pi) + 1) < .01 and el.max() > .5, f"kappa/2 pi = {o2['kap'] / 2 / pi:.4f}, leak {el.max():.2f}")

print("--- 5. With a mass")


def massive(N, m, x0s, wilson=0., pol=1, damp=3., sy=.5):
    k = 2 * pi * (np.arange(N) + .5) / N
    hx, hz = np.sin(k), m + wilson * (1 - np.cos(k))
    e = np.hypot(hx, hz)
    nx, nz, h = hx / e, hz / e, N // 2
    D = np.exp(1j * np.outer(np.arange(-h + 1, h), k)) / N
    i = np.subtract.outer(np.arange(h), np.arange(h)) + h - 1
    Ax, Az = (D @ nx)[i], (D @ nz)[i]
    lam, V = np.linalg.eigh(.5 * (np.eye(N) - np.block([[Az, Ax], [Ax, -Az]])))
    keep = (lam > 1e-13) & (lam < 1 - 1e-13)
    lam, V = lam[keep], V[:, keep]
    kk, tw = np.log((1 - lam) / lam), np.exp(-1j * pi * np.arange(N) / N)

    def up(c):
        a = np.zeros((2, N), complex)
        a[:, :h] = (V @ c).reshape(2, -1)
        a = np.fft.fft(a * tw, axis=1) / np.sqrt(N)
        return .5 * np.array([(1 + nz) * a[0] + nx * a[1], nx * a[0] + (1 - nz) * a[1]])
    P, out, x = (e + pol * np.sin(k)) / 2, [], np.arange(h) + .5
    for x0 in x0s:
        u = np.exp(-np.log(x / x0) ** 2 / (2 * sy ** 2)) / np.sqrt(x)
        g = V.conj().T @ np.concatenate([u, u]) * np.exp(-kk ** 2 / (2 * damp ** 2))
        psi, Kp = up(g), up(kk * g)
        q = np.sum(abs(psi) ** 2, 0)
        s = q.sum() / (q @ P)
        S = np.exp(-s * P)
        out.append(abs(2 * np.imag(np.sum(Kp.conj() * S * psi)) / (s * (q @ (P * S)))) / (2 * pi) - 1)
    return np.array(out), P.min()


tab = {(N, w): massive(N, 8 / N, (8, 16, N / 32), w) for N, w in ((256, 0.), (512, 0.), (512, 1.))}
print("     m = 8/ring. Packet at place 8, 16, 1/32 of the ring:  " + ";  ".join(f"N = {N}{', Wilson' if w else ''}: " + ", ".join(f"{v:.1e}" for v in tab[N, w][0]) for N, w in tab))
check("With a mass kappa -> 2 pi as well: 0.5 % at 16 places on a ring of 512", abs(tab[512, 0.][0][1]) < .008 and min(t[1] for t in tab.values()) > -1e-12)
check("A lattice that gives waves another top speed than the one in P spoils it. With a Wilson term the error stays near 2 to 4 %, wherever the packet is", np.all(tab[512, 1.][0] < -.015) and np.ptp(tab[512, 1.][0]) < .01)
print("     Wilson: top speed^2 = 1 + m (spacing 1), so P is not along a light ray. That is an error of 'one light cone', and distance does not cure it.")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
