"""Sprint 18, turn 1 (Opus). F1: 2 pi in a finite room, with nothing fitted and no scaling law assumed.

Any finite room. Side M, empty state W with full support on both sides, Dl = e^(-K), J. P >= 0 (add a constant if needed). C in M.
psi = Dl^(1/4) C W,  S = e^(-s P),  sig = s <psi, P S psi>,  kap = -i <psi, [K, S] psi> / sig      (kap is DEFINED by this)
A_t = Dl^(-it) A Dl^(it),  leak e(x) = F - G at modular time t = log(x)/2 pi, where, for A = C, A' = JCJ, b = x s:
   F = <A'* W, Dl^(it) e^(ibP) Dl^(-it) A W>,   G = <A* W, Dl^(it) e^(-ibP) Dl^(-it) A' W>
If P W = 0 then e(x) = <W, [A'_t, e^(ibP) A_t e^(-ibP)] W>: what the shifted side has in common with the other side.

Identity   (kap - 2 pi) sig = 2 Int_0^inf [Re e (x^2 - 1) - 2 x Im e] / (x^2 + 1)^2 dx
Bound      |kap - 2 pi| <= 2 Int_0^inf |e| / (1 + x^2) dx / sig
Floor      |psi|^2 - <psi, S psi> = -(1/pi) Int_0^inf [x Re e - Im e] / (x (x^2 + 1)) dx

Run:  python -B -X utf8 -W error s18_t001_two_pi_theorem.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
pi = np.pi
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def cplx(*s):
    return rng.normal(size=s) + 1j * rng.normal(size=s)


class Room:
    """two sides with d levels each. Vectors are d x d matrices: A acts from the left, the other side from the right"""

    def __init__(self, d, s, kill=True, P=None):
        p = rng.dirichlet(np.ones(d)) + .05
        p /= p.sum()
        self.d, self.s, self.r = d, s, np.sqrt(p)
        self.lD = np.subtract.outer(np.log(p), np.log(p)).ravel()
        self.Om = np.diag(self.r).ravel().astype(complex)
        n = d * d
        g = cplx(n, n)
        P = g @ g.conj().T / n if P is None else P
        if kill:
            Q = np.eye(n) - np.outer(self.Om, self.Om)
            P = Q @ P @ Q
        w, self.U = np.linalg.eigh(P)
        self.w = w - w[0]                                                 # lowest level at zero
        self.C = cplx(d, d)
        self.C /= np.linalg.norm(self.C, 2)
        C, r = self.C, self.r
        self.v = dict(A=(C * r).ravel(), As=(C.conj().T * r).ravel(), Ap=(r[:, None] * C.conj().T).ravel(), Aps=(r[:, None] * C).ravel())
        self.psi = (np.sqrt(r)[:, None] * C * np.sqrt(r)).ravel()

    def fl(self, name, t):
        return (np.exp(-1j * np.outer(t, self.lD)) * self.v[name]) @ self.U.conj()

    def leak(self, x):
        t, ph = np.log(x) / (2 * pi), np.exp(1j * np.outer(x * self.s, self.w))
        return np.sum(self.fl("Aps", t).conj() * self.fl("A", t) * ph, axis=1) - np.sum(self.fl("As", t).conj() * self.fl("Ap", t) * ph.conj(), axis=1)

    def numbers(self):
        c = abs(self.psi @ self.U.conj()) ** 2
        S = (self.U * np.exp(-self.s * self.w)) @ self.U.conj().T
        K = -self.lD
        sig = self.s * (c * self.w) @ np.exp(-self.s * self.w)
        num = (-1j * (np.vdot(K * self.psi, S @ self.psi) - np.vdot(self.psi, S @ (K * self.psi)))).real
        return num / sig, sig, c.sum(), c @ np.exp(-self.s * self.w)


xg, wg = np.polynomial.legendre.leggauss(16)


def grid(X=1500.):
    ed = np.concatenate([np.exp(2 * pi * np.linspace(-6, 0, 90)), np.linspace(1, 40, 250)[1:], np.geomspace(40, X, 2600)[1:]])
    h = (ed[1:] - ed[:-1])[:, None] / 2
    return ((ed[:-1] + ed[1:])[:, None] / 2 + h * xg).ravel(), (h * wg).ravel()


X, WX = grid()

print("--- 1. The identity")
dev, bnd, flo, kaps, cut = [], [], [], [], []
near = X < 100                                                            # the same integral, stopped early
for d, kill in ((2, True), (2, False), (3, True), (3, False), (4, True), (3, True)):
    R = Room(d, rng.uniform(.5, 2), kill)
    kap, sig, n2, L = R.numbers()
    e = R.leak(X)
    y = WX * 2 * (e.real * (X ** 2 - 1) - 2 * X * e.imag) / (X ** 2 + 1) ** 2
    I = y.sum()
    cut.append(abs((kap - 2 * pi) * sig - y[near].sum()))
    B = np.sum(WX * 2 * abs(e) / (1 + X ** 2)) + 2 * 2 / X[-1]
    fl = -np.sum(WX * (X * e.real - e.imag) / (X * (X ** 2 + 1))) / pi
    ab = np.sum(WX * abs(e) / (X * np.sqrt(X ** 2 + 1))) / pi
    dev.append(abs((kap - 2 * pi) * sig - I))
    bnd.append(B / sig / abs(kap - 2 * pi))
    flo.append((abs(n2 - L - fl), ab / (n2 - L)))
    kaps.append(kap / pi)
check("Identity for six random rooms, 2 to 4 levels a side, P W = 0 or not", max(dev) < 2 * abs(e).max() / X[-1] and max(dev) < max(cut) / 5, f"largest miss {max(dev):.0e} when the integral stops at x = {X[-1]:.0f}, {max(cut):.0e} at x = 100; kap/pi between {min(kaps):.2f} and {max(kaps):.2f}")
check("The bound with |e| holds in all of them. Random rooms are nowhere near 2 pi, and the leak says so", min(bnd) >= 1)

print("--- 2. The leak is a commutator, and approximate inclusion bounds it")
ok1, ok2, ok3 = [], [], []
for kill in (True, False):
    R = Room(3, 1., kill)
    PW = np.linalg.norm(R.w * (R.Om @ R.U.conj()))
    for x in (.03, .3, 1., 4.):
        t, d = np.log(x) / (2 * pi), 3
        rot = np.exp(-1j * t * np.log(R.r ** 2))
        At = (rot[:, None] * R.C) * rot.conj()                            # Dl^(-it) A Dl^(it) on the side itself
        U = (R.U * np.exp(1j * x * R.s * R.w)) @ R.U.conj().T
        Af, Apf = np.kron(At, np.eye(d)), np.kron(np.eye(d), At.conj())   # A' = J A J acts as conj(A) on the other factor
        Ash = U @ Af @ U.conj().T
        com = np.vdot(R.Om, (Apf @ Ash - Ash @ Apf) @ R.Om)
        diff = abs(com - R.leak(np.array([x]))[0])
        if kill:
            aver = np.einsum("iaja->ij", Ash.reshape(d, d, d, d)) / d
            ok1.append(diff)
            ok2.append(abs(com) <= 2 * np.linalg.norm(Ash - np.kron(aver, np.eye(d)), 2) + 1e-12)
        else:
            ok3.append(diff <= 2 * x * R.s * PW)
check("If P W = 0 the leak is <W, [A', shifted A] W>", max(ok1) < 1e-10, f"{max(ok1):.0e}")
check("So |e(x)| <= 2 |A|^2 x (distance of the shifted side from the side). That is the approximate inclusion of the charter", all(ok2))
check("If P W is not zero, or P has a floor below zero, the leak is off by at most 2 |A|^2 x s |P W|, with P counted from its lowest level", all(ok3))

print("--- 3. The floor: the leak cannot be small at all times")
print("     1 - L(s) = -(1/pi) Int_0^inf (x Re e - Im e) / (x (x^2 + 1)) dx,  L(s) = <S> / |psi|^2")
check("This holds in every finite room, since Dl^(it) e^(-xsP) Dl^(-it) -> 1 when x -> 0", max(f[0] for f in flo) < 2e-4, f"largest miss {max(f[0] for f in flo):.0e}")
check("So Int |e| dx / (x sqrt(1 + x^2)) >= pi (1 - L), however many levels there are", min(f[1] for f in flo) >= 1, f"ratio {min(f[1] for f in flo):.2f} and up")

print("--- 4. What the bound says when the leak is small only in a window")


def window(eh, xm, xp, einf, slope):
    """|e| <= eh for xm < x < xp, else min(einf, slope x)"""
    inside = 2 * eh * (np.arctan(xp) - np.arctan(xm))
    xs = min(xm, einf / slope)
    low = slope * np.log1p(xs ** 2) + 2 * einf * (np.arctan(xm) - np.arctan(xs))
    return inside + low + 2 * einf * (pi / 2 - np.arctan(xp))


ok = []
for _ in range(400):
    eh, xm, xp, einf, sl = 10 ** rng.uniform(-6, -1), 10 ** rng.uniform(-6, -1), 10 ** rng.uniform(1, 6), rng.uniform(.5, 2), 10 ** rng.uniform(0, 6)
    e = np.where((X > xm) & (X < xp), eh, np.minimum(einf, sl * X))
    num = np.sum(WX * 2 * e / (1 + X ** 2))
    ok.append(num <= window(eh, xm, xp, einf, sl) * 1.05 + 1e-3 and window(eh, xm, xp, einf, sl) <= pi * eh + 2 * einf * (xm + 1 / xp) + 1e-12)
check("|kap - 2 pi| sig <= pi e_window + 2 e_max (x_min + 1/x_max)", all(ok))
c = rng.dirichlet(np.ones(6), 300)
E = rng.uniform(0, 1, (300, 6))
s = rng.uniform(.1, 5, 300)[:, None]
check("With energies up to E: sig >= s p e^(-sE), so at s = 1/E it is at least p/(e E)", np.all((s * E * c * np.exp(-s * E)).sum(1) >= (s[:, 0] * (c * E).sum(1)) * np.exp(-s[:, 0]) - 1e-12))
print("     Together, s = 1/E:  |kap - 2 pi| <= (e E/p) [pi e_window + 2 e_max (x_min + 1/x_max)],  x = shift x E,  e_max <= 2 |C|^2 / |psi|^2")

print("--- 5. Other numbers than 2 pi")
print("     kap is a number that the room has. By the bound, kap = j pi needs a leak integral of at least |j - 2| pi sig: 4 for -2 pi, 2 for 4 pi, 4 for 6 pi.")
v = np.array([1, 0, 0, -2]) / np.sqrt(5)                                  # Astra's room of Sprint 13, turn 8: passes both tests on a fitted kappa
psi = v + np.array([0, 1, 1, 0])
u = -5 * v / 4 + np.array([0, .5 - 1j / 6, .5 + 1j / 6, 0])
p2 = np.array([.8, .2])
W0 = Room(2, 1., False, np.outer(u, u.conj()))
W0.r, W0.lD = np.sqrt(p2), np.subtract.outer(np.log(p2), np.log(p2)).ravel()
C = psi.reshape(2, 2) / np.sqrt(np.outer(W0.r, W0.r))
r = W0.r
W0.C, W0.psi = C, psi.astype(complex)
W0.v = dict(A=(C * r).ravel(), As=(C.conj().T * r).ravel(), Ap=(r[:, None] * C.conj().T).ravel(), Aps=(r[:, None] * C).ravel())
kap, sig, n2, L = W0.numbers()
e = W0.leak(X)
I = np.sum(WX * 2 * (e.real * (X ** 2 - 1) - 2 * X * e.imag) / (X ** 2 + 1) ** 2)
check("Astra's four-level room, which passed the two tests of Sprint 13, does not pass here: its kap is far from 2 pi and its leak is large", abs(kap - 2 * pi) > 1 and abs((kap - 2 * pi) * sig - I) < 1e-2, f"kap = {kap / pi:.2f} pi, largest leak {abs(e).max() / n2:.2f} |psi|^2")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
