"""Sprint 16, turn 10 (Opus). Final audit: two nested cuts in a CURVED room, and the size of the errors in real units.

Reference at cut 1: omega1 = W1(J1) h1(C1), the edge's own count times a prepared clock. Pushed to cut 2: omega2 = Theta* omega1.
Split log omega2 = log W2(J2) + h2(C2) + R2, with the best W2 and h2. For states that keep both clocks' odds, exactly:
    change of Sgen(2) - change of Sgen(1) = D1 - D2 - change of <R2>.

Part 1  Astra's curved example: with this reference R2 = 0. The second law holds exactly at both cuts, although the room is curved.
Part 2  Three levels in B: R2 is not zero. The law holds up to it. It falls like 1/S0 at a fixed level step e, and is of the order e^2/S0.
Part 3  Gemini's test at equal J2: in real units the mismatch is 2 pi (E/M_P)^2. The size of the room drops out.
Part 4  The 0.1 mm estimate in 3+1 dimensions uses more ways than the area allows.

Run:  python -B -X utf8 -W error s16_t010_curved_nesting.py [seed]
"""
import sys

import numpy as np
from scipy.optimize import least_squares, brentq

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def f_sds(x, S0):
    """log of the edge's ways, S0 (rho^2 - 1) with rho - rho^3 = x/S0"""
    m = np.asarray(x, float) / S0
    r = 2 / np.sqrt(3) * np.cos(np.arccos(np.clip(-m * 1.5 * np.sqrt(3), -1, 1)) / 3)
    return S0 * np.where(m < 1e-4, -m * (1 + m * (.5 + m * (5 / 8 + m))), r * r - 1)


class Room:
    """X x B x clock 2 x clock 1. K1 = U diag(l1) U^T, K2 = diag(l2), whole-number levels. logW(j) for the edge at cut 1."""

    def __init__(s, U, l1, l2, m, n, logW, h1):
        s.dX, s.dB, s.m, s.n = len(l1) // len(l2), len(l2), m, n
        s.Ub = np.kron(U, np.eye(m))
        s.lab = np.add.outer(l1, np.arange(m)).ravel()
        s.j1 = np.add.outer(s.lab, np.arange(n)).ravel()
        s.c1, s.c2 = np.tile(np.arange(n), len(s.lab)), np.repeat(np.tile(np.arange(m), len(l1)), n)
        s.j2, s.k2c = np.add.outer(l2, np.arange(m)).ravel(), np.tile(np.arange(m), len(l2))
        s.V = np.kron(s.Ub, np.eye(n))                                   # J1 is diagonal in the basis V
        s.lw1 = logW(s.j1)
        w = s.lw1 + h1(s.c1)
        s.om1 = np.exp(w - w.max())
        s.om1 /= s.om1.sum()                                             # diagonal in V
        s.om2 = np.real(np.diag(s.push(np.diag(s.om1))))
        # best split of log omega2 into a count of J2 and odds of clock 2
        J, Cc = np.unique(s.j2), np.arange(m)
        M = np.hstack([(s.j2[:, None] == J).astype(float), (s.k2c[:, None] == Cc).astype(float)])
        z = np.linalg.lstsq(M, np.log(s.om2), rcond=None)[0]
        s.lw2 = M[:, :len(J)] @ z[:len(J)]
        s.R2 = np.log(s.om2) - M @ z

    def push(s, r):
        """r in the basis V, commuting with J1 -> state on B x clock 2, commuting with J2"""
        d, n = len(s.lab), s.n
        t = r.reshape(d, n, d, n)
        q = np.einsum("iajb->ij", t)                                     # Theta(q) is q cut to equal J1: every surviving entry counts
        q = s.Ub @ q @ s.Ub.conj().T
        g = s.dB * s.m
        q = np.einsum("abac->bc", q.reshape(s.dX, g, s.dX, g))
        return q * (s.j2[:, None] == s.j2[None, :])

    def state(s, size):
        """coherent change of omega1 that commutes with J1 and keeps the odds of both clocks"""
        d = len(s.j1)
        g = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
        g = (g + g.conj().T) * (s.j1[:, None] == s.j1[None, :])
        r = np.sqrt(s.om1)
        g = r[:, None] * g * r[None, :]
        cons = np.array([(s.c1 == c) for c in range(s.n)] + [(s.c2 == c) for c in range(s.m)], float)
        v = np.real(np.diag(g))
        # take the odds back with changes proportional to omega1
        y = np.linalg.lstsq((cons * s.om1) @ cons.T, cons @ v, rcond=None)[0]
        g[np.diag_indices(d)] -= s.om1 * (cons.T @ y)
        e = np.linalg.eigvalsh(g / r[:, None] / r[None, :])
        return np.diag(s.om1) + size / -e[0] * g

    def law(s, r):
        ent = lambda a: (lambda e: -e @ np.log(e))(np.maximum(np.linalg.eigvalsh(a), 1e-300))
        r2 = s.push(r)
        p1, p2 = np.real(np.diag(r)), np.real(np.diag(r2))
        o = lambda w: -w @ np.log(w)
        D1, D2 = -ent(r) - p1 @ np.log(s.om1), -ent(r2) - p2 @ np.log(s.om2)
        G1 = ent(r) - o(s.om1) + (p1 - s.om1) @ s.lw1
        G2 = ent(r2) - o(s.om2) + (p2 - s.om2) @ s.lw2
        return D1, D2, G1, G2, (p2 - s.om2) @ s.R2


print("--- 1. Astra's curved example, with the edge's own reference")
lev = np.array([0, 2, 1, 3])
U = np.eye(4)
U[np.ix_([0, 3], [0, 3])] = np.array([[np.sqrt(5), -np.sqrt(2)], [np.sqrt(2), np.sqrt(5)]]) / np.sqrt(7)
toy = lambda j: (8. - j) * np.log(2) + np.log(9. - j)
A = Room(U, lev, np.array([0, 1]), 3, 4, toy, lambda c: c * np.log(2) - .1 * (c - 1.5) ** 2)
K1, K2 = (U * lev) @ U.T, np.kron(np.eye(2), np.diag([0., 1.]))
rows = np.array([A.law(A.state(.02 + .97 * k / 39)) for k in range(40)])
check("The cuts do not commute, the count is curved, and still log omega2 = log W2(J2) + h2(C2) exactly", np.abs(A.R2).max() < 1e-12 and np.linalg.norm(K1 @ K2 - K2 @ K1, 2) > 1, f"left over {np.abs(A.R2).max():.0e}")
w2 = np.array([A.lw2[A.j2 == j][0] for j in range(4)])
check("The count W2 that comes out is a sound one: falling and curved the same way", (np.diff(w2) < 0).all() and (np.diff(w2, 2) < 0).all(), "steps of log W2: " + ", ".join(f"{v:.3f}" for v in np.diff(w2)))
check("Second law at both cuts, exact, 40 coherent states that keep both clocks' odds", (rows[:, 3] - rows[:, 2]).min() > -1e-12 and np.abs(rows[:, 3] - rows[:, 2] - rows[:, 0] + rows[:, 1]).max() < 1e-10 and rows[:, 0].max() > .05,
      f"gain from {(rows[:, 3] - rows[:, 2]).min():.1e} to {(rows[:, 3] - rows[:, 2]).max():.2f}")

print("--- 2. Three levels in B")
l1, l2 = np.array([0, 2, 3, 1, 3, 5]), np.array([0, 1, 2])


def tuned(e):
    """a rotation, not near the identity, with Tr_X exp(-e K1) = const exp(-e K2)"""
    iu = np.triu_indices(6, 1)
    q, target = np.exp(-e * l1), np.exp(-e * l2)
    target = target / target.sum() * q.sum()

    def rot(p):
        a = np.zeros((6, 6))
        a[iu] = p
        a = a - a.T
        return np.linalg.solve(np.eye(6) + a, np.eye(6) - a)             # Cayley

    def miss(p):
        u = rot(p)
        t = np.einsum("abac->bc", ((u * q) @ u.T).reshape(2, 3, 2, 3))
        return np.concatenate([(np.diag(t) - target) / target, t[np.triu_indices(3, 1)] / np.sqrt(target[[0, 0, 1]] * target[[1, 2, 2]])])

    for _ in range(40):
        s = least_squares(miss, .3 * rng.normal(size=15), xtol=1e-15, ftol=1e-15, gtol=1e-15)
        u = rot(s.x)
        k = (u * l1) @ u.T
        k2 = np.kron(np.eye(2), np.diag(l2.astype(float)))
        if np.abs(s.fun).max() < 1e-11 and np.linalg.norm(k @ k2 - k2 @ k, 2) > .3:
            return u, np.linalg.norm(k @ k2 - k2 @ k, 2)
    raise RuntimeError("no rotation found")


U3, size = tuned(1.)
out, ok, least = [], True, 0
for S0 in (1e2, 1e3, 1e4, 1e5):
    B = Room(U3, l1, l2, 3, 5, lambda j: f_sds(j, S0), lambda c: 1. * c)
    r = np.array([B.law(B.state(.02 + .97 * k / 19)) for k in range(20)])
    gain, osc = r[:, 3] - r[:, 2], B.R2.max() - B.R2.min()
    ok &= np.abs(gain - (r[:, 0] - r[:, 1] - r[:, 4])).max() < 1e-9 and (gain >= r[:, 0] - r[:, 1] - osc).all() and (r[:, 0] - r[:, 1]).min() > -1e-12
    out.append((S0, osc, gain.min()))
Q = np.array(out)
pw = np.polyfit(np.log(Q[1:, 0]), np.log(Q[1:, 1]), 1)[0]
check("Now something is left over, and the law reads: gain = D1 - D2 - change of <R2>, so gain >= -osc(R2)", ok and Q[0, 1] > 1e-6, f"|[K1, K2]| = {size:.2f}; " + ", ".join(f"S0 = {s:.0e}: osc {o:.1e}" for s, o, _ in Q))
check("It falls like 1/S0", abs(pw + 1) < .03, f"power {pw:.3f}")
res = []
for e in (.25, .5, 1., 2.):
    u, _ = tuned(e)
    res.append((e, max(np.ptp(Room(u, l1, l2, 3, 5, lambda j: f_sds(e * j, 1e6), lambda c: e * c).R2), 1e-300) * 1e6 / e ** 2))
E = np.array(res)
check("Its size is of the order e^2/S0 for matter with level step e = 0.25, 0.5, 1, 2. Each step needs its own rotation, so no power is claimed", E[:, 1].max() < 5 and E[:, 1].min() > .001, "osc S0/e^2: " + ", ".join(f"{v:.2f}" for v in E[:, 1]))

print("--- 3. Real units")


def mismatch(e, S0):
    """Gemini's test at equal J2, for matter with level spacing e: log of the ratio of the two weights"""
    a = np.exp(-e) * -np.expm1(-e) / -np.expm1(-3 * e)                   # sin^2 of the angle, so that the exponential law fits
    L = lambda p, j: np.log(p) + f_sds(e * np.array(j, float), S0)
    s = lambda v: v.max() + np.log(np.sum(np.exp(v - v.max())))
    zero = s(np.concatenate([L(1 - a, [1]), L(1., [2]), L(a, [4])]))      # b = 0, clock 2 at 1
    onee = s(np.concatenate([L(a, [0]), L(1., [2]), L(1 - a, [3])]))      # b = 1, clock 2 at 0
    return zero - onee


tab = [(e, S0, mismatch(e, S0) * -2 * S0 / e ** 2) for e in (10., 30., 100., 300.) for S0 in (1e5, 1e6, 1e7)]
check("At equal J2 the two weights differ by a factor exp(-e^2/(2 S0)): not a constant over S0", all(abs(t - 1) < .02 for *_, t in tab), "(-2 S0/e^2) log ratio from " + f"{min(t[2] for t in tab):.4f} to {max(t[2] for t in tab):.4f}")
R, lP, hc = 1.5e26, 1.616255e-35, 1.97327e-7                             # m, m, eV m
MP = hc / lP                                                             # Planck mass in eV
S0 = np.pi * R ** 2 / lP ** 2
units = []
for name, m in (("1 eV", 1.), ("1 TeV", 1e12), ("1 microgram", 5.61e26), ("1 kg", 5.61e35)):
    x = 2 * np.pi * R * m / hc
    units.append((name, x * x / (2 * S0), 2 * np.pi * (m / MP) ** 2, x / (2 * S0)))
one = MP / np.sqrt(2 * np.pi) / 5.61e26
check("e = 2 pi R E and S0 = pi R^2/l_P^2 give e^2/(2 S0) = 2 pi (E/M_P)^2. The room's size drops out", all(abs(a / b - 1) < 1e-9 for _, a, b, _ in units), "; ".join(f"{n}: {a:.0e}" for n, a, *_ in units) + f"; reaches 1 at {one:.1f} microgram")
check("Compared with the main term e it is tiny in every case, about G E/R", all(q < 1e-50 for *_, q in units), "; ".join(f"{n}: {q:.0e}" for n, *_, q in units))

print("--- 4. How many ways fit in the strip")
mu = lambda l: 7 / (360 * np.pi) * (l / R) ** 3                          # Gemini's heat in a cube, one massless Weyl field
vol = lambda l: 2 * np.log(2) * (l / lP) ** 3
area = lambda l: 6 * l * l / (4 * lP ** 2)
lv, la = (brentq(lambda t: np.log(mu(np.exp(t)) * g(np.exp(t))), -30, 30) for g in (vol, area))
check("One mode per Planck volume breaks the area count far below one metre", vol(1.) > 1e30 * area(1.), f"1 m: {vol(1.):.0e} against A/4 = {area(1.):.0e}; equal at {6 / (8 * np.log(2)):.1f} Planck lengths")
check("With the area count the joint bound reaches 1 near 160 m, not 0.1 mm, and is small in a laboratory", 50 < np.exp(la) < 500 and np.sqrt(2 * mu(1.) * area(1.)) < 1e-4, f"volume {np.exp(lv) * 1e3:.2f} mm, area {np.exp(la):.0f} m; at 1 m sqrt(2 mu log d) = {np.sqrt(2 * mu(1.) * area(1.)):.0e}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
