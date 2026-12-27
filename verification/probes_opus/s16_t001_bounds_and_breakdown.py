"""Sprint 16, turn 1 (Opus). P2-A: sizes of the errors, and where the bridge breaks.

Units: x = beta E, beta = inverse temperature of the EMPTY horizon. log W(x) = S0 + f(x), f = S0(rho^2 - 1), rho - rho^3 = x/S0
(outer edge of Schwarzschild-de Sitter), or f = -x (exactly exponential). F(x) = f(x) + b x.
sigma_b = trace state reweighted by exp(b H_C): p(i, x) = exp(-b E_i) exp(F(x)) / norm, wherever the clock has the level x - E_i.
The flow of sigma_b is exact (s16_t001_one_algebra.py). What is left are the total energies that not all matter levels can reach: `leak`.

Part 1  curved room: the leak.  Part 2  the best room.  Part 3  light and heavy clocks.  Part 4  matter alone: the balance.
Part 5  strict products warm x clock.  Part 6  a no-go for exactly exponential W.  Part 7  levels that do not fit the clock's steps.
Part 8  three clocks that fail.

Run:  python -B -X utf8 -W error s16_t001_bounds_and_breakdown.py [seed]
"""
import sys

import numpy as np
from scipy.optimize import brentq, linprog

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def ent(p):
    p = np.asarray(p, float)
    p = p[p > 1e-300]
    return float(-np.sum(p * np.log(p)))


NAR = 2 / (3 * np.sqrt(3))                                               # largest x / S0 (Nariai)


def rho(mu):
    return 2 / np.sqrt(3) * np.cos(np.arccos(np.clip(-mu / NAR, -1, 1)) / 3)


def f_sds(x, S0):
    mu = np.asarray(x, float) / S0
    return S0 * np.where(mu < 1e-4, -mu * (1 + mu * (.5 + mu * (5 / 8 + mu))), rho(mu) ** 2 - 1)


def slope(x, S0):
    r = rho(x / S0)
    return 2 * r / (3 * r * r - 1)                                       # -f'


def bend(x, S0):
    r = rho(x / S0)
    return 2 * (1 + 3 * r * r) / (S0 * (3 * r * r - 1) ** 3)             # -f''


class Room:
    """matter levels E (in clock steps w), clock levels 0..N-1, sigma_b"""

    def __init__(self, E, w, N, b, f):
        self.E, self.w, self.N, self.b = np.asarray(E), w, N, b
        self.x = np.arange(N + self.E.max())
        F = f(self.x * w) + b * self.x * w
        self.F = F
        self.ok = (self.x[:, None] >= self.E) & (self.x[:, None] - self.E < N)
        lz = F.max()
        p = np.exp(F - lz)[:, None] * np.exp(-b * w * self.E) * self.ok
        self.p = p / p.sum()
        self.full = self.ok.all(1)
        self.leak = self.p[~self.full].sum()
        self.warm = np.exp(-b * w * self.E) / np.exp(-b * w * self.E).sum()

    def clock(self):
        g = np.zeros(self.N)
        for i, e in enumerate(self.E):
            g += self.p[e:e + self.N, i]
        return g

    def word(self, ops):
        """<hat a1 hat a2 ...> in sigma_b"""
        whole = np.linalg.multi_dot([np.eye(len(self.E))] + list(ops) + [np.eye(len(self.E))])
        out = self.p[self.full].sum(0) @ np.diag(whole)
        for k in np.nonzero(~self.full)[0]:
            j = np.nonzero(self.ok[k])[0]
            M = np.eye(len(j), dtype=complex)
            for o in ops:
                M = M @ o[np.ix_(j, j)]
            out += self.p[k, j] @ np.diag(M)
        return out


def unit(d):
    a = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    return a / np.linalg.norm(a, 2)


print("--- 1. A room that bends: the leak is a Gaussian tail")
xx = np.linspace(0, .3849 * 1e4, 4000)
check("The horizon bends at least as much as when empty: -f'' >= 1/S0 everywhere, so F falls at least like a Gaussian of width sqrt(S0)", np.all(bend(xx, 1e4) * 1e4 > 1 - 1e-9) and abs(bend(0, 1e4) * 1e4 - 1) < 1e-12)
E, w = np.array([0, 1, 1, 3]), .5
m = E.max() * w
ok, okw, rows = True, True, []
for S0 in (1e2, 1e3, 1e4, 1e5, 1e6):
    for k in (1, 2, 3, 4, 6):
        x0 = k * np.sqrt(S0)
        if x0 > .3 * S0:
            continue
        N = min(int(NAR * S0 / w) - E.max(), int((x0 + 9 * np.sqrt(S0)) / w))
        R = Room(E, w, N, slope(x0, S0), lambda x: f_sds(x, S0))
        top = (N - 1) * w
        bound = E.max() * np.exp(w * w / 8 * bend(x0 + w, S0)) * (np.exp(-(x0 - m) ** 2 / (2 * S0)) + np.exp(-max(top - x0, 0) ** 2 / (2 * S0)))
        ok &= R.leak <= bound
        ops = [unit(4) for _ in range(5)]
        ideal = np.trace(np.diag(R.warm) @ np.linalg.multi_dot(ops))
        okw &= abs(R.word(ops) - ideal) <= 2 * R.leak + 1e-13
        rows.append((S0, k, R.leak, bound, abs(R.p.sum(0) - R.warm).sum()))
print("        S0    x0/sqrt(S0)     leak        bound     matter's odds against exp(-b H)")
for r in rows[::3]:
    print(f"   {r[0]:8.0e} {r[1]:8.0f}      {r[2]:.2e}   {r[3]:.2e}   {r[4]:.2e}")
check("leak <= (levels) [exp(-(x0 - x_M)^2 / 2 S0) + exp(-(x_top - x0)^2 / 2 S0)], and words of five questions are warm up to 2 leak", ok and okw, f"{len(rows)} rooms, S0 = 1e2 to 1e6")
print("     Nothing was tuned: exp(b H_C) on tau gives the clock the odds of a wave packet of width sqrt(S0). The bend does it.")

print("--- 2. The best room")
r_ = (1 + np.sqrt(10)) / (3 * np.sqrt(3))
expo = r_ ** 2 - 1 + np.sqrt(3) * (r_ - r_ ** 3)


def log_leaks(S0, b, w=.5):
    """logs of the leak at the floor and at the ceiling, clock range = everything up to Nariai"""
    n = int(NAR * S0 / w) - 3
    x = np.arange(n + 3) * w
    F = f_sds(x, S0) + b * x
    z = F.max() + np.log(np.sum(np.exp(F - F.max())))
    lse = lambda v: v.max() + np.log(np.sum(np.exp(v - v.max())))
    return lse(F[:3]) - z, lse(F[-3:]) - z


out = []
for S0 in (1e3, 1e4, 1e5, 1e6):
    bs = brentq(lambda b: np.subtract(*log_leaks(S0, b)), 1.2, 2.2)       # floor and ceiling equal: nothing better in this family
    out.append((S0, -max(log_leaks(S0, bs)) / S0, bs))
rest = []
for S, e, _ in out:
    U_ = NAR * S - (int(NAR * S / .5) - 3) * .5                          # from the lowest incomplete total energy up to the largest mass
    root = (r_ - r_ ** 3) / NAR * 2 / np.sqrt(3) * np.sqrt(U_ / np.sqrt(3))
    rest.append((expo * S - root * np.sqrt(S) - e * S) / np.log(S))      # entropy has a square-root edge at the largest mass
check("Clock range from nothing to the largest mass the room holds: least leak of the family = exp(-0.13883 S0 + O(sqrt S0)), b -> sqrt(3). A POWER of D, not of log D",
      max(map(abs, rest)) < 1 and abs(out[-1][1] - expo) < 1e-3 and abs(out[-1][2] - np.sqrt(3)) < 5e-3,
      f"{expo:.5f}; found " + ", ".join(f"{e:.5f} (S0 = {S:.0e})" for S, e, _ in out) + "; after the derived sqrt(S0) term a rest of " + ", ".join(f"{g:.2f}" for g in rest) + " log S0")

print("--- 3. Heavy and light clocks")
G, c0, hb, Rm, MP = 6.674e-11, 2.998e8, 1.0546e-34, 1.6e26, 2.176e-8
S0u = np.pi * Rm ** 2 * c0 ** 3 / (G * hb)
xkg = 2 * np.pi * Rm * c0 / hb
check("x0^2 / 2 S0 = 2 pi (M / M_Planck)^2: how large the room is drops out", abs(xkg ** 2 / (2 * S0u) / (2 * np.pi / MP ** 2) - 1) < 1e-3, f"S0 = {S0u:.1e}; energy to spare of 42 microgram: leak ~ {np.exp(-2 * np.pi * (4.2e-8 / MP) ** 2):.0e}")
S0, out = 1e6, []
for mean in (10., 30., 100., 300.):
    N = int((mean * 40 + 6e3) / w)
    g = lambda b: (lambda R: R.clock() @ (np.arange(N) * w) - mean)(Room(E, w, N, b, lambda x: f_sds(x, S0)))
    b = brentq(g, 0, 1.01)
    R = Room(E, w, N, b, lambda x: f_sds(x, S0))
    out.append((mean, (1 - b) * mean, R.leak * mean / m))
check("Light clock (mean energy x << sqrt(S0)), emptiest state: flow at rate b = beta(1 - 1/x), leak ~ x_M / x. Both go to zero with x, not with D", all(.6 < u < 1.3 and .1 < v < 1.5 for _, u, v in out), "; ".join(f"x {a:.0f}: (1-b)x = {u:.2f}, leak x/x_M = {v:.2f}" for a, u, v in out))
eV = 2 * np.pi * Rm * 1.602e-19 / (hb * c0)
print(f"     One electron volt to spare is x = {eV:.1e} in our room, so the rate is right to {1 / eV:.0e}")

print("--- 4. The matter alone: does its balance hold around sigma_b?")
rowsF = []
for S0 in (1e3, 1e4, 1e5, 1e6):
    x0 = 5 * np.sqrt(S0) if S0 > 2e3 else 150.
    N = min(int(NAR * S0 / w) - E.max(), int((x0 + 9 * np.sqrt(S0)) / w))
    R = Room(E, w, N, slope(x0, S0), lambda x: f_sds(x, S0))
    ci = np.arange(N)
    joint = np.array([R.p[e:e + N, i] for i, e in enumerate(E)])          # p(i, c)
    dF = np.array([R.F[e:e + N] - R.F[:N] for e in E])                    # F(E_i + c) - F(c)
    g = joint.sum(0)
    rms = np.sqrt(np.sum(joint * dF ** 2))
    prod = np.max(np.abs(dF @ g))
    dp = rng.normal(size=joint.shape) * joint
    dp -= joint / g * dp.sum(0)
    eA = np.sum(dp * np.array([f_sds((e + ci) * w, S0) for e in E]))
    eS = -np.sum(dp.sum(1) * np.log(joint.sum(1)))
    chi = np.sqrt(np.sum(dp ** 2 / joint))
    lr = np.log(joint.sum(1) / R.warm)                                    # the leak shifts the matter's odds a little
    rowsF.append((S0, rms, prod, abs(eA + eS), rms * chi + np.sum(np.abs(dp.sum(1) * lr)) + 1e-11 * S0))
RF = np.array(rowsF)
p1, p2 = [np.polyfit(np.log(RF[1:, 0]), np.log(RF[1:, k]), 1)[0] for k in (1, 2)]
check("Any change that keeps the clock's odds: |eta dA + dS_matter| <= x_M sqrt<-f''> x (size of the change) ~ x_M / sqrt(S0)", abs(p1 + .5) < .03 and np.all(RF[:, 3] <= RF[:, 4]) and np.all(RF[1:, 1] < 1.2 * m / np.sqrt(RF[1:, 0])), f"power {p1:.3f}")
check("Changes that do not correlate matter and clock: ~ 1/S0", abs(p2 + 1) < .06, f"power {p2:.3f}")
print("     So the bend costs nothing in the flow. It costs something only in the balance for the matter ALONE. For matter + clock the balance is exact")

print("--- 5. Strict products: warm matter x a clock of your choice (exactly exponential W, or any W: the flow does not see it)")
lv = np.array([0, 1, 1, 3])
pw = np.exp(-.5 * lv) / np.exp(-.5 * lv).sum()
a = unit(4)


def shifted(v, e, n):
    """v moved up by e, on 0..n-1+3"""
    o = np.zeros(n + 3, dtype=complex)
    o[e:e + n] = v
    return o


def product_errors(fc):
    n = len(fc)
    g = np.abs(fc) ** 2
    G_ = np.array([shifted(g, e, n).real for e in lv])
    flow = 0
    for i in range(4):
        for j in range(4):
            o = (G_[i] > 0) & (G_[j] > 0)
            flow += abs(a[i, j]) ** 2 * pw[j] * np.sum(G_[j][o] * np.abs(np.exp(1j * (np.log(G_[i][o]) - np.log(G_[j][o]))) - 1) ** 2)
    q = .5 * (G_[0] + G_[3])                                             # matter in |0> + |3>
    dt2 = np.sum(np.abs(shifted(fc, 1, n) - shifted(fc, 0, n)) ** 2)
    return np.sqrt(flow), ent(q) - ent(g), g[:3].sum() + g[-3:].sum(), dt2


Ns = np.array([64, 128, 256, 512, 1024, 2048])
clocks = {
    "sine": lambda n: np.sin(np.pi * (np.arange(n) + 1) / (n + 1)),
    "Gauss, s = N/12": lambda n: np.exp(-(np.arange(n) - (n - 1) / 2) ** 2 / (4 * (n / 12) ** 2)),
    "even": lambda n: np.ones(n),
}
pows, big, okh = {}, {}, True
for name, mk in clocks.items():
    T = []
    for n in Ns:
        fc = mk(n)
        fc = fc / np.linalg.norm(fc)
        fl, co, le, dt2 = product_errors(fc)
        eps = 2.25 * dt2                                                 # variance of the levels x (clock resolution)^2
        okh &= -1e-12 <= co <= (-eps * np.log(eps) - (1 - eps) * np.log(1 - eps) if eps < .5 else np.log(2))
        T.append((fl, co, le))
    T = np.array(T)
    big[name] = T[:, 0].max()
    pows[name] = [np.polyfit(np.log(Ns[2:]), np.log(np.maximum(T[2:, k], 1e-300)), 1)[0] for k in range(3)]
    print(f"     {name:16s} N = 2048: flow {T[-1, 0]:.1e}, coherent entropy {T[-1, 1]:.1e}, leak {T[-1, 2]:.1e}   powers of N: " + ", ".join(f"{v:.2f}" for v in pows[name]))
check("Smooth clock: flow error ~ x_M/s, coherent-entropy error ~ (x_M/s)^2. Even clock: flow EXACT, the other two ~ x_M/N", abs(pows["sine"][0] + 1) < .05 and abs(pows["sine"][1] + 2) < .05 and abs(pows["sine"][2] + 3) < .05 and abs(pows["even"][1] + 1) < .05 and abs(pows["even"][2] + 1) < .05 and big["even"] == 0)
check("Coherent entropy, clear matter state: 0 <= error <= h(Var(H_M) dt^2), dt = resolution of the clock, at every N", okh)
s, d = 40., 3
c = np.arange(-600, 601)
g = np.exp(-c ** 2 / (2 * s * s))
g /= g.sum()
q = .5 * (np.interp(c, c, g) + np.roll(g, d))
rmsflow = np.sqrt(np.sum(g * ((2 * c * d + d * d) / (2 * s * s)) ** 2))
check("Gaussian clock in numbers: flow phase rms (d/s) sqrt(1 + d^2/4s^2), entropy error <= (1/2) log(1 + Var/s^2)", abs(rmsflow - d / s * np.sqrt(1 + d * d / (4 * s * s))) < 1e-6 and 0 < ent(q) - ent(g) <= .5 * np.log(1 + 2.25 / s ** 2) + 1e-12, f"{rmsflow:.4f}, {ent(q) - ent(g):.2e} <= {.5 * np.log(1 + 2.25 / s ** 2):.2e}")

print("--- 6. No-go for an exactly exponential edge")


def least_leak(n, mm, th):
    """linear program: least share in the lowest and highest mm levels if log g changes by at most th over mm levels"""
    A = []
    for c in range(n - mm):
        r1, r2 = np.zeros(n), np.zeros(n)
        r1[c + mm], r1[c] = 1, -np.exp(th)
        r2[c], r2[c + mm] = 1, -np.exp(th)
        A += [r1, r2]
    cost = np.zeros(n)
    cost[:mm] += 1
    cost[n - mm:] += 1
    return linprog(cost, A_ub=np.array(A), b_ub=np.zeros(len(A)), A_eq=np.ones((1, n)), b_eq=[1.], method="highs").fun


okL, lst = True, []
for n, mm in ((12, 2), (20, 2), (30, 3), (42, 3), (60, 3), (31, 3), (35, 2)):
    J = int(np.ceil(n / mm))
    lim = np.log(2) / np.ceil(J / 2)
    th = brentq(lambda t: least_leak(n, mm, t) - t, 1e-4, 1.5)
    okL &= th >= lim - 1e-9
    lst.append(f"J={J}: {th:.4f} >= {lim:.4f}")
check("Any product state: max(flow error per unit time for a gap x_M, leak) >= log 2 / ceil(J/2), J = clock range / gap. Linear program over ALL clocks", okL, "; ".join(lst[:5]))
print("     W >= 1 keeps the clock's range below log D. So for W = e^(S0 - x) the best is ~ 2 log 2 x_M / log D. The bend of part 1 is what beats this")

print("--- 7. Matter levels that do not fit the clock's steps: three spins")
Z, Xp, I2 = np.diag([1., -1]), np.array([[0, 1.], [1, 0]]), np.eye(2)
k3 = lambda p, q, r: np.kron(np.kron(p, q), r)
H = -(k3(Z, Z, I2) + k3(I2, Z, Z)) - .9 * (k3(Xp, I2, I2) + k3(I2, Xp, I2) + k3(I2, I2, Xp)) - .47 * k3(Z, I2, I2) - .31 * k3(I2, I2, Z)
ev, U = np.linalg.eigh(H)
ev = .6 * (ev - ev[0])
A1, B2 = U.T @ k3(Z, I2, I2) @ U + 0j, U.T @ k3(I2, Xp, I2) @ U + 0j
t, S0, x0 = 1.7, 1e4, 600.
b = slope(x0, S0)
mv = lambda lev_, op: np.exp(-1j * t * b * lev_)[:, None] * op * np.exp(1j * t * b * lev_)[None, :]
tr = np.exp(-b * ev) / np.exp(-b * ev).sum()
target = np.trace(np.diag(tr) @ mv(ev, A1) @ B2 @ A1 @ mv(ev, B2))
comm = np.trace(np.diag(tr) @ (mv(ev, A1) @ B2 - B2 @ mv(ev, A1)))
ok7, lst = True, []
for ww in (.4, .2, .1, .05):
    Er = np.rint(ev / ww).astype(int)
    R = Room(Er, ww, int(1500 / ww), b, lambda x: f_sds(x, S0))
    fe = np.linalg.norm(mv(Er * ww, A1) - mv(ev, A1), 2)
    got = R.word([mv(Er * ww, A1), B2, A1, mv(Er * ww, B2)])
    cm = R.word([mv(Er * ww, A1), B2]) - R.word([B2, mv(Er * ww, A1)])
    ok7 &= fe <= t * b * ww and abs(got - target) <= 2 * R.leak + 2 * t * b * ww + (np.exp(b * ww) - 1) and abs(cm) > .05
    lst.append(f"step {ww}: flow {fe:.3f} <= {t * b * ww:.3f}, word {abs(got - target):.1e}")
check("Energies rounded to the clock's step w: flow error <= |t| b w in operator norm, four-question word follows. Spins on different sites, not commuting", ok7, "; ".join(lst))
check("The commutator that tau sets to zero comes out warm", abs(cm - comm) < .05 * abs(comm), f"|<[A(t), B]>| = {abs(cm):.4f}, warm {abs(comm):.4f}, tau 0")
frac = np.abs(ev[:, None] - ev[None, :]) / .4
free = ~np.eye(8, dtype=bool)
check("Without rounding no two of the eight levels are ever linked: only odds are left", np.all(np.abs(frac - np.rint(frac))[free] > 1e-6))

print("--- 8. Three clocks that fail")
n = 40
gB = np.exp(-.5 * np.arange(n))
th = np.log(gB[:-3] / gB[3:]) - .5 * 3
check("A clock in the horizon's own warmth: its slope eats the flow, rate b - b_clock = 0. This IS tau", np.allclose(th, 0, atol=1e-12))
psi = np.ones(4) / 2
rM = np.outer(psi, psi)
sharp = ent([np.sum(psi[lv == e] ** 2) for e in np.unique(lv)])
check("A clock of sharp energy: the error in the entropy is the whole coherence of the matter, and no size of room helps", sharp > 1, f"{sharp:.3f} nats for an even superposition of four levels")
S0, x0, al = 1e5, 2500., .02
N = int((x0 + 9 * np.sqrt(S0)) / w)
b = slope(x0, S0) - al                                                   # clock with e^{al x} states at energy x
lp = np.array([f_sds((np.arange(N) + e) * w, S0) + (b + al) * np.arange(N) * w for e in E])
pm = np.exp(lp - lp.max()).sum(1)
rate = np.log(pm[0] / pm[3]) / m
check("A clock with entropy of its own (warmth 1/al): the flow runs at b, the matter's odds at b + al. Off by T(horizon)/T(clock), whatever D is", abs(rate - (b + al)) < 1e-6 and abs(rate - b) > .9 * al, f"odds {rate:.5f}, flow {b:.5f}, al = {al}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
