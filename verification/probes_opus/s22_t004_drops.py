"""Sprint 22, turn 4 (Opus). S2: stable matter without spin, in d = 3, 4, 5 dimensions of space.

One kind of point without spin, mass m. Two alike ones push each other apart on contact (strength g), and all attract by gravity.
N of them in one state, slow: E = T + C + W, T = kinetic, C = contact, W = gravity, hbar = m = 1.

1. How the parts of E go with size. Without the push nothing holds from d = 4 on, and Pauli's rule would not help.
2. The exact condition for holding against a change of size: (4 - d) T + d C > 0.
3. Drops in d = 3, 4, 5, solved: size, energy, and that they are stable against every round change.
4. Real sizes: how large is a drop, how many things does it take, and when would it fall into a hole?
5. Two kinds: a drop with two faces points somewhere. Is that its cheapest shape, and how long does it hold the way?
6. Strengths: which pair forces do not fade with size?

Run: python -B -X utf8 -W error verification/probes_opus/s22_t004_drops.py
"""
from math import gamma, pi

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import jv

checks = []


def check(label, ok, detail=""):
    if not ok:
        raise AssertionError(f"FAILED: {label} [{detail}]")
    checks.append(label)
    print(f"[PASS] {label}  [{detail}]")


sphere = lambda d: 2*pi**(d/2)/gamma(d/2)               # area of the unit sphere in d dimensions

# ---------------------------------------------------------------- 1
print("--- 1. Size by size ---")
R = np.geomspace(1e-3, 1e3, 4001)


def wells(d, t, c, w):              # does t/R^2 + c/R^d - w/R^(d-2) have a least value at a finite size?
    E = t/R**2+c/R**d-w/R**(d-2)
    i = np.where((E[1:-1] < E[:-2]) & (E[1:-1] < E[2:]))[0]
    return len(i) > 0


table = {d: [wells(d, 1, 0, w) for w in (.3, 3)]+[wells(d, 1, 1, w) for w in (.3, 3, 30)] for d in (3, 4, 5)}
check("without a push gravity holds a drop for d = 3 only; with it, for every d once there are enough things",
      table[3] == [True]*5 and table[4][:2] == [False]*2 and table[5][:2] == [False]*2 and table[4][-1] and table[5][-1],
      f"(no push, weak and strong pull; push, three pulls): {table}")
holds = {d: (1+2/d > 2*(d-1)/d, 2 > 2*(d-1)/d) for d in range(3, 9)}
check("Pauli's rule for slow things gives pressure ~ density^(1+2/d) and holds against gravity for d = 3 only; the push (density^2) for all d",
      [d for d in holds if holds[d][0]] == [3] and all(h[1] for h in holds.values()), "needed: exponent above 2(d-1)/d")

# ---------------------------------------------------------------- 2 and 3
print("--- 2, 3. Drops, solved ---")


class Drop:
    """Round states on shells. Units: S_d G m^2 = g, so that a large drop has n'' + (d-1)/r n' = -n."""

    def __init__(self, d, size, n=260):
        self.d, h = d, size/n
        self.r = (np.arange(n)+.5)*h
        edge = np.arange(n+1)*h
        self.V = sphere(d)*(edge[1:]**d-edge[:-1]**d)/d
        a = sphere(d)*edge**(d-1)/h
        L = np.diag(a[:-1]+a[1:])-np.diag(a[1:-1], 1)-np.diag(a[1:-1], -1)
        L[-1, -1] = a[-2]+2*a[-1]                        # wave: zero at the wall
        self.L = L
        P = L.copy()                                     # field: matches the outside, 1/r^(d-2)
        P[-1, -1] = a[-2]+(d-2)*sphere(d)*size**(d-2)*(1+(d-2)*h/2/size)**-1
        self.G = np.linalg.inv(P)                        # potential of a unit charge in each shell (positive)
        self.h = h

    def parts(self, psi, g, push):
        q = self.V*psi**2
        return .5*psi@self.L@psi, g*push/2*(q*psi**2).sum(), -g/2*q@self.G@q

    def solve(self, N, g, push, psi=None, tries=400):    # Newton on (psi, mu)
        n = len(self.r)
        psi = psi*np.sqrt(N/(self.V@psi**2))
        q = self.V*psi**2
        U = g*push*psi**2-g*self.G@q
        mu = (psi@(.5*self.L@psi)+(q*U).sum())/N
        for _ in range(tries):
            q = self.V*psi**2
            U = g*push*psi**2-g*self.G@q
            F = .5*self.L@psi+self.V*(U-mu)*psi
            c = self.V@psi**2-N
            err = max(np.abs(F).max()/np.abs(self.V*mu*psi).max(), abs(c)/N)
            if err < 1e-11:
                return psi, mu, err
            H = self.hess(psi, mu, g, push)
            A = np.block([[H, -(self.V*psi)[:, None]], [2*(self.V*psi)[None], np.zeros((1, 1))]])
            step = np.linalg.solve(A, -np.concatenate([F, [c]]))
            t = min(1, .3*np.abs(psi).max()/np.abs(step[:-1]).max())
            psi, mu = psi+t*step[:-1], mu+t*step[-1]
        raise RuntimeError("no solution")

    def hess(self, psi, mu, g, push):
        U = g*push*psi**2-g*self.G@(self.V*psi**2)
        X = self.V*psi
        return .5*self.L+np.diag(self.V*(U-mu)+2*g*push*self.V*psi**2)-2*g*X[:, None]*self.G*X[None]

    def modes(self, psi, mu, g, push):                   # lowest stiffness of changes that keep the number
        H = self.hess(psi, mu, g, push)
        s = 1/np.sqrt(self.V)
        H = s[:, None]*H*s[None]
        u = np.sqrt(self.V)*psi
        u = u/np.linalg.norm(u)
        P = np.eye(len(u))-np.outer(u, u)
        w = np.linalg.eigvalsh((lambda M: (M+M.T)/2)(P@H@P))
        i = np.argmin(np.abs(w))                         # the direction u itself gives a zero
        return np.delete(w, i)[:2]


out = {}
for d in (3, 4, 5):
    nu = d/2-1
    X = brentq(lambda x: jv(nu, x), 2.2 if d < 5 else 3.5, 4.2 if d < 5 else 5.5) if d != 3 else pi
    D = Drop(d, 3.2*X)
    start = np.where(D.r < X, np.sqrt(np.maximum(jv(nu, np.minimum(D.r, X))/D.r**nu, 0)), 0)+.02*np.exp(-D.r/X)
    N, res = 1., []
    psi = start
    many = (sphere(d)*X**d/d)/(sphere(3)*pi**3/3)
    for g in (3e2*many, 1e3*many, 1e4*many):       # g N large: the push wins over the jitter
        psi, mu, err = D.solve(N, g, 1., psi)
        T, C, W = D.parts(psi, g, 1.)
        rms = np.sqrt((D.V*psi**2*D.r**2).sum())
        res.append((g, T, C, W, rms, D.modes(psi, mu, g, 1.)[0], mu))
    prof = lambda r: jv(nu, r)/r**nu
    exact = np.sqrt(quad(lambda r: prof(r)*r**(d+1), 0, X)[0]/quad(lambda r: prof(r)*r**(d-1), 0, X)[0])
    out[d] = (X, exact, res)
    vir = max(abs(2*T+d*C+(d-2)*W)/abs(W) for _, T, C, W, *_ in res)
    print(f"     d = {d}: edge at {X:.4f}, rms size {res[-1][4]:.4f} (limit {exact:.4f}), T/C = {res[-1][1]/res[-1][2]:.1e}, "
          f"E = {sum(res[-1][1:4]):.1f}, softest mode {res[-1][5]:.3g}, 2T + dC + (d-2)W = {vir:.0e} W")
check("drops exist in d = 3, 4 and 5: bound (E < 0), and stable against every round change that keeps the number",
      all(sum(r[1:4]) < 0 and r[5] > 0 for v in out.values() for r in v[2]), "Newton solution on 260 shells, nine drops")
check("a large drop has a size that does not depend on how many things it holds: the edge is at 3.1416, 3.8317, 4.4934 x sqrt(g / S_d G m^2)",
      all(abs(v[2][-1][4]/v[1]-1) < .02 for v in out.values()) and [round(v[0], 4) for v in out.values()] == [3.1416, 3.8317, 4.4934],
      str({d: round(float(v[2][-1][4]/v[1]), 4) for d, v in out.items()}))
# no falling at all, for any shape: W <= const N^(4/d) (sum n^2)^((d-2)/d), and that power of C is below one
rng = np.random.default_rng(2242)
top = {}
for d in (3, 4, 5, 6):
    D, vals = Drop(d, 1., 200), []
    for _ in range(300):
        k = rng.integers(1, 5)
        n_ = sum(a*np.exp(-((D.r-c)/w)**2) for a, c, w in zip(rng.random(k), rng.uniform(0, .6, k), np.exp(rng.uniform(-3, -1, k))))
        q = D.V*n_
        vals.append((q@D.G@q)/(q.sum()**(4/d)*(q*n_).sum()**((d-2)/d)))
    nu = d/2-1                      # on paper the largest ratio belongs to the density of the drop itself
    X = brentq(lambda x: jv(nu, x), 3, 5.5) if d > 3 else pi
    own = np.where(D.r < .7, jv(nu, D.r*X/.7)/D.r**nu, 0)
    q = D.V*own
    top[d] = (max(vals), (q@D.G@q)/(q.sum()**(4/d)*(q*own).sum()**((d-2)/d)))
check("the pull is bounded by the push for every density, so E has a floor for each number of things, in every d",
      all(.9*b < a < 1.002*b for a, b in top.values()), "largest ratio in 300 random densities, and for the drop itself: "
      + str({d: (round(float(a), 4), round(float(b), 4)) for d, (a, b) in top.items()}))
# without push: d = 5 has a state at rest, but it is a pass between spreading and falling
bare = {}
for d, size in ((3, 40.), (5, 30.)):
    D = Drop(d, size, 260)
    best = None
    for w in (2., 3., 4.):          # fixed mu = -1/2: Newton on the shape, number free
        psi = np.exp(-(D.r/w)**2/2)
        for _ in range(300):        # Petviashvili iteration
            q = D.V*psi**2
            rhs = np.linalg.solve(.5*D.L+.5*np.diag(D.V), D.V*(D.G@q)*psi)
            s = (psi@(.5*D.L@psi)+.5*(D.V*psi**2).sum())/(D.V*(D.G@q)*psi**2).sum()
            new = s**1.5*rhs
            if np.abs(new-psi).max() < 1e-12*np.abs(psi).max():
                break
            psi = new
        best = psi
    mu = -.5
    T, C, W = D.parts(best, 1., 0.)
    m = D.modes(best, mu, 1., 0.)
    bare[d] = (T, W, m[0], abs(2*T+(d-2)*W)/abs(W))
check("without the push: d = 3 holds, d = 5 has one state at rest with one way to fall",
      bare[3][2] > -1e-6 and bare[5][2] < -1e-2, f"softest mode {bare[3][2]:.3g} and {bare[5][2]:.3g}")
crit = lambda d, T, C: 2*T*(4-d)+2*d*C
ok = True
for d, v in out.items():            # second derivative of E under a change of size, from the parts, against the formula
    for g, T, C, W, *_ in v[2]:
        E = lambda s: s**2*T+s**d*C+s**(d-2)*W
        num = (E(1.001)-2*E(1)+E(.999))/1e-6
        ok &= abs(num/crit(d, T, C)-1) < 2e-2
check("exact rule: E'' under a change of size is 2(4-d)T + 2dC. So d = 5 holds if the push has more than a fifth of the energy of motion",
      ok and crit(5, 5.001, 1) < 0 < crit(5, 4.999, 1), "and E < 0 for d = 5 if C > T/2")

# ---------------------------------------------------------------- 4
print("--- 4. Real sizes ---")
lP, hc = 1.616e-35, 1.97327e-16     # m, GeV m
rows, good = [], True
for d in (3, 4, 5):
    X = out[d][0]
    for m in (1e-3, 1., 1e3):       # GeV
        lam = hc/m                  # length of the thing, hbar/mc
        # least built-in length l. Push lambda = l^(d-3) (hbar = c = 1), so g = lambda/(4 m^2); G = l^(d-1)
        gg, GG = lP**(d-3)*lam**2/4, lP**(d-1)
        size = X*np.sqrt(gg*lam**2/sphere(d)/GG)
        Nmax = size**(d-2)/(GG/lam)*(d-2)/sphere(d)*.1   # field at the edge a tenth of c^2
        Nmin = (size/lam)**(d-4)*lam**(d-1)/GG*50
        good &= size > 1e3*lam and Nmax > 1e3*Nmin
        rows.append((d, m, size, lam**2/lP, Nmin, Nmax))
check("with the push of natural strength l^(d-3) a drop measures about (hbar/mc)^2 / l in EVERY d, far above both lengths",
      good and all(.1 < s/b < 3 for _, _, s, b, *_ in rows),
      "; ".join(f"d={d}, {m:g} GeV: {s:.1e} m" for d, m, s, *_ in rows))
print("     numbers of things for 1 GeV, from enough to hold up to a tenth of a hole: "
      + "; ".join(f"d={d}: {a:.0e} to {b:.0e}" for d, m, _, _, a, b in rows if m == 1))

# ---------------------------------------------------------------- 5
print("--- 5. A drop with two faces ---")


best = {}
for d in (3, 4, 5):                 # the drop of part 3, density n(r). A wall costs ~ n^(3/2) for each piece of its area
    X, nu = out[d][0], d/2-1
    line = np.linspace(1e-9, X, 2001)
    dens = lambda r: np.maximum(jv(nu, np.maximum(r, 1e-9))/np.maximum(r, 1e-9)**nu, 0)*(r < X)
    s_ = (np.arange(700)+.5)*X/700
    cut = np.arange(0, 700)*X/700   # height of a flat wall
    rr = np.sqrt(cut[:, None]**2+s_[None]**2)
    disc = sphere(d-1)*s_**(d-2)*X/700
    area, wall = dens(rr)@disc, dens(rr)**1.5@disc
    beyond = area[::-1].cumsum()[::-1]*X/700
    beyond = (beyond-area*X/1400)/(2*(beyond[0]-area[0]*X/1400))       # share beyond the wall, one half at height 0
    m_in = np.concatenate([[0], np.cumsum(.5*np.diff(line)*((dens(line)*line**(d-1))[1:]+(dens(line)*line**(d-1))[:-1]))])
    m_in /= m_in[-1]
    round_wall = sphere(d)*line**(d-1)*dens(line)**1.5
    ratio = []
    for f in (.01, .03, .1, .2, .3, .4, .5):
        flat = np.interp(-f, -beyond, wall)
        ratio.append(flat/min(np.interp(np.interp(f, m_in, line), line, round_wall), np.interp(np.interp(1-f, m_in, line), line, round_wall)))
    best[d] = ratio
check("two alike kinds that do not mix: side by side costs less wall than one inside the other",
      all(max(v) < 1 for v in best.values()), "flat wall / round wall for shares .01 .03 .1 .2 .3 .4 .5: "
      + str({d: [round(float(x), 2) for x in v] for d, v in best.items()}))
# such a drop is a pointer with a large moment of inertia: Astra's bound t = 2 I alpha / (2L + d - 3)
d, m = 5, 1.
size = [r[2] for r in rows if r[0] == 5 and r[1] == 1.][0]
Nmin = [r[4] for r in rows if r[0] == 5 and r[1] == 1.][0]
I = Nmin*1.7e-27*size**2/10/1.05e-34            # I / hbar in seconds
sharp = 1e-6                                    # sharp to a millionth: L ~ 4.5/sqrt(2 x 1e-12)
L = 4.5/np.sqrt(2*(1-np.cos(sharp)))
hold = 2*I*sharp/(2*L+d-3)
check("the lightest such drop in five dimensions holds a way, sharp to a millionth, for longer than the age of the world",
      hold > 4.4e17, f"I/hbar = {I:.0e} s, holds for {hold:.0e} s")

# ---------------------------------------------------------------- 6
print("--- 6. Strengths ---")
power = {d: d-3 for d in range(1, 8)}           # e^2/r^(d-2) in units of hbar c/r is e^2/r^(d-3): e^2 has the size length^(d-3)
check("a far pull or push with Gauss's law, counted in units of hbar c/r, is the same at every size for d = 3 only",
      [d for d in power if power[d] == 0] == [3], "it fades like (l/r)^(d-3) above, and grows with r below")


def electric(d, m_l, kappa):        # does -kappa l^(d-3)/r^(d-2), cut off at r = l, hold a thing of mass m? (l = 1, zero-energy node test)
    lo, hi = 0., 14.                # x = log r
    n = 6000
    x, h = np.linspace(lo, hi, n, retstep=True)
    r = np.exp(x)
    k = -((d-2)**2/4)+2*m_l*kappa*r**(4-d)
    w, prev, nodes = h, 0., 0
    for i in range(1, n-1):
        nxt = (2*w*(1-5*h*h*k[i]/12)-prev*(1+h*h*k[i-1]/12))/(1+h*h*k[i+1]/12)
        prev, w = w, nxt
        if w <= 0:
            return True
        if w > 1e200:
            prev, w = prev/1e200, w/1e200
    return False


least = {}
for d in (4, 5):
    lo, hi = .1, 30.
    for _ in range(16):
        mid = (lo*hi)**.5
        lo, hi = (lo, mid) if electric(d, mid, 1.) else (mid, hi)
    least[d] = hi
coulomb = electric(3, .01, 1.)
check("so electric forces of natural strength bind only things as heavy as the least length allows in d = 4, 5; in d = 3 light ones too",
      coulomb and least[4] > .4 and least[5] > .4, f"least m x kappa in units of hbar/(l c): {({k: round(v, 2) for k, v in least.items()})}; d = 3 at 0.01: bound {coulomb}")
print(f"\nALL {len(checks)} CHECKS PASS")
