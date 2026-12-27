"""Sprint 22, turn 7 (Opus). Does a drop of two kinds face a way? (Answers part of W24, without the thin wall.)

Two alike kinds, N/2 of each, one state each: densities n1, n2, n = n1 + n2. Push g within a kind, g (1 + s) between the kinds, gravity on all.
Write psi1 = psi cos(t), psi2 = psi sin(t). Then exactly
    E = E_one[psi] + sum n (|grad t|^2 / 2 + s g n sin(2t)^2 / 4),
where E_one is the energy of one kind with the same total density.

1. The identity, tested on random round states.
2. The lowest round state (both kinds free to move, five starts) against a drop with two faces made from the one-kind drop.
   The second is a trial state, so the true lowest energy is lower still. If it wins, the lowest state is not round: it faces a way.
3. The clause of row D about places that touch: a net of cubes that share a side has no three places that all touch, in any d.

Run: python -B -X utf8 -W error verification/probes_opus/s22_t007_two_kinds.py
"""
from itertools import combinations, product
from math import gamma, pi

import numpy as np
from scipy.optimize import minimize_scalar

rng = np.random.default_rng(2270)
checks = []


def check(label, ok, detail=""):
    if not ok:
        raise AssertionError(f"FAILED: {label} [{detail}]")
    checks.append(label)
    print(f"[PASS] {label}  [{detail}]")


sphere = lambda d: 2*pi**(d/2)/gamma(d/2)
EDGE = {3: pi, 4: 3.8317, 5: 4.4934}


class Shells:                       # round states; hbar = m = 1, S_d G = g, so that a large drop has its edge at EDGE[d]
    def __init__(self, d, size, n):
        h, edge = size/n, np.linspace(0, size, n+1)
        self.d, self.h, self.r = d, h, (np.arange(n)+.5)*h
        self.V = sphere(d)*(edge[1:]**d-edge[:-1]**d)/d
        a = sphere(d)*edge**(d-1)/h
        self.L = np.diag(a[:-1]+a[1:])-np.diag(a[1:-1], 1)-np.diag(a[1:-1], -1)
        self.L[-1, -1] = a[-2]+2*a[-1]
        P = self.L.copy()
        P[-1, -1] = a[-2]+(d-2)*sphere(d)*size**(d-2)/(1+(d-2)*h/2/size)
        self.G = np.linalg.inv(P)

    def energy(self, p1, p2, g, s):
        n1, n2 = p1**2, p2**2
        q = self.V*(n1+n2)
        return .5*(p1@self.L@p1+p2@self.L@p2)+g/2*(q*(n1+n2)).sum()+g*s*(self.V*n1*n2).sum()-g/2*q@self.G@q

    def settle(self, p1, p2, g, s, steps, dt):          # downhill, each kind keeps its number
        N1, N2 = self.V@p1**2, self.V@p2**2
        last = np.inf
        for k in range(steps):
            n1, n2 = p1**2, p2**2
            U = g*(n1+n2)-g*self.G@(self.V*(n1+n2))
            U = U-U.min()
            p1, p2 = (np.linalg.solve(np.diag(self.V*(1+dt*(U+g*s*o)))+dt*.5*self.L, self.V*p) for p, o in ((p1, n2), (p2, n1)))
            p1, p2 = p1*np.sqrt(N1/(self.V@p1**2)), p2*np.sqrt(N2/(self.V@p2**2))
            if k % 25 == 24:
                E = self.energy(p1, p2, g, s)
                if last-E < 1e-7*abs(E):
                    break
                last = E
        return p1, p2, self.energy(p1, p2, g, s)


print("--- 1. The identity ---")
worst = 0.
for d in (3, 4, 5):
    n = 4000
    r = (np.arange(n)+.5)*8/n
    V = sphere(d)*r**(d-1)*8/n
    for _ in range(5):
        psi = np.exp(-r**2/rng.uniform(1, 4))*(1+rng.uniform(0, .5)*r**2)
        t = rng.uniform(0, 1.5)+rng.uniform(-1, 1)*np.tanh(r-rng.uniform(.5, 2))
        slope = lambda f: np.gradient(f, 8/n)
        p1, p2, s, g = psi*np.cos(t), psi*np.sin(t), rng.uniform(.1, 2), rng.uniform(1, 50)
        left = (V*(slope(p1)**2+slope(p2)**2)/2).sum()+(V*(g/2*(p1**4+p2**4)+g*(1+s)*p1**2*p2**2)).sum()
        right = (V*(slope(psi)**2/2+g/2*psi**4+psi**2*(slope(t)**2/2+s*g*psi**2*np.sin(2*t)**2/4))).sum()
        worst = max(worst, abs(left/right-1))
check("energy of two kinds = energy of one kind with the same total density + cost of the turn from one kind to the other", worst < 1e-5,
      f"15 random states, worst error {worst:.0e}; gravity sees only the total")

print("--- 2. Round or two faces ---")


def compare(d, gn, s, shells, tries):
    X, many = EDGE[d], EDGE[d]**d*sphere(d)/d/(sphere(3)*pi**3/3)
    A, g, dt = Shells(d, 1.5*X, shells), gn*many, 20/gn
    one = np.sqrt(np.maximum(1-(A.r/X)**2, 0))+.02*np.exp(-A.r/X)
    one, _, E1 = A.settle(one/np.sqrt(A.V@one**2), 0*one+1e-30, g, 0., 3000, dt)
    # two faces: psi from the one-kind drop, tan(t) = exp(-z / w), z = height. Mirror symmetric, so equal numbers
    z = (np.arange(400)+.5)*A.r[-1]/400                          # upper half, doubled below
    rho = (np.arange(300)+.5)*A.r[-1]/300
    disc = sphere(d-1)*rho**(d-2)*A.r[-1]/300
    dens = np.interp(np.sqrt(z[:, None]**2+rho[None]**2), A.r, one**2, right=0.)
    a1, a2 = dens@disc, dens**2@disc
    cost = lambda x: 2*(z[1]-z[0])*((a1/8/np.exp(2*x)+s*g*a2/4)/np.cosh(z/np.exp(x))**2).sum()
    w = minimize_scalar(cost, bounds=(np.log(.02*X), np.log(2*X)), method="bounded")
    # round: core and shell from either side, mixed, waves
    starts = [np.arctan(np.exp((A.r-c)/.1/X)) for c in (.6*X, .8*X)]+[np.full(shells, pi/4)+.05*np.cos(k*A.r/X*pi) for k in (1, 2, 3)]
    E = []
    for t in starts[:tries]:
        p1, p2 = one*np.cos(t), one*np.sin(t)
        p1, p2 = p1*np.sqrt(.5/(A.V@p1**2)), p2*np.sqrt(.5/(A.V@p2**2))
        E.append(A.settle(p1, p2, g, s, 3000, dt)[2]-E1)
    return E1, min(E), max(E), w.fun, np.exp(w.x)/X


gain, grid = [], []
for d in (3, 4, 5):
    for gn, s in ((1e3, .5), (1e3, 2.), (4e3, .5)):
        E1, lo, hi, faces, w = compare(d, gn, s, 150, 5)
        _, lo2, _, faces2, _ = compare(d, gn, s, 100, 1)
        gain.append(1-faces/lo)
        grid.append(abs(faces/lo-faces2/lo2))
        assert hi-lo < 1e-3*lo and E1+faces < 0
        print(f"     d = {d}, g N = {gn:g} (scaled), s = {s}: one kind E = {E1:.2f}; extra cost, lowest round {lo:.3f}, "
              f"two faces at most {faces:.3f}, ratio {faces/lo:.3f} (coarser net {faces2/lo2:.3f}), wall {w:.2f} of the radius")
check("the lowest state of two kinds is not round, in d = 3, 4 and 5: the drop faces a way", min(gain) > 0 and all(a > 5*b for a, b in zip(gain, grid)),
      f"two faces save {min(gain):.0%} to {max(gain):.0%} at least; all five round starts end alike; the net changes the ratio by at most {max(grid):.4f}")

print("--- 3. Places that touch ---")
triples = 0
for d in (2, 3, 4, 5):
    cells = list(product(range(3), repeat=d))
    near = {c: {tuple(np.add(c, e)) for i in range(d) for e in ([0]*i+[k]+[0]*(d-1-i) for k in (1, -1))} for c in cells}
    triples += sum(c in near[b] for a in cells[:81] for b, c in combinations(near[a], 2) if b in near)
check("cubes that share a side: no three of them all touch each other, in d = 2 to 5", triples == 0,
      "odd and even places alternate, so this is so for all d; places that meet at a corner only are then counted as not touching")
print(f"\nALL {len(checks)} CHECKS PASS")
