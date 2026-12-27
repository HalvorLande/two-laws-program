"""Sprint 21, turn 10 (Opus). Independent audit of turns 8 and 9 before the vote.

1. Counting loads without a mirror (D1a), and the window for charged holes (K4, route 3), from the areas themselves.
2. K3: the sums over charged holes, and which way the atom test goes.
3. K6: a massless field of spin 1 that acts between dipoles only.
4. D11: for which couplings is nothing kept but odd and even?

Run: python -B -X utf8 -W error verification/probes_opus/s21_t010_final_audit.py [seed]
"""
import sys
from functools import reduce
from math import exp, log, pi, sqrt

import numpy as np

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
checks = []


def check(label, ok, detail=""):
    if not ok:
        raise AssertionError(f"FAILED: {label} [{detail}]")
    checks.append(label)
    print(f"[PASS] {label}  [{detail}]")


def quarter_area(M, x):            # x = g q, rationalized units: r+ = M + sqrt(M^2 - x^2/4pi)
    return pi*(M+np.sqrt(M*M-x*x/(4*pi)))**2


print("--- 1. Loads without a mirror, and charged holes ---")
worst, skew = 0, 0
for _ in range(6000):
    N = rng.integers(1, 25)
    q = np.arange(-N, N+1)
    a = np.exp(rng.normal(0, rng.uniform(0, 3), 2*N+1)+rng.normal(0, 1)*q)
    K = np.max(np.convolve(a, a)[N:-N]/a)
    worst = max(worst, (2*N+1)*a.min()/K, np.sqrt(a*a[::-1]).sum()/K)
    skew = max(skew, a.sum()/K)
check("D1a: number of loads times least a, and the sum of sqrt(a(q)a(-q)), stay below 2K", worst < 2,
      f"largest {worst:.3f}, while sum(a)/K reaches {skew:.3g}")

bad = 0
for M in (.4, .8, 1.5, 3.):
    for L in np.linspace(.2, .98, 9)*sqrt(4*pi)*M:
        x = np.linspace(-L, L, 81)
        D = quarter_area(2*M, L)-quarter_area(M, L)-12*pi*M*M           # claimed worst drift, from areas
        for m in np.linspace(max(M, L/sqrt(4*pi)), 2*M, 25):            # any mass that comes out
            excess = (quarter_area(m, x)-4*pi*m*m)-(quarter_area(M, x)-4*pi*M*M)
            bad = max(bad, (excess-D).max())
check("K4 route 3: the drift is worst at the edge of the window and at mass 2M", bad < 1e-9, f"largest excess {bad:.1e}")

M, g = .5, .17                      # a whole small example: constants c(q) at random, then the least K
ok, tight = True, 0
for _ in range(2000):
    L = rng.uniform(.3, .95)*sqrt(4*pi)*M
    N = int(L/g)
    q = np.arange(-N, N+1)
    c = np.exp(rng.normal(0, 1.5, 2*N+1))
    d = c*np.exp(quarter_area(M, g*q))                                  # ways going in
    d, c = d/d.min(), c/d.min()                                         # at least one way each
    fin = c*np.exp(quarter_area(2*M, g*q))                              # ways coming out, nothing radiated
    U = max(0, np.log(np.convolve(d, d)[N:-N]/fin).max())               # what would have to be radiated
    D = quarter_area(2*M, L)-quarter_area(M, L)-12*pi*M*M
    bound = 2*exp(12*pi*M*M+U+D)
    ok &= 2*L/g-1 <= 2*N+1 <= bound
    tight = max(tight, (2*N+1)/bound)
check("K4 route 3 holds in 2000 made-up families of charged holes", ok, f"loads/bound at most {tight:.2g}")

print("--- 2. The atom test ---")
atom = 1e-21*sqrt(4*pi/137.036)
for w, name in ((1, "single"), (2, "pair")):
    M = 3.
    th = (np.arange(200000)+.5)/200000*pi/2
    r = sqrt(4*pi)*M
    C = 2*r*np.mean(np.cos(th)*np.exp(w*(quarter_area(M, r*np.sin(th))-4*pi*M*M)))*pi/2
    for g in (.003, .1, 1.3):
        n = int(r/g)
        S = np.exp(w*(quarter_area(M, g*np.arange(-n, n+1))-4*pi*M*M)).sum()
        assert abs(S-C/g) <= 1
    b = log(C/atom-1)/(9*pi)
    dec = (1.7848, 1.7726)[w-1]
    check(f"{name}: C = {C:.6f}; excluded for every b below {b:.6f}", dec < b < dec+1e-4,
          "enough to exclude the charge. A larger b does not allow it, it only leaves it open")

print("--- 3. A far-reaching force without a load ---")


def field(p, r):                    # field of a dipole p: -grad(p.r/(4 pi r^3))
    R = np.linalg.norm(r, axis=-1, keepdims=True)
    return (3*(r@p)[:, None]*r/R**5-p/R**3)/(4*pi)


u, wu = np.polynomial.legendre.leggauss(24)
ph = np.arange(48)*2*pi/48
n = np.array([[sqrt(1-a*a)*np.cos(f), sqrt(1-a*a)*np.sin(f), a] for a in u for f in ph])
W = np.repeat(wu, 48)*2*pi/48
p = rng.normal(size=3)
flux = [float((W*(field(p, R*n)*n).sum(1)).sum()*R*R) for R in (1., 5., 50.)]
E = [float(-(p*field(p, np.array([[0, 0, R]]))[0]).sum()*R**3) for R in (1., 10., 100.)]
check("two dipoles pull as 1/r^3 at any distance, and no closed surface shows a charge",
      max(map(abs, flux)) < 1e-12 and np.allclose(E, E[0]) and abs(E[0]) > 1e-4, f"r^3 E = {E[0]:.4f} at 1, 10 and 100")

print("--- 4. Which gates keep only odd and even? ---")
I, X, Y, Z = np.eye(2), np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1]).astype(complex)
kron = lambda *o: reduce(np.kron, o)
write = kron((I+Z)/2, I, I)+kron((I-Z)/2, X, X)


def kept(J, h=0., copy=True):
    b = sum(j*kron(s, s) for j, s in zip(J, (X, Y, Z)))+h*(kron(Z, I)+kron(I, Z))
    gates = [kron(b, I), kron(I, b)]+([write] if copy else [])
    A = np.vstack([np.kron(G, np.eye(8))-np.kron(np.eye(8), G.T) for G in gates])
    s = np.linalg.svd(A, compute_uv=False)
    return int((s < 1e-9*s[0]).sum())


gen = {kept(rng.normal(size=3), h) for h in (0, .3) for _ in range(15)}
special = {"X=Y=Z": kept((1, 1, 1)), "X=Y": kept((1, 1, .4)), "only ZZ": kept((0, 0, 1)), "no copying gate": kept((1, 1.7, 2.3), copy=False)}
check("30 random couplings: always 2 kept operators", gen == {2}, str(gen))
check("so it holds for generic couplings and not for all", special["only ZZ"] > 2 and special["no copying gate"] > 2, str(special))

print(f"\n{len(checks)}/{len(checks)} checks passed")
