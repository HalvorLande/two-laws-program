"""Sprint 21, turn 7 (Opus). G1: merging bounds ALL loads together, with no premise that compares loads.

c(q) >= 0 is the unknown factor in the ways of a hole with load q: N(M,q) = c(q) exp(4 pi M^2).
Merging two holes, nothing lost:  sum_{a+b=Q} c(a) c(b) <= K c(Q),  K = exp(8 pi M^2 + U).
Claim: sum_q c(q) <= 2 K if loads run over [-N,N] and c(q) = c(-q). The c(q) may differ in any way.
Then the audit of the exterior budget U: which ball, which time, and what it is worth in units of b.

Run: python -B -X utf8 -W error verification/probes_opus/s21_t007_merge_and_shrink.py [seed]
"""
import sys
from math import exp, log, pi, sqrt

import numpy as np
from scipy.optimize import brentq, minimize

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
checks = []


def check(label, ok, detail=""):
    if not ok:
        raise AssertionError(f"FAILED: {label} [{detail}]")
    checks.append(label)
    print(f"[PASS] {label}  [{detail}]")


def interval_ratio(c, w=None):
    """sum(c)/K on loads -N..N; pairs whose sum leaves the range are not used.
    With w: the exterior carries load j with weight w(j), summing to one."""
    N = len(c)//2
    left = np.convolve(c, c)[N:-N]
    right = c if w is None else np.convolve(c, w)[len(w)//2:-(len(w)//2)]
    return c.sum()/np.max(left/right)


print("--- 1. All loads together ---")
worst = 0
for _ in range(4000):                                   # loads that close up (mod n)
    n = rng.integers(2, 40)
    c = np.exp(rng.normal(0, rng.uniform(.1, 6), n))
    cc = np.real(np.fft.ifft(np.fft.fft(c)**2))
    if (cc <= 0).any():
        continue
    K = max(sum(c[a]*c[(Q-a) % n] for a in range(n))/c[Q] for Q in range(n))
    worst = max(worst, c.sum()/K)
check("loads mod n, any c: sum c <= K", worst <= 1+1e-9, f"largest sum/K = {worst:.6f}")

worst = 0
for _ in range(6000):                                   # loads -N..N, mirror symmetric
    N = rng.integers(1, 30)
    h = np.exp(rng.normal(0, rng.uniform(.1, 6), N+1))
    c = np.r_[h[:0:-1], h]
    worst = max(worst, interval_ratio(c))
best = 0
for N in (1, 2, 3, 5, 8):
    for _ in range(6):
        f = lambda x: -interval_ratio(np.exp(np.r_[x[:0:-1], x]))
        r = minimize(f, rng.normal(0, 1, N+1), method="Nelder-Mead", options=dict(maxiter=1500, xatol=1e-7, fatol=1e-10))
        best = max(best, -r.fun)
check("loads -N..N with c(q)=c(-q), else any c: sum c <= 2K", max(worst, best) < 2,
      f"random {worst:.4f}, searched for the worst {best:.4f}; N=1 exactly (1+sqrt 2)/2 = {(1+sqrt(2))/2:.4f}")

least = 1.
for N in (1, 4, 20):                                    # the step of the proof
    p = np.exp(rng.normal(0, 3, (500, N+1)))
    p = np.concatenate([p[:, :0:-1], p], axis=1)
    p /= p.sum(1, keepdims=True)
    q = np.arange(-N, N+1)
    inside = np.abs(q[:, None]+q[None]) <= N
    least = min(least, np.einsum("ij,jk,ik->i", p, inside, p).min())
check("at least half of all pairs have a sum inside the range", least >= .5-1e-12, f"least share in 1500 symmetric spreads {least:.6f}")

e = 1e-6
check("the mirror premise is needed: without it sum/K has no limit",
      interval_ratio(np.array([e, 1, 1/e])) > 1e5, f"sum/K = {interval_ratio(np.array([e, 1, 1/e])):.3g}")

worst = 0
for _ in range(4000):                                   # radiation may carry loads
    N = rng.integers(2, 25)
    h = np.exp(rng.normal(0, rng.uniform(.1, 4), N+1))
    w = np.exp(rng.normal(0, 2, 2*rng.integers(1, 4)+1))
    worst = max(worst, interval_ratio(np.r_[h[:0:-1], h], w/w.sum()))
check("radiation that carries loads changes nothing: sum c <= 2K", worst < 2, f"largest sum/K = {worst:.4f}")

# Loads that are kinds and not numbers: fusion N_ab^c from characters. Way count of kind r: d_r c_r.
tables = {
    "S3": (np.array([1, 3, 2]), np.array([[1, 1, 1], [1, -1, 1], [2, 0, -1]], complex)),
    "Q8": (np.array([1, 1, 2, 2, 2]), np.array([[1, 1, 1, 1, 1], [1, 1, 1, -1, -1], [1, 1, -1, 1, -1],
                                                 [1, 1, -1, -1, 1], [2, -2, 0, 0, 0]], complex)),
}
for name, (size, chi) in tables.items():
    order = size.sum()
    F = np.rint(np.real(np.einsum("ax,bx,cx,x->abc", chi, chi, chi.conj(), size))/order)
    d = np.real(chi[:, 0])
    worst = 0
    for _ in range(3000):
        c = np.exp(rng.normal(0, rng.uniform(.1, 5), len(d)))
        worst = max(worst, (d*c).sum()/np.max(np.einsum("a,b,abc->c", c, c, F)/c))
    check(f"loads that fuse like the kinds of {name}: sum d c <= K", worst <= 1+1e-9, f"largest {worst:.6f}")

print("--- 2. What is left of the drift ---")
# If S = A/4 + lam*log A + const(q), only the drift from M to 2M at ONE load counts: lam*log 4.
for lam in (-1.5, 1.5, 5):
    print(f"   lam={lam:5}: {lam*log(4):6.2f} nats = {lam*log(4)/(9*pi):6.3f} units of b at M=3")
check("a logarithm in the entropy costs under 0.25 units of b at M=3 for |lam| <= 5", 5*log(4)/(9*pi) < .25)

print("--- 3. The exterior budget: which ball, which time ---")


def U(M, r=100., eta=1., g=4):
    A = g*pi**2*(4*pi/3)*(r*M)**3/90
    beta, E = 8*pi*M*(2-eta), 2*M*eta
    t = max(beta, (3*A/E)**.25)
    return (t-beta)*E + A/t**3


for r in (100, 300, 1000):
    print(f"   ball {r:5} M: U/(pi M^2) at M = 1, 3, 10, 30, 100:",
          "  ".join(f"{U(M, r)/(pi*M*M):9.4g}" for M in (1, 3, 10, 30, 100)))
check("no cap on what is radiated, ball 100 M: 4.1 units of b at M=3", abs(U(3)/(9*pi)-4.094) < .01,
      f"{U(3)/(9*pi):.3f}")
check("if at most half the weight is radiated (the hole that comes out has mass M or more): 1.2 units at M=3",
      abs(U(3, eta=.5)-115.7407/1.5**3) < .01, f"{U(3, eta=.5):.2f} nats = {U(3, eta=.5)/(9*pi):.3f} units")
check("for large M it goes with the cube of the ball", abs(U(1e4, 1000)/U(1e4)-1000) < 1e-6 and U(1e4, 1000)/(pi*1e8) < 1e-3)


def fall_time(D):   # two masses M from rest at distance D (units of M), Newton
    return pi/4*D**1.5


D = brentq(lambda x: fall_time(x)-100, 1, 100)
check("a ball of 100 M holds the light of the whole fall only from D < 26 M", 25 < D < 26,
      f"D = {D:.1f} M; from 100 M the fall lasts {fall_time(100):.0f} M")

alpha = 1/137.036
g_atom = 1e-21*sqrt(4*pi*alpha)
need = log(sqrt(2*pi)/g_atom)
print(f"   the atom needs b pi M^2 (+U) = {need:.2f}")
bare = 2*sqrt((need-log(2))/(12*pi))
full, half = (2*brentq(lambda M: 12*pi*M*M+U(M, eta=h)+log(2)-need, 1e-3, 5) for h in (1, .5))
check("free fall, 12 pi M^2 + U + log 2: for the atom the laws must hold down to 1 to 3 Planck lengths",
      1 < full < half < bare < 2.4,
      f"radius {bare:.2f} without the budget, {half:.2f} if at most half is radiated, {full:.2f} with no cap (ball 100 M)")

print("--- 4. Audit of s21_t006, part 1A ---")


def cube(t, nmax, L=10., g=4):
    n = np.arange(1, nmax+1, dtype=float)
    s = (n[:, None]**2+n[None]**2)
    return sum(-g*np.log1p(-np.exp(-t*pi/L*np.sqrt(s+k*k))).sum() for k in n)


A = 4*pi**2*1000/90
a40, a120, a160 = (cube(.4, k) for k in (40, 120, 160))
check("the printed value at t=0.4 is a sum cut off at 40 and 6 % too small; the bound still holds",
      abs(a40-5804.53) < .01 and abs(a160-a120) < 1e-4*a160 and abs(1-a40/a160-.06) < .005 and a40 < a160 < A/.4**3,
      f"40 modes a side {a40:.2f}, 120: {a120:.2f}, 160: {a160:.2f}, bound {A/.4**3:.2f}")

print(f"\n{len(checks)}/{len(checks)} checks passed")
