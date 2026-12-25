"""S14 T2. Independent checks of 001. Parameters and source links in 002_astra.md."""
from math import exp, expm1, log, sqrt, isclose, pi
from pathlib import Path
import re
import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import minimize_scalar

rows = {}
for line in (Path(__file__).resolve().parents[2] / "docs/toe_sprint8_2026_12/frozen_s8/1_chain.md").read_text(encoding="utf8").splitlines():
    if line.count("|") >= 8 and re.match(r"^\| \w+( \*)? \|", line) and not line.startswith("| Id "):
        k, _, _, deps, cond, *_ = line.strip("|").split("|")
        rows[k.split()[0]] = (set(deps.split()), cond)
def closure(seeds):
    while True:
        more = {k for k, (parents, _) in rows.items() if parents & seeds} - seeds
        if not more:
            return seeds
        seeds |= more
need = closure({k for k, (_, c) in rows.items() if "(E)" in c})
counts = [len(rows), len(need)] + [len(closure({k}))-1 for k in ("H","rel","J2")]
print("graph, E, strict dependants H/rel/J2", counts, "outside H", need-closure({"H"}))
assert counts == [79,48,46,35,36]

# Uniform mixed network. One Bell pair per unordered pair of sites and
# one mixed qubit per site. Count boundary links directly for each cut.
L = 12
for side in [False, True]:
    S = []
    for n in range(L+1):
        A = {j for j in range(L) if (j < n) == side}
        S.append(len(A) + sum(i in A and j not in A for i in range(L) for j in range(L)))
    assert all(x-2*y+z == -2 for x,y,z in zip(S,S[1:],S[2:]))
print("mixed uniform cut, both curvatures -2 bits/site^2")
# Stationary area at t=0, de Sitter a=lambda=exp(t) in H=1 units.
h = 1e-4
for sign in [-1,1]:
    flux = lambda l: sign*l**-4
    assert abs((flux(1+h)-flux(1-h))/(2*h)+4*sign) < 1e-6
C = 3*.1*.7
print("printed proxy", C/9, "affine volume proxy", C/12)
for N in [4.8, 6., 8.]:
    slope = N/expm1(N)
    f = lambda l: C*(log(l)-slope*(l-1))
    peak = -minimize_scalar(lambda l:-f(l), bounds=(1.,exp(N)), method="bounded").fun
    assert abs(f(exp(N))) < 1e-12 and abs(peak-f(1/slope)) < 1e-12
    print("finite interval", N,"peak above chord",peak,"terminal slope", C*(exp(-N)-slope))
    if N == 6:
        assert peak < 1 < C*N

# Flat closure including radiation. First four imported from 001, last from Dovekie table.
fits = [(.353,-.42,-1.75),(.3114,-.838,-.62),(.3275,-.667,-1.09),(.3191,-.752,-.86),(.313,-.803,-.72)]
for m,w0,wa in fits:
    r = 9e-5
    ac = (1+w0+wa)/wa
    def parts(a):
        w = w0+wa*(1-a)
        d = (1-m-r)*a**(-3*(w0+wa))*exp(3*wa*(a-1))
        den = m+r/a+d
        return (1+w)*d/den, (m+4*r/(3*a)+(1+w)*d)/den, a**3/den
    # d/m increases with a as w<0. Bound negative contribution in each bin
    # by |1+w(left)| d(right), covering the entire past incl. a -> 0.
    for i in range(100):
        a = ac*(i+1)/100
        d = (1-m-r)*a**(-3*(w0+wa))*exp(3*wa*(a-1))
        assert m+wa*(ac-a+ac/100)*d > 0
    p,t = (minimize_scalar(lambda a: parts(a)[j],bounds=(1e-6,1),method="bounded").fun for j in [0,1])
    t = min(t,parts(1)[1])
    bill = quad(lambda a: -3*parts(a)[0]*parts(a)[2]/a,0,ac)[0]
    print("cross, min total, min part, proxy integral",*(round(x,6) for x in [1/ac-1,t,p,bill]))
    assert .4<t<.6 and -.066<p<-.03 and .018<bill<.027

HY = 67400/3.08567758149e22*31557600
M = 2.435323e27
u = sqrt(3*.69*.1)
b = 1/sqrt(40000+1.5)
q = b*b/2
gamma = (1-q)/(1+q)
assert isclose(gamma,40001/40002,abs_tol=1e-15)
assert isclose(6*.69*.1*(1-gamma)/(1+gamma), (b*u)**2)
print("Cassini benchmark b, 1-gamma, Gdot/yr, LLR slopes",b,1-gamma,b*u*HY,1e-13/(u*HY),24.2e-15/(u*HY))
for slope in [0, 1+q, -1]:
    def logG(x):
        return -b*x-slope*x*x/2+log(1+(b+slope*x)**2/2)
    fd = (logG(h)-logG(-h))/(2*h)*u/(1-b*u/2)
    exact = b*u*(-1+slope/(1+q))/(1-b*u/2)
    assert abs(fd-exact) < 3e-10
    print("d beta/dx, drift/H_J, ratio to leading", slope,exact,abs(fd)/(b*u))
    if slope == -1:
        assert abs(fd)>1.99*b*u
# A regular constant beta history on 0<=z_J<=1, constructed via EF Raychaudhuri.
# y=-ln a_E, dx/d ln a_E=u(y), ln a_J=-y-b*x/2.
b = .0048
speed = lambda y: .05+1.65*y
def rhs(y,Y):
    x,E2 = Y
    return [-speed(y), .93*exp(3*y-b*x/2)+speed(y)**2*E2]
def endpoint(y,Y):
    return y+b*Y[0]/2-log(2)
endpoint.terminal = True
s = solve_ivp(rhs,(0,1),(0.,1.),events=endpoint,max_step=.001,rtol=1e-11,atol=1e-13)
assert s.status == 1
x,E2 = s.y
V = 3*E2 - .93*np.exp(3*s.t-b*x/2)-speed(s.t)**2*E2/2
drift = b*speed(0)*HY/(1-b*speed(0)/2)
ratio = expm1(-b*x[-1])
print("constant b example, drift, min V, mu(1)-1", drift, min(V),ratio)
assert drift<24.2e-15 and min(V)>0 and ratio>.002
dphi = u*M*(HY/31557600)*6.582119569e-16
phase = dphi/M/1.973269804e-7
print("1m phase, curvature, nat, disformal B=1/TeV^4",phase,phase**2,4*pi*pi/15*(dphi/1.973269804e-7**2)**2,dphi**2/2e48)
print("axial scales GeV (1/Lambda)",2*.000511/1.3e-13,2*.938/6e-10)
assert 3e-27<phase<4e-27
print("PASS")
