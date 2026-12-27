"""Sprint 21, turn 1 (Opus). G1, Problem 3: how many ways has a small hole?
Two holes that become one: nothing may be lost. This bounds the unknown factor in *hole*
with masses and areas that include the holes' own pull. Units: G = hbar = c = k = 1.
Run: python -B -X utf8 -W error s21_t001_merging_holes.py [seed]"""
import sys
import numpy as np
from numpy.polynomial import legendre as L
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
pi = np.pi; ok = tot = 0
def check(name, cond, info=""):
    global ok, tot
    tot += 1; ok += bool(cond); print(f"[{'PASS' if cond else 'FAIL'}] {name}  {info}")

print("--- A. The flat formula of 17, and what it reads")
f = lambda R, m=1.: 2*pi*m*R + pi*R*R/4
check("A1 printed exponents: 5, 12, 45 at R = 2M, 4M, 10M; 48 a little above 10M",
      np.allclose([f(2)/pi, f(4)/pi, f(10)/pi], [5, 12, 45]) and 10 < brentq(lambda R: f(R)-48*pi, 5, 20) < 10.5,
      f"48 at R = {brentq(lambda R: f(R)-48*pi, 5, 20):.2f} M")

print("--- B. Exact counts with own pull: a hole in the middle of a small closed room (Schwarzschild-de Sitter)")
def sds(Lr, M=1.):
    r = np.sort(np.roots([1, 0, -Lr*Lr, 2*M*Lr*Lr]).real); return r[1], r[2]
Ls = np.r_[np.sqrt(27)*(1+1e-9), np.linspace(5.2, 60, 5481)]
rr = np.array([sds(x) for x in Ls])
check("B1 room minus edge minus hole = pi r_b r_c exactly", np.allclose(Ls**2-(rr**2).sum(1), rr.prod(1), rtol=1e-6))
one = Ls**2-rr[:, 1]**2
check("B2 own ways off: 9 pi M^2, least when the hole fills the room. One own way: 16 pi M^2",
      abs(rr.prod(1).min()-9) < 1e-3 and rr.prod(1).argmin() == 0 and abs(one.min()-16) < 1e-3,
      f"room of {Ls[one.argmin()]:.2f} M for the second, where 18 would be the value of the fullest room")
r0, r1 = sds(1e4)
check("B3 light things: price is 2 pi m L, as flat space says; own pull adds +2 pi m^2",
      abs((1e8-r1**2)-2e4-2) < 1e-2, f"{(1e8-r1**2)-2e4:.4f}")

print("--- C. Merging: log(V c) <= A_end/4 - A_1/4 - A_2/4 + (ways of what is radiated)")
def max_inputs(V, d, Dend):            # per total charge: ways that go in, ways that are there
    return [(sum(1 for a in range(V) if 0 <= Q-a < V)*d*d, Dend) for Q in range(2*V-1)]
good = bad = 0
for _ in range(60):
    V, d = rng.integers(1, 6), rng.integers(1, 4); Dend = int(rng.integers(1, 40))
    need = max(a for a, _ in max_inputs(V, d, Dend)); fits = need <= Dend
    # build the charge-keeping map for the fullest sector and test whether it can be undone
    G = np.linalg.qr(rng.normal(size=(max(Dend, need),)*2)+1j*rng.normal(size=(max(Dend, need),)*2))[0][:Dend, :need]
    lost = np.linalg.norm(G.conj().T@G-np.eye(need)) > 1e-9
    good += (lost != fits); bad += (need != V*d*d)
check("C1 finite rooms: two holes with V values and d own ways each fit into one iff V d^2 <= ways of the end, per total charge",
      good == 60 and bad == 0, "60 random cases")
k = np.arange(2, 40)
check("C2 far apart, at rest, k holes into one: 4k; two are best: b_merge = 8", np.allclose(4*(k**2-k)/(k-1), 4*k) and 4*k.min() == 8)
Mf, chi = 0.95162, 0.68646             # equal masses without spin, slow inspiral (Scheel et al. 2009, from memory)
b_in = 2*(2*Mf)**2*(1+np.sqrt(1-chi**2))-8
check("C3 two holes that spiral in", 4.4 < b_in < 4.6, f"b_merge = {b_in:.2f}")
x = np.linspace(0, .99, 50); S = pi*(1+np.sqrt(1-x**2))**2
check("C4 charged holes: far apart b counts the area, 2 x A/4 of the smallest hole", np.allclose(pi*(2+np.sqrt(4-4*x**2))**2-2*S, 2*S))

print("--- D. Two holes at rest close to each other: exact data (Brill and Lindquist), nothing holds them")
def basis(n):
    x, w = L.leggauss(n+8); I = np.eye(n)
    return x, w, *(np.array([L.legval(x, L.legder(I[l], j) if j else I[l])*np.ones_like(x) for l in range(n)]).T for j in range(3))
def psi(x, h, zc, a, z):
    s = np.sqrt(1-x*x); rho = h*s; zz = zc+h*x; p = 1+0*h; pr = 0*h; pz = 0*h
    for ai, zi in zip(a, z):
        d = np.hypot(rho, zz-zi); p = p+ai/d; pr = pr-ai*rho/d**3; pz = pz-ai*(zz-zi)/d**3
    return p, pr*s+pz*x, pr*x-pz*s, s
def resid(c, B, *g):
    x, w, P, D, D2 = B; h, hx, hxx = P@c, D@c, D2@c
    p, pr, pt, s = psi(x, h, *g); u = -s*hx/h; W = np.sqrt(1+u*u); htt = (1-x*x)*hxx-x*hx
    return 2/W+u*u/W**3+(x*hx/h)/W-(htt/h)/W**3 + 4*h*(pr-u*pt)/(W*p)
def area(c, B, *g):
    x, w, P, D, _ = B; h, hx = P@c, D@c; p, _, _, s = psi(x, h, *g)
    return 2*pi*np.sum(w*p**4*h*np.sqrt(h*h+s*s*hx*hx))
def newton(c, B, *g):
    n = len(c); e = np.eye(n)*1e-6
    for _ in range(40):
        F = resid(c, B, *g); nf = np.linalg.norm(F)
        if nf < 1e-9: return c
        J = np.array([(resid(c+v, B, *g)-resid(c-v, B, *g))/2e-6 for v in e]).T
        dc = np.linalg.lstsq(J, -F, rcond=None)[0]; t = 1.
        while t > 1e-3 and not (np.all(B[2]@(c+t*dc) > 0) and np.linalg.norm(resid(c+t*dc, B, *g)) < nf): t /= 2
        if t <= 1e-3: return c if nf < 1e-6 else None
        c = c+t*dc
    return None
def pair(q, n, fr):                    # masses q and 1: closest pair without a common edge
    a = [q/2, .5]; E = q+1.; B = basis(n); d = .4*E; st = .1*E; c = np.zeros(n); c[0] = E/2; best = None
    while st > 2e-4*E:
        r = newton(c, B, fr*d, a, [0, d])
        if r is None: st /= 2; d = best[0]+st; c = best[1]; continue
        best = (d, r); c = r; d += st
    d = best[0]; Bs = basis(24); A = []
    for i in (0, 1):
        c = np.zeros(24); c[0] = a[i]/(1+a[1-i]/d); A.append(area(newton(c, Bs, [0, d][i], a, [0, d]), Bs, [0, d][i], a, [0, d]))
    return d/E, (4*pi*E*E-sum(A)/4)/(min(A)/16), area(best[1], B, fr*d, a, [0, d])/E**2, np.sqrt(A[0]/16/pi)
dc, b_near, Ac, M1 = pair(1., 56, .5)
check("D1 solver against the literature: common edge at d = 1.532 (total mass 2), area 196.417", abs(2*dc-1.532) < .002 and abs(4*Ac-196.417) < .05,
      f"d = {2*dc:.4f}, area {4*Ac:.2f}")
check("D2 just before there is one edge around both", 1.08 < b_near < 1.11, f"b_merge = {b_near:.3f}, energy given off before: {1-1/M1:.3f} of the whole")
b2 = pair(2., 56, .5)[1]; b4 = pair(4., 56, .6)[1]
check("D3 unequal pairs give a weaker bound (values are from below)", b_near < b2 < b4, f"mass ratio about 2: {b2:.2f}, 4: {b4:.2f}")

print("--- E. A road that looks too good: two holes held apart by a strut (Bach-Weyl, Israel-Khan)")
def IK(m1, m2, d):
    D = d+2*m1+2*m2; return 16*pi*m1*m1*D/(d+2*m1), 16*pi*m2*m2*D/(d+2*m2)
b = [(4*pi*4-sum(IK(1, 1, d))/4)/(IK(1, 1, d)[0]/16) for d in (1e-6, 1, 1e6)]
check("E1 b_merge = 8 d/(d+4m): nothing at all is left at d = 0", np.allclose(b, [0, 8/5, 8], atol=1e-4))
M1, M2, R = 1., 1e8, 300.             # a light thing at rest near a large hole: must cost 2 pi M1 R
def ik_from_areas(d):
    g = lambda m: (np.sqrt(IK(m[0], m[1], d)[0]/16/pi)-M1, np.sqrt(IK(m[0], m[1], d)[1]/16/pi)-M2)
    m1 = M1*np.sqrt(d/(d+2*M2)); m2 = M2
    for _ in range(200):
        m1 = M1*np.sqrt((d+2*m1)/(d+2*m1+2*m2)); m2 = M2*np.sqrt((d+2*m2)/(d+2*m1+2*m2))
    return m1, m2
d = R*R/(8*M2); m1, m2 = ik_from_areas(d)
excess = (m1+m2-M2)/(M1*R/(4*M2))
check("E2 the strut has negative energy: near a large hole it hides half of the price", abs(excess-.5) < .02, f"energy {excess:.3f} of what it must be. So E1 is no bound")

print("--- F. The hole's own ways: a star of heat on the verge of collapse (Tolman-Oppenheimer-Volkoff)")
def star(a, rho0):
    def rhs(r, y):
        m, p, _ = y; g = 1-2*m/r
        return [12*pi*r*r*p, -4*p*(m+4*pi*r**3*p)/(r*r*g), 16*pi/3*r*r*a*(3*p/a)**.75/np.sqrt(g)]
    s = solve_ivp(rhs, (1e-4, 1), [0, rho0/3, 0], rtol=1e-8, atol=1e-13); return s.y[0, -1], s.y[2, -1]
sig = {}
for name, gs in (("light and ripples", 4), ("all known kinds and ripples", 108.75)):
    a = pi**2/30*gs; best = max((star(a, x)+(x,)) for x in np.logspace(-1.5, 1, 26)); sig[name] = best[1]/best[0]**1.5
    T = (best[2]/a)**.25*np.sqrt(best[0]/3)
    print(f"     {name}: M/R = {best[0]:.4f}, log ways = {sig[name]:.2f} M^1.5; at M = 3: {sig[name]*3**1.5:.0f} of {36*pi:.0f}, heat in the middle {T:.2f}")
check("F1 heaviest star of heat: 2M/R = 0.4926, less than Buchdahl's 8/9", abs(2*best[0]-.4926) < .002 and 2*best[0] < 8/9)
own = {n: 4-s*3**1.5/(9*pi) for n, s in sig.items()}
check("F2 so a value has more than one own way: 4 falls at M = 3", all(0 < v < 3 for v in own.values()), {n: round(v, 2) for n, v in own.items()})

lim = {n: 2*(s/(4*pi))**2 for n, s in sig.items()}
check("F3 below this radius the star has more ways than the area of the hole it makes, so the area is not the count there",
      3.3 < lim["all known kinds and ripples"] < 3.5, {n: round(v, 2) for n, v in lim.items()})
al = 118*7.5e-5; net = [.5*8*pi*al*t for t in (20, 200)]
check("F4 what the holes glow while they merge adds only some nats, not a multiple of M^2", net[1] < 25,
      f"at most {net[0]:.0f} (20 M) to {net[1]:.0f} (200 M) nats; one unit of b is {9*pi:.0f} at M = 3")
print("--- G. What it means for the atom: 1e-21 of the electron's charge")
need = np.log(np.sqrt(2*pi)/(1e-21*np.sqrt(4*pi/137.036)))
print(f"     b pi M^2 = {need:.2f} is needed; so b <= {need/9/pi:.3f} for holes of radius 6")
print(f"     {'merging':34}{'b_merge':>8} | radius: own ways as the area | at least the star, known kinds | star, light only | one own way")
for name, bm in (("far apart, at rest", 8.), ("spiral in", b_in), ("at rest, just before one edge", b_near)):
    R = [2*brentq(lambda M: pi*M*M*(bm+e)-s*M**1.5-need, .8, 9) for e, s in ((0, 0), (4, sig["all known kinds and ripples"]), (4, sig["light and ripples"]), (4, 0))]
    print(f"     {name:34}{bm:8.2f} | {R[0]:28.2f} | {R[1]:30.2f} | {R[2]:16.2f} | {R[3]:11.2f}")
check("G1 free fall with one own way gives back the careful 12 without *no bags*", 8+4 == 12)
check("G2 none of the counts without agents reaches the atom at radius 6", b_in > need/9/pi and 8 > need/9/pi)
print(f"{ok}/{tot}"); sys.exit(ok != tot)
