"""Sprint 21, turn 4 (Opus). G3: a world with gravity and one neutral thing with spin one half. Does it do what we said?
Units: G = hbar = c = 1. m is the mass of the thing. Run: python -B -X utf8 -W error s21_t004_neutral_world.py"""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import expm
pi = np.pi; ok = tot = 0
def check(name, cond, info=""):
    global ok, tot
    tot += 1; ok += bool(cond); print(f"[{'PASS' if cond else 'FAIL'}] {name}  {info}")
print("--- A. Stars held up by *no two in one place* alone (Oppenheimer and Volkoff)")
def eos(x): r = np.sqrt(1+x*x); s = np.arcsinh(x); return (x*r*(2*x*x+1)-s)/(8*pi**2), (x*r*(2*x*x/3-1)+s)/(8*pi**2), x**3/(3*pi**2)   # energy, pressure, number; units of m
def star(x0):
    def f(r, y):
        m, x, n = y; x = max(x, 1e-9); e, p, nn = eos(x)
        dp = -(e+p)*(m+4*pi*r**3*p)/(r*(r-2*m)); dpdx = x**4/(3*pi**2*np.sqrt(1+x*x))
        return [4*pi*r*r*e, dp/dpdx, 4*pi*r*r*nn/np.sqrt(1-2*m/r)]
    stop = lambda r, y: y[1]-1e-3*x0
    stop.terminal = True; r0 = 1e-3; s = solve_ivp(f, (r0, 1e3), [4*pi/3*r0**3*eos(x0)[0], x0, 0], events=stop, rtol=1e-8, atol=1e-11)
    return s.y[0, -1], s.t[-1], s.y[2, -1]
sc = max((star(x) for x in np.linspace(.6, 1.2, 25)), key=lambda t: t[0])
check("A1 heaviest star 0.384/m^2, radius 3.4/m^2 (known: 0.71 suns for neutrons, no electricity needed)", abs(sc[0]-.384) < .002 and 3 < sc[1] < 3.6, f"{sc[0]:.4f}, {sc[1]:.2f}, {sc[2]:.3f}/m^3 things")
print("--- B. How long does it take to form one? Only meetings by gravity and ripples can cool")
print(f"     {'m':>12} {'things in it':>14} {'crossings until settled':>26} {'in seconds':>12}")
rel = {}
for name, m in (("1 GeV", 8.19e-20), ("1e-3 Planck", 1e-3), ("1e-2 Planck", 1e-2)):
    N = sc[2]/m**3; cr = np.sqrt((100*sc[1]/m**2)**3/(sc[0]/m**2)); n = N/(8*np.log(N)); rel[name] = n*cr*5.39e-44    # cloud 100 times wider than the star
    print(f"     {name:>12} {N:14.1e} {n:26.1e} {rel[name]:12.1e}")
check("B1 light things do not form stars within the age of our world, heavy ones do at once", rel["1 GeV"] > 1e50 and rel["1e-3 Planck"] < 1e-20, "the laws do not fix m. 'They form stars' needs heavy things or a long wait")
print("--- C. Two of them: an atom held by gravity")
rows = []
for m in (8.19e-20, 1e-6, 1e-3, 1e-2):                               # powers of ten, in logarithms: the light ones underflow
    L = np.log10; mu = m/2; a0 = -L(mu)-2*L(m); w = L(mu)+4*L(m)+L(.5*(1-1/9))      # size, and step from level 3 to level 1
    gam = L(2/5)+2*L(mu)+5*w+2*(L(1.7)+2*a0)+L(2); ss = -3*a0; rows.append((w-gam, ss-gam))
    print(f"     m = {m:8.1e}: size 1e{a0-34.79:.0f} m, swings before a ripple leaves 1e{w-gam:.0f}, turns of the spins by then 1e{ss-gam:.0f}")
check("C1 levels are sharp and last, for every m up to a hundredth", all(x > 10 and y > 6 for x, y in rows))
g53 = 2*53.**3
check("C2 its size is 2/m^3: gravity too makes long from short without a tiny number", 1e5 < g53 < 1e6, f"m = 1/53 gives {g53:.0e} Planck lengths. The strong force makes 1e19 from the same number")
print("--- D. Two spins and gravity: can alike things change each other?")
sx = np.array([[0, 1], [1, 0]], complex); sy = np.array([[0, -1j], [1j, 0]]); sz = np.diag([1., -1]).astype(complex); S = [s/2 for s in (sx, sy, sz)]
dot = sum(np.kron(s, s) for s in S); zz = np.kron(S[2], S[2]); Hs = 3*zz-dot            # shape of the spin-spin pull, strength 1/r^3
up = np.array([1, 0], complex); xp = np.array([1, 1])/np.sqrt(2)
def other(a, t): v = expm(-1j*Hs*t)@np.kron(a, xp); r = v.reshape(2, 2); return r.T@r.conj()
steer = lambda t: np.abs(np.linalg.eigvalsh(other(up, t)-other(up[::-1], t))).sum()/2
check("D1 the one steers the other, little by little (0i)", steer(.01) < .03 and steer(.8) > .5, f"{steer(.01):.3f}, {steer(.1):.3f}, {steer(.8):.2f} at time/r^3 = 0.01, 0.1, 0.8")
gens = [np.kron(s, np.eye(2)) for s in S]+[np.kron(np.eye(2), s) for s in S]+[Hs]; basis = []
def add(X):
    v = X.ravel()
    for u in basis: v = v-np.vdot(u, v)*u
    if np.linalg.norm(v) > 1e-9: basis.append(v/np.linalg.norm(v)); return True
    return False
pool = [g for g in gens if add(g)]
for x in pool:
    for y in list(pool):
        z = 1j*(x@y-y@x)
        if add(z): pool.append(z)
check("D2 with turns of each, every joint change of the two can be made", len(basis) == 15, f"{len(basis)} of 15 directions")
print("--- E. The two pulls that reach far: what do they do to alike things?")
print("     Known, not checked here: spin 0 and spin 2 pull alike things together, spin 1 pushes them apart. But dark energy drives them apart, too.")
Lam = 2.9e-122
r = (6*8.19e-20/Lam)**(1/3)*1.616e-35
check("E1 two things of 1 GeV drift apart by dark energy alone beyond this distance", .1 < r < 100, f"{r:.1f} m")
print(f"{ok}/{tot}"); sys.exit(ok != tot)
