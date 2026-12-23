"""Turn 45 (Opus). When did the seeds of the galaxies become facts?

A. Weak reading (traces exist). Gravity leaves traces of the ripples during inflation. Formula of Burgess and
   co-workers (arXiv:2211.11046, Eq. 122): Xi = (5 eps / 64 pi) (H/M)^2 e^(3N). With the measured size of the ripples
   and a consistent number N of e-folds this needs an energy above some 10^9 to 10^10 GeV.
B. Trans-Planckian censorship (a conjecture, not ours) needs a LOWER energy. Both together do not fit.
C. Strong reading (a viewpoint can see it). Outside the horizon a ripple is invisible from inside, up to e^(-2n).
   So no viewpoint sees it during inflation, whatever the energy.
D. The seeds become visible when the horizon reaches their size: for galaxies after a few years.
E. Light then loses the pattern again by diffusion. Until the atoms form, only dark matter keeps it.
F. What is left of the quantum phase.
G. The blur of turn 39 in an expanding world, for turn 47.

M is the reduced Planck mass. Units: GeV, unless noted. Instant reheating, standard history.
Run: python -B -X utf8 -W error verification/probes_opus/t045_seeds.py
"""
import math

import numpy as np
import sympy as sp
from scipy.integrate import quad
from scipy.optimize import brentq

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


M = 2.435e18
AS = 2.1e-9
GSTAR = 106.75
T0 = 2.7255 * 8.617e-14                       # GeV
MPC = 1.5637e38                               # 1 Mpc in 1/GeV
H0_MPC = 67.4 / 299792.458                    # H0 in 1/Mpc

hubble = lambda V: V**2 / (math.sqrt(3) * M)                       # V is the energy scale, rho = V^4
tensor_ratio = lambda V: 2 * hubble(V)**2 / (math.pi**2 * M**2 * AS)
eps = lambda V: tensor_ratio(V) / 16


def efolds(V, k):
    """E-folds between horizon exit of k (in 1/Mpc) and the end of inflation."""
    T = V * (30 / (math.pi**2 * GSTAR))**0.25
    a_end = (3.909 / GSTAR)**(1 / 3) * T0 / T                      # today a = 1
    return math.log(a_end * hubble(V) * MPC / k)


def trace(V, k, N=None):
    N = efolds(V, k) if N is None else N
    return 5 * eps(V) / (64 * math.pi) * (hubble(V) / M)**2 * math.exp(3 * N)


def trace_waves(V, k):
    return (hubble(V) / M)**2 * math.exp(3 * efolds(V, k)) / (36 * math.pi)


# ---------------------------------------------------------------- A
print("A. Weak reading: traces left by gravity during inflation")
known = 66.9 + math.log(1e16 / M) - math.log(GSTAR) / 12        # number of e-folds as in the Planck papers
check("expansion rate and number of e-folds agree with the usual formulas",
      abs(hubble(1.41e16) / 4.70e13 - 1) < 0.01 and abs(efolds(1e16, H0_MPC) - known) < 0.3, f"{efolds(1e16, H0_MPC):.1f} against {known:.1f}")
V3 = brentq(lambda V: tensor_ratio(V) - 1e-3, 1e14, 1e17)
prefactor = trace(V3, 0.05, N=0)
check("the formula gives the paper's own example (1.7e-17 at r = 0.001)", abs(prefactor / 1.7e-17 - 1) < 0.15, f"{prefactor:.2e}")
fixed50 = brentq(lambda x: math.log(trace(math.exp(x), 0.05, N=50)), 10, 40)
check("with 50 e-folds the limit is close to the paper's 5.2e9 GeV", 3e9 < math.exp(fixed50) < 6e9, f"{math.exp(fixed50):.1e} GeV")
limits = {k: math.exp(brentq(lambda x: math.log(trace(math.exp(x), k)), 10, 40)) for k in (H0_MPC, 0.05, 1.0)}
print("      limit with a consistent number of e-folds: " + ", ".join(f"k = {k:.2g}/Mpc: {V:.1e} GeV (H = {hubble(V):.1e} GeV, r = {tensor_ratio(V):.0e}, N = {efolds(V, k):.0f})" for k, V in limits.items()))
check("the limit lies between 1e9 and 1e12 GeV, far below what experiments can see (r near 0.001)",
      all(1e9 < V < 1e12 and tensor_ratio(V) < 1e-18 for V in limits.values()))
naive = M * math.exp(-1.5 * 55)
check("leaving out eps and keeping N = 55 gives 3.6e-18 GeV instead, too low by many powers of ten",
      abs(naive / 3.6e-18 - 1) < 0.02 and hubble(limits[0.05]) / naive > 1e17, f"factor {hubble(limits[0.05])/naive:.0e}")


# ---------------------------------------------------------------- B
print("\nB. Together with trans-Planckian censorship")
censor = lambda V: efolds(V, H0_MPC) - math.log(M / hubble(V))     # must be negative
top = math.exp(brentq(lambda x: censor(math.exp(x)), 5, 40))
check("censorship: no ripple may ever have been shorter than the Planck length. That needs V below about 1e9 GeV, r below 1e-29",
      3e8 < top < 2e9 and tensor_ratio(top) < 1e-29 and censor(1e16) > 0 > censor(1e3), f"{top:.1e} GeV, r = {tensor_ratio(top):.0e}")
t = {k: trace(top, k) for k in limits}
check("at that energy gravity leaves practically no trace of the density ripples during inflation", max(t.values()) < 1e-3,
      ", ".join(f"k = {k:.2g}: {x:.0e}" for k, x in t.items()))
check("so 'settled by gravity during inflation' and censorship exclude each other (standard history)",
      all(V > 2 * top for V in limits.values()), f"factor {limits[H0_MPC]/top:.0f} between the limits for the largest ripples")
check("gravitational waves of the same size are traced even then", trace_waves(top, 0.05) > 1e3, f"{trace_waves(top, 0.05):.0e}")


# ---------------------------------------------------------------- C
print("\nC. Strong reading: what can a viewpoint see from inside?")
x, y, z, s, b0, b1, q, n = sp.symbols("x y z s b0 b1 q n", real=True)
X = (x, y, z)


def curvature(zeta, full=False):
    """Curvature scalar of the space e^(2 s zeta) dx^2, in full (s = 1) or to first order in s."""
    g = sp.exp(2 * s * zeta) * sp.eye(3)
    gi = g.inv()
    G = [[[sum(gi[i, l] * (sp.diff(g[l, j], X[k]) + sp.diff(g[l, k], X[j]) - sp.diff(g[j, k], X[l])) for l in range(3)) / 2
           for k in range(3)] for j in range(3)] for i in range(3)]
    R = 0
    for j in range(3):
        for k in range(3):
            for i in range(3):
                R += gi[j, k] * (sp.diff(G[i][j][k], X[i]) - sp.diff(G[i][j][i], X[k])
                                 + sum(G[i][i][l] * G[l][j][k] - G[i][k][l] * G[l][j][i] for l in range(3)))
    return sp.simplify(R.subs(s, 1)) if full else sp.simplify(sp.diff(R, s).subs(s, 0))


check("the curvature program knows the sphere (6)", curvature(sp.log(2 / (1 + x**2 + y**2 + z**2)), full=True) == 6)
check("a ripple that looks constant, or like an even slope, is invisible: space stays flat", curvature(b0 + b1 * x) == 0)
wave = curvature(sp.cos(q * x))
check("what can be seen is the curvature, 4 q^2 zeta", sp.simplify(wave - 4 * q**2 * sp.cos(q * x)) == 0)
height = sp.lambdify(q, wave.subs(x, 0))
visible = lambda m: height(math.exp(-m)) / height(1.0)             # curvature against that of a fresh ripple, m e-folds after exit
check("compared with fresh ripples of the same size, the visible part falls as e^(-2n)", visible(5) < 1e-4 and abs(visible(1) / math.exp(-2) - 1) < 1e-12)
sight = quad(lambda m: visible(m)**2, 0, 60)[0]
check("all views after exit together have signal^2 / noise^2 = 1/4: less than one clear look", abs(sight - 0.25) < 1e-9, f"{sight:.4f}")


# ---------------------------------------------------------------- D
print("\nD. When do they come into sight?")
h = 0.674
OR = 4.18e-5 / h**2
OMM, OB = 0.315, 0.0493
E = lambda a: math.sqrt(OR / a**4 + OMM / a**3 + 1 - OMM - OR)
YEAR = 3.156e7
AGE_UNIT = 3.0857e19 / 67.4                                        # 1/H0 in s


def enters(k):
    a = brentq(lambda la: math.exp(la) * E(math.exp(la)) * H0_MPC - k, -30, -1)
    a = math.exp(a)
    return a, quad(lambda u: 1 / E(math.exp(u)), -45, math.log(a))[0] * AGE_UNIT


rows = {k: enters(k) for k in (0.01, 0.05, 1.0)}
for k, (a, t) in rows.items():
    mass = 4 * math.pi / 3 * (math.pi / k)**3 * OMM * 2.775e11 * h**2
    print(f"      k = {k}/Mpc: z = {1/a-1:.1e}, {t/YEAR:.1e} years, mass {mass:.0e} suns")
years = rows[1.0][1] / YEAR
check("matter overtakes light at z of about 3400", abs(OMM / OR / 3420 - 1) < 0.01)
check("the seed of a large galaxy comes into sight a few years after the start", 1 < years < 10, f"{years:.1f} years")
photons = 4.11e8 * rows[1.0][0]**-3 * 4 * math.pi / 3 * (3e8 * rows[1.0][1])**3
check("there is plenty of light to see it by: the counting error is far below the ripple of 5e-5", photons**-0.5 < 1e-30 * math.sqrt(AS), f"{photons:.0e} photons in sight")
heat = {k: T0 / a for k, (a, _) in rows.items()}
check("this is long after the hot start in every allowed history (above 4 MeV), so the energy of inflation plays no part",
      max(heat.values()) < 4e-3 / 1e3, ", ".join(f"k = {k}: {1e9*T:.1f} eV" for k, T in heat.items()))


# ---------------------------------------------------------------- E
print("\nE. Who keeps the pattern?")
Yp = 0.245


def damping(z_end):
    """Silk's damping wavenumber in 1/Mpc, electrons free all the time."""
    def f(lz):
        zz = math.exp(lz)
        ne = (1 - (Yp / 2 if zz > 6000 else Yp)) * OB * 1.878e-26 * h**2 / 1.6726e-24 * 1e-3 * 1e6 * (1 + zz)**3  # per m^3
        R = 31500 * OB * h**2 * (2.7255 / 2.7)**-4 / (1 + zz)
        path = (1 + zz) / (ne * 6.6524e-29) / 3.0857e22               # comoving mean free path in Mpc
        return zz * path / (6 * (1 + R)) * (R**2 / (1 + R) + 16 / 15) / (H0_MPC * E(1 / (1 + zz)))
    return quad(f, math.log(z_end), math.log(1e9), limit=300)[0]**-0.5


kd = damping(1090)
check("at the time of the first atoms, light has lost all ripples shorter than k of about 0.2/Mpc", 0.1 < kd < 0.3, f"{kd:.2f}/Mpc")
left = math.exp(-(1 / kd)**2)
check("of the seeds of galaxies nothing is left in the light", left < 1e-6, f"e^-{(1/kd)**2:.0f}")
lost = brentq(lambda lz: damping(math.exp(lz)) - 1.0, math.log(1100), math.log(1e6))
a_lost = 1 / (1 + math.exp(lost))
t_lost = quad(lambda u: 1 / E(math.exp(u)), -45, math.log(a_lost))[0] * AGE_UNIT / YEAR
t_atoms = quad(lambda u: 1 / E(math.exp(u)), -45, -math.log(1091))[0] * AGE_UNIT / YEAR
check("they fade from it after some ten thousand years, long before the atoms form", 5e3 < t_lost < 1e5 and t_atoms > 3 * t_lost, f"{t_lost:.0f} against {t_atoms:.0f} years")
yy = sp.symbols("y", positive=True)
grow = 1 + 3 * yy / 2
check("dark matter keeps them: it feels no light, and its ripples grow (Meszaros)",
      sp.simplify(sp.diff(grow, yy, 2) + (2 + 3 * yy) / (2 * yy * (1 + yy)) * sp.diff(grow, yy) - 3 / (2 * yy * (1 + yy)) * grow) == 0)
excess = 5e-5 * 4 * math.pi / 3 * (math.pi)**3 * OMM * 2.775e11 * h**2 * 1.989e30
check("and gravity can show them: the extra mass is far above the microgram of turn 43", excess > 1e-9 * 1e40, f"{excess:.0e} kg")


# ---------------------------------------------------------------- F
print("\nF. What is left of the quantum phase?")
mode = lambda u: (1 - 1j * u) * np.exp(1j * u)                     # zeta mode, u = k / (a H)
sizes = [abs(mode(u).imag) for u in (1e-1, 1e-2)]
check("the part that carries the phase shrinks as e^(-3n)", abs(math.log10(sizes[0] / sizes[1]) - 3) < 0.01)
rest = {V: 3 * efolds(V, 0.05) / math.log(10) for V in (1e4, 1e16)}
check("at the end of inflation it is below 1e-30, even for inflation at 10 TeV", min(rest.values()) > 30, ", ".join(f"V = {V:.0e} GeV: 1e-{r:.0f}" for V, r in rest.items()))



# ---------------------------------------------------------------- G
print("\nG. For turn 47: how large does a blur of one Planck length become?")
usual = 1 / M                                                       # reduced Planck length in 1/GeV
start = 1 / ((3.909 / GSTAR)**(1 / 3) * T0 / M)
now = usual * start * 1.9733e-16
check("without inflation, the blur of the hottest moment has grown to a few millimetres today", 1e-3 < now < 1e-2, f"{now:.0e} m")
over = {V: censor(V) for V in (top, 1e13, 5.8e15)}
check("with inflation at the energy that experiments look for, it is far larger than all we can see", over[5.8e15] > 40,
      ", ".join(f"V = {V:.1e} GeV: e^{c:+.0f} horizons" for V, c in over.items()))

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
