"""Sprint 14, turn 4 (Opus). D2c: table "which" of Physics IV in numbers.

Part 1  (E) fails, price constant: a rolling field and nothing else.
Part 2  Einstein's law or (L) fails at large distances: two known examples (IMPORTED formulas: DGP branch without ghost, f(R)).
Part 3  Clause 2a fails: two top speeds.
Part 4  Clause 2c fails: dark energy follows H, matter pays.
Numbers for "(E) fails and the price rolls" are in s14_t004_variable_beta_j2.py.

Run:  python -B -X utf8 -W error s14_t004_which.py
"""
import math

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


FITS = {"no stars": (.353, -.42, -1.75), "Pantheon+": (.3114, -.838, -.62), "Union3": (.3275, -.667, -1.09), "DES Y5": (.3191, -.752, -.86), "Dovekie": (.313, -.803, -.72)}
OR, HY = 9e-5, 67.4e3 / 3.0856775814913673e22 * 3.15576e7
y = np.linspace(math.log(1.5), math.log(2.5), 401)                     # z = 0.5 to 1.5


def dip(fit):
    Om, w0, wa = fit
    a = np.exp(-y)
    de = (1 - Om - OR) * np.exp(3 * y * (1 + w0 + wa) - 3 * wa * (1 - a))
    return float(((1 + w0 + wa * (1 - a)) * de / (Om * a**-3 + OR * a**-4 + de)).mean())


print("--- 1. (E) fails, price constant")


def roll(lam, Om=.31):
    def run(V0):
        def rhs(n, u):
            rm, V = 3 * Om * math.exp(-3 * n), V0 * math.exp(-lam * u[0])
            H2 = (rm + V) / (3 - u[1]**2 / 2)
            return [u[1], -(3 - u[1]**2 / 2) * u[1] + u[1] * rm / (2 * H2) + lam * V / H2]
        return solve_ivp(rhs, (-7, 0), [0., 0.], rtol=1e-10, atol=1e-12)
    def miss(V0):
        q, d = run(V0).y[:, -1]
        return (3 * Om + V0 * math.exp(-lam * q)) / (3 - d * d / 2) - 1
    V0 = brentq(miss, .5, 12)
    s = run(V0)
    q, d = s.y[:, -1]
    k, V = d * d / 2, V0 * math.exp(-lam * q)
    return 2 * k / (k + V), q


for lam in (.7, 1.):
    ow, move = roll(lam)
    print(f"     slope {lam}: 1+w today = {ow:.3f}, the field has moved {move:.2f} M. To turn light by 0.277 deg it needs g M = {2 * math.radians(.277) / move:.3f}")
check("A quarter of a degree needs g of a few hundredths per Planck mass. It is allowed, and it is not forced: g = 0 is as good", .01 < 2 * math.radians(.277) / roll(.7)[1] < .1)
print("     1+w = phidot^2/rho >= 0 always: no crossing. mu = Sigma = slip = 1 on small scales. Own clumping about (1+w)(aH/k)^2 = 1e-6 at 100 Mpc")

print("--- 2. Einstein's law or (L) fails at large distances")


def dgp(rc, z, Om=.31):
    E = math.sqrt(Om * (1 + z)**3 + 1 - Om)
    h = -1.5 * Om * (1 + z)**3 / E**2
    return 1 + 1 / (3 * (1 + 2 * E * rc * (1 + h / 3)))


print("     DGP, H0 r_c = 3: mu - 1 = " + ", ".join(f"{dgp(3, z) - 1:+.3f} at z = {z}" for z in (0., .5, 1.)) + ". Sigma = 1 exactly")
fR = lambda k, lc: 1 + (k * lc)**2 / 3 / (1 + (k * lc)**2)              # lc = Compton length / scale factor
print("     f(R), range 10 Mpc/h: mu - 1 = " + ", ".join(f"{fR(k, 10.) - 1:+.3f} at k = {k}" for k in (.01, .1, 1.)) + " h/Mpc. Sigma = 1 to 1e-5")
check("A new length shows as a change with wavelength. In both examples matter clumps more and light bends as before", fR(1., 10.) - fR(.01, 10.) > .3 and dgp(3, 0) > 1.03)
print("     A light field with a rolling price does the opposite: Sigma = 1/F < 1, and no change with wavelength (tested in the other script)")

print("--- 3. Clause 2a fails")
gpc = 3.0856775814913673e25 / 299792458.
check("1e-15 between two speeds is 100 seconds per Gpc. 1.7 s over 40 Mpc gave a few 1e-15 (IMPORTED)", 95 < 1e-15 * gpc < 110, f"{1e-15 * gpc:.0f} s")
print("     By itself it does not make dark energy change. It says nothing on w")

print("--- 4. Clause 2c fails: rho_DE = c0 + 3 nu M^2 H^2, matter pays")
print("     Matter then thins out as a^(-3(1-nu)). Who takes a^-3 for granted sees (rho+p) = rho_m0 a^-3 (a^(3 nu) - 1): zero today, one sign before")


def early(fit):
    Om, _, _ = fit
    a = np.exp(-y)
    def seen(nu):
        m = Om * a**(-3 * (1 - nu))
        H2 = 1 + Om / (1 - nu) * (a**(-3 * (1 - nu)) - 1)
        return float(((m - Om * a**-3) / H2).mean())
    nu = brentq(lambda v: seen(v) - dip(fit), 1e-5, .3)
    return nu, (1 / 1101.)**(3 * nu)


rows = {n: early(f) for n, f in FITS.items()}
for n, (nu, share) in rows.items():
    print(f"     {n:10s} mean (1+w)Omega = {dip(FITS[n]):.3f} needs nu = {nu:.3f}. At z = 1100 matter would be {100 * (1 - share):.0f} % less than a^-3 says. Loss today {3 * nu * HY:.1e} a year")
zz = np.linspace(0, 5, 501)
signs = [np.sign((1 + zz)**3 * ((1 + zz)**(-3 * nu) - 1)) for nu in (-.05, -.01, .01, .03, .1)]
check("Clause 2c can fake a dip but never a crossing: w = -1 today, one sign before, for five values of nu. The fits have w0 from -0.84 to -0.42", all(q[0] == 0 and abs(q[1:].sum()) == 500 for q in signs))
check("And the oldest light would see 20 % less matter or worse. It knows it to 1 %", all(1 - q > .2 for _, q in rows.values()), ", ".join(f"{100 * (1 - q):.0f} %" for _, q in rows.values()))
check("If atoms pay, too, their mass would drift 10 times faster than the Moon allows for G M (1e-13 a year)", all(3 * nu * HY > 1e-12 for nu, _ in rows.values()))

print(f"\n{sum(results)}/{len(results)} checks pass")
raise SystemExit(0 if all(results) else 1)
