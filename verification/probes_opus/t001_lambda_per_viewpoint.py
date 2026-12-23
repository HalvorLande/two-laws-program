"""Turn 1, Target 1 (P2): can finite, relative counts of events make dark energy evolve?

Hypothesis tested ("everpresent Lambda", Sorkin; Ahmed-Dodelson-Greene-Sorkin 2004):
Lambda is conjugate to four-volume, the number of events N in a viewpoint's past fluctuates as
sqrt(N), so rho_Lambda = S/V with S a random walk of variance proportional to V.

In published fits Lambda(t) is taken to be the same everywhere. If histories are relative, each
viewpoint has its own count, so Lambda differs between points with different pasts. That is the
case Barrow (gr-qc/0612128) and Zuntz (0711.2904) constrain with the CMB. This script redoes the
estimate independently and turns it into a bound on |1+w|.

Units c = H0 = 1, flat universe. Runs in a few seconds.
    python -B -X utf8 verification/probes_opus/t001_lambda_per_viewpoint.py
"""
import numpy as np
from scipy.integrate import cumulative_trapezoid, trapezoid

Om, Or, OL = 0.315, 9.2e-5, 0.685 - 9.2e-5
checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))


lna = np.linspace(np.log(1e-9), 0, 60001)
a = np.exp(lna)
E = np.sqrt(Or / a**4 + Om / a**3 + OL)
eta = cumulative_trapezoid(1 / (a * E), lna, initial=0) + a[0] / np.sqrt(Or)


def volume(i):
    """Four-volume of the past light cone of a point at grid index i."""
    y = a[:i + 1] ** 3 / E[:i + 1] * (eta[i] - eta[:i + 1]) ** 3
    return 4 * np.pi / 3 * trapezoid(y, lna[:i + 1])


def lens(r, chi):
    """Volume common to two balls of radius r whose centres are chi apart."""
    return np.where(chi < 2 * r, np.pi / 12 * (4 * r + chi) * (2 * r - chi) ** 2, 0)


def shared(i, chi):
    """Four-volume common to the pasts of two points at index i with comoving separation chi."""
    r = eta[i] - eta[:i + 1]
    return trapezoid(a[:i + 1] ** 3 / E[:i + 1] * lens(r, chi), lna[:i + 1])


at = lambda z: int(np.argmin(abs(a - 1 / (1 + z))))
i0, ils = len(a) - 1, at(1089)
V0, Vls = volume(i0), volume(ils)

print("A. The size of the fluctuation is a fixed fraction of the total density at every epoch")
s = {z: 1 / (np.sqrt(volume(at(z))) * E[at(z)] ** 2) for z in (0, 1, 10, 100, 1089, 1e6)}
for z, v in s.items():
    print(f"      z = {z:<9g} rms Omega_Lambda / rms today = {v / s[0]:.2f}")
ratio = s[1089] / s[0]
check("the fraction at last scattering is within a factor 5 of today's", 0.2 < ratio < 5,
      f"{ratio:.2f}")
imd = np.argmin(abs(a - 0.02))
t = trapezoid(1 / E[:imd + 1], lna[:imd + 1])
# Matter era: a ~ t^(2/3) gives V = (4 pi/3) * 81 * B(9,4) * t^4 = (3 pi/55) t^4 exactly.
exact = 3 * np.pi / 55 * t**4
check("volume integral agrees with the exact matter-era value (3 pi/55) t^4 within 5%",
      abs(volume(imd) / exact - 1) < 0.05, f"ratio {volume(imd) / exact:.3f}")

print("B. Two points on the last-scattering surface share almost no past")
Dls = eta[i0] - eta[ils]
theta = np.degrees(2 * eta[ils] / Dls)
print(f"      pasts are disjoint beyond {theta:.2f} degrees")
for deg in (0.25, 0.5, 1, 2, 2.5):
    print(f"      {deg:4.2f} deg: correlation of Lambda = {shared(ils, np.radians(deg) * Dls) / Vls:.3f}")
h = np.linspace(0, 1, 200001)
caps = [2 * trapezoid(np.pi * np.clip(1 - np.maximum(h, x / 2) ** 2, 0, None) * (h >= x / 2), h)
        for x in (0.3, 1.0, 1.7)]
check("overlap of two balls agrees with direct integration of the two caps",
      max(abs(lens(1.0, x) / v - 1) for x, v in zip((0.3, 1.0, 1.7), caps)) < 1e-3)
check("zero separation gives full correlation", abs(shared(ils, 0) / Vls - 1) < 1e-9)
check("independent patches cover the sky at a few degrees", 1 < theta < 4)

print("C. What CMB isotropy then allows")
chi = np.linspace(0, 2 * eta[ils], 1500)
xi = np.array([shared(ils, x) for x in chi]) / Vls
calH = a[ils] * E[ils]


def temp(k):
    """rms dT/T per ln k, for unit rms Omega_Lambda at last scattering."""
    P = 4 * np.pi * trapezoid(chi**2 * xi * np.sinc(k * chi / np.pi), chi)
    contrast = np.sqrt(max(k**3 * P / (2 * np.pi**2), 0))
    potential = 1.5 * calH**2 / (k**2 + 3 * calH**2) * contrast   # shear-free, quasi-static
    return potential / 3                                         # Sachs-Wolfe


ells = np.array([20, 30, 50, 80, 100, 150, 200])
tr = np.array([temp(l / Dls) for l in ells])
# A deliberately loose ceiling: the largest measured TT band power, about 5750 uK^2 (first
# peak), applied at every multipole, with none of it assigned to ordinary perturbations.
ceiling = np.sqrt(5750) * 1e-6 / 2.7255
for l, x in zip(ells, tr):
    print(f"      l = {l:3d}: dT/T = {x:.3f} x rms Omega_Lambda(z=1089)")
cap_ls = ceiling / tr.max()
cap0 = cap_ls / ratio
print(f"      ceiling dT/T = {ceiling:.2e}  ->  rms Omega_Lambda today <= {cap0:.1e}")
check("cap on today's fluctuation is below 1e-3", cap0 < 1e-3, f"{cap0:.1e}")
for kappa in (0.1, 1, 10):
    print(f"      if the transfer were {kappa:>4} times this estimate: cap {cap0 / kappa:.1e}")
check("observed Omega_Lambda = 0.685 would be more than 100 sigma, even at transfer x 0.1",
      0.685 / (cap0 * 10) > 100, f"{0.685 / cap0:.0f} sigma nominal")

print("D. The dark-energy evolution that remains (constant Lambda plus the allowed fluctuation)")
amp2 = cap0**2 * V0                                 # Var S = amp2 * V in units of rho_crit today


def drift(z):
    """rms of rho_DE(z)/rho_DE(0) - 1; exact for a random walk in V."""
    return np.sqrt(amp2 * (1 / volume(at(z)) - 1 / V0)) / 0.685


tight = np.sqrt(0.05)                               # if only 5% extra band power is tolerated
for z in (0.3, 0.5, 1, 2):
    d = drift(z)
    print(f"      z = {z:<3g}: rms change of rho_DE <= {d:.1e} nominal, {10 * d:.1e} if the transfer "
          f"is 10x weaker, {tight * d:.1e} if CMB tolerates 5% extra power")
check("nominal: dark-energy density constant to better than 1% back to z = 1", drift(1) < 0.01,
      f"{drift(1):.1e}")

print("E. Compared with the DESI DR2 posterior means (arXiv:2503.14738, eqs 25-28)")
fits = {"DESI+CMB+DESY5": (-0.752, -0.86), "DESI+CMB+Pantheon+": (-0.838, -0.62),
        "DESI+CMB+Union3": (-0.667, -1.09), "DESI+CMB": (-0.42, -1.75)}
f_de = lambda x, w0, wa: x ** (-3 * (1 + w0 + wa)) * np.exp(-3 * wa * (1 - x))
x = np.linspace(0.2, 1, 4001)
ok, least = True, np.inf
for name, (w0, wa) in fits.items():
    rho = f_de(x, w0, wa)                           # density relative to today
    nec = Om / x**3 + 0.685 * rho * (1 + w0 + wa * (1 - x))     # proportional to -dH/dt
    k = np.argmax(rho)
    z1 = np.argmin(abs(x - 0.5))
    fut = np.linspace(1, 60, 200001)
    acc = Om / fut**3 + 0.685 * f_de(fut, w0, wa) * (1 + 3 * (w0 + wa * (1 - fut)))
    ok &= nec.min() > 0
    least = min(least, (rho[k] - 1) / drift(1 / x[k] - 1))
    print(f"      {name:<19s} rho_DE peaks at {rho[k]:.3f} x today (z = {1 / x[k] - 1:.2f}), "
          f"{rho[z1]:.3f} at z = 1; extrapolated, acceleration ends at a = {fut[np.argmax(acc > 0)]:.2f}")
print(f"      smallest peak excess / nominal allowed rms = {least:.0f}")
check("every DESI posterior mean needs far more evolution than the nominal bound allows", least > 10)
check("horizon area never shrinks in any DESI fit, so 'irreversible area' alone is not a test", ok)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
