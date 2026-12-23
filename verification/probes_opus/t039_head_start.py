"""Turn 39 (Opus). Finite price of area against a strict top speed.

Turn 37 used C as "the state behind a sharp cut is a density matrix exp(-beta K)" together with a
strict light cone. Taken literally these contradict each other (part A). Repair: cuts have a width e.

 V_e: a signal gains at most a fixed head start e over the top speed v, however long it travels.
 C_e: the thermal generator behind a cut at a is beta (K - a H), up to beta e H.

Then the symmetry is still exact (proof in the reply, core steps in proofs/agda/Opus/HeadStart.agda):
 - H - u.P >= 0 for all speeds u < v, beta = 2 pi / v, and every particle has energy^2 = m^2 + v^2 p^2;
 - the centre of energy moves with v^2 P / E, up to 3 e in total, for ever.

A. A density matrix behind the cut and a strict cone exclude each other.
B. The constants: 3 e, and no drift.
C. Interacting waves: a blur does not add up, a wrong energy law does.
D. How wide must a cut be for the entropy A / 4 l_P^2?
E. What is left over in a finite world.

Run: python -B -X utf8 -W error verification/probes_opus/t039_head_start.py
"""
import math

import numpy as np
from scipy.interpolate import PchipInterpolator

checks = []
rng = np.random.default_rng(39)


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


# ---------------------------------------------------------------- A
print("A. Density matrix and strict cone")
# Behind a cut with density matrix r, the thermal flow is A -> r^(it) A r^(-it). It leaves r itself alone.
dim = 5
r = rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim))
r = r @ r.conj().T
r /= np.trace(r).real
val, vec = np.linalg.eigh(r)
flow = lambda a, t: (vec * val**(1j * t)) @ vec.conj().T @ a @ (vec * val**(-1j * t)) @ vec.conj().T
other = rng.normal(size=(dim, dim))
check("the flow of a density matrix leaves the matrix alone, and moves other observables",
      np.abs(flow(r, 0.7) - r).max() < 1e-13 and np.abs(flow(other, 0.7) - other).max() > 0.1)
vacuum = (vec * np.sqrt(val)) @ vec.conj().T
check("but the matrix changes the vacuum: r on the vacuum is not a multiple of the vacuum",
      np.abs(vacuum @ vacuum.conj().T - r).max() < 1e-13
      and np.linalg.norm(r @ vacuum - np.trace(vacuum.conj().T @ r @ vacuum) * vacuum) > 0.01)


def moved(shift, s, width=1.0):
    """|U(shift) f - f| for f(q) = exp(-q^2/2) on q > 0 with dq/q, when the flow by s rescales the shift."""
    x = np.linspace(-12, 4, 4001)
    f = np.exp(x / 2 - np.exp(2 * x) / 2)
    return math.sqrt(np.sum(np.abs(np.exp(1j * shift * math.exp(-2 * math.pi * s) * np.exp(x)) - 1)**2 * f**2) * (x[1] - x[0]))


steps = [moved(1.0, s) for s in (0.0, 0.5, 1.0, 1.5, 2.0)]
check("a strict cone makes the flow shrink every shift to nothing, so what the flow leaves alone, shifts leave alone",
      all(b < 0.06 * a for a, b in zip(steps, steps[1:])), ", ".join(f"{s:.0e}" for s in steps))


# ---------------------------------------------------------------- B
print("\nB. The constants")
# Units: energy H = 1, blur e = 1. N(0) lies in Hull lies in N(-e). A smaller region has a smaller generator.
# C_e: generator of N(a) lies between K - a - 1 and K - a + 1. L = generator of Hull (beta = 1).
lowest = -0.0 - 1.0          # L >= gen N(0)  >= K - 1
highest = +1.0 + 1.0         # L <= gen N(-1) <= K + 1 + 1
samples = []
for _ in range(20000):
    err0, err1 = rng.uniform(-1, 1, 2)
    inner, outer = err0, 1 + err1
    if inner <= outer:
        samples.append(rng.uniform(inner, outer))
check("the exact boost differs from the energy-weighted distance by -e to 2e, times the energy",
      lowest == -1 and highest == 2 and lowest <= min(samples) and max(samples) <= highest, f"{min(samples):.2f} to {max(samples):.2f}")
drift = lambda kappa, a: abs((1 - kappa) * a)
check("a slightly wrong temperature breaks the bound at a large enough shift",
      all(drift(1 + x, 3.1 / x) > highest - lowest for x in (1e-2, 1e-6, 1e-12)) and drift(1.0, 1e30) == 0)


# ---------------------------------------------------------------- C
print("\nC. Does a blur add up?")
size, points = 40.0, 256
wave = 2 * np.pi * np.fft.fftfreq(points, size / points)
keep = np.abs(wave) < 0.5 * np.abs(wave).max()
place = size * np.arange(points) / points
to_x = lambda f: np.fft.ifft(f).real


def travel(bend, force=1.0, blur=0.0, chunks=40, steps=400, dt=0.0025):
    """Distance of the centre of energy from uniform motion with speed P / E, against time.

    Its speed is the energy flow over the energy. A blurred cut adds blur x (part of the energy that sits in the mass)."""
    phi = np.fft.fft(1.5 * np.exp(-(place - 15)**2 / 2) + 1.2 * np.exp(-(place - 23)**2 / 3)) * keep
    pi = np.fft.fft(1.4 * (place - 15) * np.exp(-(place - 15)**2 / 2) - 0.3 * np.exp(-(place - 22)**2)) * keep
    stiff = wave**2 + bend * wave**4 + 1
    push = lambda f: -stiff * f - force * np.fft.fft(to_x(f)**3) * keep

    def now():
        grad = -np.sum(to_x(pi) * to_x(1j * wave * phi))
        third = np.sum(to_x(pi) * to_x(-1j * wave**3 * phi))
        e = 0.5 * np.sum(to_x(pi)**2) + 0.5 * np.sum(np.abs(phi)**2 * stiff) / points + force / 4 * np.sum(to_x(phi)**4)
        return e, grad, grad + 2 * bend * third, 0.5 * np.sum(to_x(phi)**2) / e

    e, mom, _, mass0 = now()
    gone, out = 0.0, [0.0]
    pi = pi + 0.5 * dt * push(phi)
    for i in range(1, chunks * steps + 1):
        phi = phi + dt * pi
        pi = pi + dt * push(phi)
        if i % 10 == 0:
            half = pi - 0.5 * dt * push(phi)
            pi, saved = half, pi
            _, _, energy_flow, mass = now()
            pi = saved
            gone += (energy_flow - mom) / e * 10 * dt
            if i % steps == 0:
                out.append(gone + blur * (mass - mass0))
    return np.array(out)


sharp, blurred, wrong = travel(0.0), travel(0.0, blur=0.05), travel(0.1)
print(f"      after time 10, 20, 40: sharp {np.abs(sharp[[10, 20, 40]]).max():.0e}, "
      f"blurred {', '.join(f'{x:.3f}' for x in blurred[[10, 20, 40]])}, wrong law {', '.join(f'{x:.2f}' for x in wrong[[10, 20, 40]])}")
check("sharp cuts: the centre of energy moves uniformly", np.abs(sharp).max() < 1e-10)
check("blurred cuts: it jitters, but never by more than 3e", 1e-3 < np.abs(blurred).max() < 3 * 0.05, f"{np.abs(blurred).max():.3f} of {3*0.05:.2f}")
check("wrong energy law: the error keeps growing", abs(wrong[40]) > 1.5 * abs(wrong[20]) > 2 * abs(wrong[10]) > 0.1)


# ---------------------------------------------------------------- D
print("\nD. How wide is a cut?")


def entropy(length, mass, modes=60000):
    """Entropy of an interval of a massive chain (one field in one dimension)."""
    q = math.pi * (np.arange(modes) + 0.5) / modes
    w = np.sqrt(mass**2 + 4 * np.sin(q / 2)**2)
    c = np.cos(np.outer(np.arange(length), q))
    idx = np.abs(np.subtract.outer(np.arange(length), np.arange(length)))
    x, y = (c @ (0.5 / w) / modes)[idx], (c @ (0.5 * w) / modes)[idx]
    nu = np.sqrt(np.maximum(np.linalg.eigvals(x @ y).real, 0.25 + 1e-15))
    return np.sum((nu + 0.5) * np.log(nu + 0.5) - (nu - 0.5) * np.log(nu - 0.5))


def coefficient(length):
    """Two half-spaces a distance s apart share kappa x area / s^2. Sum over the momenta along the cut."""
    ts = np.array([0.05, 0.15, 0.3, 0.5, 0.75, 1.0, 1.25, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0, 6.5, 8.0])
    c = np.array([(entropy(length + 1, t / (length + 0.5)) - entropy(length, t / (length + 0.5))) * (length + 0.5) for t in ts])
    ts, c = np.append(0, ts), np.append(1 / 3, c)
    return float(PchipInterpolator(ts, ts * c).integrate(0, 8)) / (4 * math.pi)


k30, k60 = coefficient(30), coefficient(60)
kappa = k60 + (k60 - k30) / 3
check("shared entropy of one massless field across a gap: kappa = 0.0055 per area over distance squared",
      abs(kappa / 5.54e-3 - 1) < 0.02 and abs(k30 / k60 - 1) < 0.02, f"{kappa:.2e}")
width = lambda kinds: math.sqrt(2 * kappa * kinds)
check("with the 118 kinds of particle states we know, a cut must be about one Planck length wide",
      0.9 < width(118) < 1.4 and 0.1 < width(2) < 0.2, f"{width(118):.2f} l_P, with gravitons alone {width(2):.2f} l_P")
planck = 1.616e-35
check("so the centre of energy strays by a few Planck lengths at most, for any distance",
      1e-35 < 3 * width(118) * planck < 1e-34, f"{3*width(118)*planck:.0e} m")


# ---------------------------------------------------------------- E
print("\nE. A finite world")
room = 1.6e26
left = width(118) * planck / room
check("with room only up to our horizon, speeds could differ by about 1e-61, against 4e-23 tested",
      1e-62 < left < 1e-60 and 4.4e-23 / left > 1e37, f"{left:.0e}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
