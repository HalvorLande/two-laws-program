"""Turn 47 (Opus). May a blur of one Planck length grow beyond the horizon?

A. "The same blur in every frame" (Gemini's version a) is no blur at all: if a commutator vanishes beyond a fixed
   invariant distance, it vanishes outside the light cone. Known since the 1960s (Borchers and Pohlmeyer 1968 and
   earlier work). Here: the geometry behind it, the double cone theorem.
B. "At most eps for every receiver" (version b) needs blurs at the source that shrink without limit in a world that
   goes on expanding. The entropy behind such a cut would exceed its price without limit.
C. What is left: signals follow the light cone exactly, and each CUT is blurred by eps, at its own moment, at rest.
   Then a stretched blur is ordinary cosmic expansion, as for any two neighbouring points.
D. Must new short vibrations be forbidden? No: C-short itself needs them in any expanding world, and very likely we see them.
E. They arrive empty, to an enormous precision.
F. The price of the horizon easily pays for what inflation sends out. So nothing here limits r.

Units: hbar = c = 1 where not stated otherwise.
Run: python -B -X utf8 -W error verification/probes_opus/t047_growing_blur.py
"""
import math

import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(47)

# ---------------------------------------------------------------- A
print("A. The same blur in every frame")
speeds = np.tanh(np.linspace(-12, 12, 20001))


def lead(t, r, w):
    """Distance minus time of the point (t, r) in a frame of speed w."""
    g = 1 / np.sqrt(1 - w * w)
    return np.abs(g * (r - w * t)) - np.abs(g * (t - w * r))


good = True
for _ in range(500):
    t = rng.uniform(-3, 3)
    r = abs(t) + 10**rng.uniform(-2, 1)
    exact = math.sqrt(r * r - t * t)
    good &= abs(lead(t, r, t / r) / exact - 1) < 1e-9 and np.max(lead(t, r, speeds)) < exact * (1 + 1e-9)
check("the largest lead over all frames is the invariant distance: 'at most eps in every frame' means 'nothing beyond the invariant distance eps'", good)


def reached(t0, r0, ell):
    """A resting line at distance X = T + ahead, from -T to T, whose double cone holds (t0, r0) and which lies beyond ell."""
    gap = r0 - abs(t0)
    T = max(4 * ell**2 / gap, 4 * r0, 1.0)
    ahead = 1.0001 * ell**2 / (T + math.sqrt(T * T + 1.0001 * ell**2))
    s = np.linspace(0, T, 2001)
    line = np.min((ahead + (T - s)) * (ahead + T + s)) > ell**2           # X^2 - s^2
    return line and T + ahead > r0 and ahead < gap                        # |t0| + X - r0 < T


points = [(rng.uniform(-3, 3), 10**rng.uniform(-6, 0)) for _ in range(2000)]
check("double cones on lines beyond eps cover every point outside the light cone, so by the theorem the blur is zero",
      all(reached(t, abs(t) + gap, 1.0) for t, gap in points), f"{len(points)} points, down to 1e-6 from the cone")
T = 10**rng.uniform(-3, 6, 100000)
X = T + 1.0 + rng.exponential(1.0, T.size)
check("for a blur that is fixed in one frame only, the same construction gains nothing", np.min(X - T) >= 1.0)
doppler = lambda b: math.sqrt((1 + b) / (1 - b))
b = 0.6
g = 1 / math.sqrt(1 - b * b)
edge_t, edge_x = 5.0, 6.0                       # on the edge x - t = 1
check("but in a moving frame that blur is larger, by the Doppler factor",
      abs((g * (edge_x + b * edge_t) - g * (edge_t + b * edge_x)) - 1 / doppler(b)) < 1e-12
      and abs((g * (edge_x - b * edge_t) - g * (edge_t - b * edge_x)) - doppler(b)) < 1e-12, f"{doppler(b):.1f} or {1/doppler(b):.1f} at 0.6 c")

# ---------------------------------------------------------------- B
print("\nB. At most eps for every receiver")
LP = 1.616e-35                                  # m
T0 = 2.7255 * 8.617e-5                          # eV
stretch = lambda T, g: T / T0 * (g / 3.909)**(1 / 3)
light_elements = stretch(4e6, 10.75)
check("known check: radiation at 1 MeV with 10.75 kinds has cooled by a factor of about 6e9", abs(stretch(1e6, 10.75) / 5.97e9 - 1) < 0.01)
print(f"      stretching since the time of the light elements (4 MeV): {light_elements:.1e}")
excess = light_elements**2
check("a blur that is at most eps for us today had to be this much smaller then; its entropy (area / blur^2) would exceed the price",
      1e20 < excess < 1e21, f"by a factor {excess:.0e}")
HL = 67.4 * 1e3 / 3.0857e22 * math.sqrt(0.685) / 2.998e8       # 1/m
left = math.log(1 / (HL * LP))
check("and the world goes on expanding: in 140 e-folds from now, a blur made today spans the final horizon", 138 < left < 142, f"{left:.0f} e-folds, {left/(HL*2.998e8)/3.156e7:.1e} years")

# ---------------------------------------------------------------- C
print("\nC. Exact signals, blurred cuts")


def ray(times):
    """Distance (in today's lengths, H = 1) that light covers in de Sitter space over a list of times."""
    return sum(math.exp(-a) - math.exp(-b) for a, b in zip(times, times[1:]))


stops = np.sort(rng.uniform(0, 8, 50))
check("relays do not add up: 48 stops on the way change nothing", abs(ray(stops) - ray([stops[0], stops[-1]])) < 1e-12)
eps, N = 1e-5, 8.0
front = math.exp(N) * (ray([0, N]) + eps) - math.exp(N) * ray([0, N])
friends = math.exp(N) * eps
check("the lead at the far end is that of a friend who stood eps ahead at the start: ordinary expansion", abs(front / friends - 1) < 1e-6, f"{front/eps:.0f} times eps")

# ---------------------------------------------------------------- D
print("\nD. Are new short vibrations needed?")
HC = 1.23984e-6                                 # eV m
shortest = LP * light_elements
check("a fixed stock of vibrations since the light elements, down to the Planck length, would end at an energy of 3e18 eV today",
      3e18 < HC / shortest < 3.5e18, f"{HC/shortest:.1e} eV")
top_ray = 2.44e20                               # Telescope Array 2021, measured range 1.4e20 to 3.2e20
check("a proton of that energy breaks this limit, even through a quark with a tenth of its energy", 0.1 * 1.4e20 > 3 * HC / shortest, f"{0.1*1.4e20*shortest/HC:.0f} times the limit")
check("but an iron nucleus does not: its quarks carry too little. So this argument is not safe", top_ray / 56 / 6 < HC / shortest, f"{top_ray/56/6:.0e} eV per quark")
photon = 1.4e15                                 # highest photon seen by LHAASO in 2021
ends = lambda T, g: HC / (LP * stretch(T, g))
check("photons are safe: if the world was ever hotter than about 5 GeV, those of 1.4e15 eV used vibrations from below the Planck length",
      ends(3e9, 75) > photon > ends(6e9, 80), f"limit {ends(3e9, 75):.1e} eV for 3 GeV, {ends(6e9, 80):.1e} eV for 6 GeV")
hot = LP * stretch(1.2209e28, 106.75)
check("if the world was ever at the Planck temperature, this holds even for the light you read by", 5e-7 < 1e-2 * hot, f"limit {hot*1e3:.1f} mm")
radius = 3.0857e22
price = math.pi * (radius / LP)**2
growth = 2 * 67.4e3 / 3.0857e22 * price
check("and by C-short itself the entropy behind a comoving sphere must be able to grow: 1 Mpc today", 1e97 < growth < 1e98, f"price {price:.0e}, plus {growth:.0e} per second")

# ---------------------------------------------------------------- E
print("\nE. They arrive empty")
MP_EV = 1.2209e28
planck_density = MP_EV**4 / (1.9733e-5)**3      # eV / cm^3
sky = 1e3 * 4 * math.pi / 2.998e10              # eV / cm^3, gamma-ray background as used by Starobinsky and Tkachev
check("one Planck energy density per expansion time and filling: the gamma-ray sky allows at most 1e-133",
      1e-134 < sky / planck_density < 1e-132, f"{sky/planck_density:.0e}")
M = 2.435e18
AS = 2.1e-9
H = lambda r: math.pi * M * math.sqrt(AS * r / 2)
check("so the usual start of the ripples (empty) is right, and corrections H / M in the sky are below 2e-5", H(0.036) / M < 2e-5, f"{H(0.036)/M:.1e}")

# ---------------------------------------------------------------- F
print("\nF. Can the horizon pay for it?")
per_fold = (4 * math.pi / 3)**2 / (2 * math.pi)**3 * (math.e**3 - 1)
sent = 3 * per_fold * 60
bits = sent * 3 * 60
S = 8 * math.pi**2 * (M / H(1e-3))**2
check("about 1.3 vibrations of each kind leave per e-fold", 1.2 < per_fold < 1.5, f"{per_fold:.2f}")
check("60 e-folds send out some hundred, with at most some ten thousand units of entropy; the price of the horizon is 1e12 to 1e13",
      100 < sent < 1000 and bits < 1e5 and 1e12 < S < 1e13, f"{sent:.0f}, {bits:.0e}, {S:.0e}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
