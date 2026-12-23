"""Turn 51 (Opus). Is there a world in which all our premises hold? Test on holography (quantum gravity with Lambda < 0).

A. The price of area. Entropy from the boundary theory against area in the bulk, in 2 to 10 space dimensions.
B. "Any cut" cannot be meant literally. Three examples: a large region of a hot world, a bag of gold, an old black hole.
C. Independence of the two sides of a cut fails by about 1 / sqrt(N). Can a finite viewpoint ever see that?
D. Signals. Is there a short cut through the bulk? How fast can energy be read from far away?
E. Which black holes in this world evaporate at all?

Units: hbar = c = k_B = 1; AdS length = 1; in A and B entropies are in units of 1 / (4 G) unless stated.

Run: python -B -X utf8 -W error verification/probes_opus/t051_one_world.py
"""
import math

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(51)

# ---------------------------------------------------------------- A
print("A. The price of area")


def geodesic(r0, rh):
    """Hot world in 2 + 1 dimensions: angle covered and length beyond that of the empty world, by integration.
    x = 1 / r = x0 (1 - s^2) removes both end-point problems."""
    x0 = 1 / r0
    root = lambda s: math.sqrt((2 - s * s) * (1 - (rh * x0 * (1 - s * s))**2))
    angle = 2 * quad(lambda s: 2 * x0 * (1 - s * s) / root(s), 0, 1)[0]
    # length up to r = 1 / cut; the logarithm of the cut is subtracted
    cut = 1e-7
    end = math.sqrt(1 - cut / x0)
    length = 2 * quad(lambda s: 2 / ((1 - s * s) * root(s)), 0, end, limit=400)[0]
    return angle, length + 2 * math.log(cut)


def boundary_entropy(width, rh):
    """Two-dimensional boundary theory (Calabrese and Cardy), temperature rh / (2 pi), central charge 3 / (2 G)."""
    beta = 2 * math.pi / rh
    return 2 * math.log(beta / math.pi * math.sinh(math.pi * width / beta))


gap = []
for rh in (0.3, 1.0, 2.0):
    for ratio in (1.05, 1.5, 4.0):
        angle, length = geodesic(ratio * rh, rh)
        gap.append(abs(length - boundary_entropy(angle, rh)))
check("area / 4G equals the entropy of the boundary theory, in nine hot states", max(gap) < 1e-5, f"largest difference {max(gap):.1e}")


def ball(n, mu):
    """Small warming of the vacuum, n = number of space dimensions of the bulk. Ball of radius 1 on the boundary.
    Returns change of area / 4G (exact metric, fixed surface) and change of the generator, both without the solid angle, times G."""
    z2 = lambda p: 1 - p * p

    def area(p):
        bump = mu * p * p / (1 - mu * z2(p)**(n / 2))        # relative change of the surface, divided by z^n
        return p**(n - 2) * bump / (math.sqrt(1 + bump * z2(p)**(n / 2)) + 1)

    energy = (n - 1) * mu / (16 * math.pi)
    generator = 2 * math.pi * energy * quad(lambda p: (1 - p * p) / 2 * p**(n - 2), 0, 1)[0]
    return quad(area, 0, 1)[0] / 4, generator


ratios = {n: ball(n, 1e-5) for n in range(2, 11)}
check("first order: change of area / 4G = change of the generator, in 2 to 10 space dimensions with the same rule",
      all(abs(a / k - 1) < 1e-4 for a, k in ratios.values()), f"worst {max(abs(a / k - 1) for a, k in ratios.values()):.1e}")
grid = np.linspace(0.05, 20, 400)
rel = [w**2 / 3 - (boundary_entropy(w, 2.0) - 2 * math.log(w)) for w in grid]    # generator minus entropy; rh = 2, so pi w / beta = w
check("beyond first order the entropy always stays below the price", min(rel) > 0 and all(b > a for a, b in zip(rel, rel[1:])))

# ---------------------------------------------------------------- B
print("\nB. Not every cut pays exactly")
rh = 1.0
hole = 2 * math.pi * rh                                      # its horizon
plain = lambda w: boundary_entropy(w, rh)
least = lambda w: min(plain(w), plain(2 * math.pi - w) + hole)
excess = lambda S, w: abs(S(2 * math.pi - w) - S(w)) - hole
widths = np.linspace(0.01, 3.1, 300)
check("one fixed kind of cut breaks a law that holds for every quantum state (Araki and Lieb)", max(excess(plain, w) for w in widths) > 1, f"by {max(excess(plain, w) for w in widths):.1f}")
check("the smallest enclosing cut obeys it for every width", max(excess(least, w) for w in widths) < 1e-9)
switch = brentq(lambda w: plain(w) - plain(2 * math.pi - w) - hole, math.pi, 2 * math.pi - 1e-6)
check("the smallest cut jumps at a definite width", math.pi < switch < 2 * math.pi, f"{switch / (2 * math.pi):.1%} of the circle")


def bag(chi, a, density):
    """A piece of a closed dust world (radius a, angle chi) behind a throat. Gas entropy inside, and area / 4 of the throat."""
    volume = 4 * math.pi * a**3 * quad(lambda x: math.sin(x)**2, 0, chi)[0]
    mass = 4 * math.pi / 3 * (3 / (8 * math.pi * a * a)) * (a * math.sin(chi))**3
    return density * volume, 16 * math.pi * mass**2 / 4, mass


a, density = 1e6, 1e-7                                       # Planck units
paid = [bag(c, a, density) for c in (0.5 * math.pi, 0.9 * math.pi, 0.97 * math.pi, 0.99 * math.pi)]
check("bag of gold: outside only a small mass shows, inside there is more gas than the throat can pay for",
      paid[0][0] < paid[0][1] and paid[-1][0] > 100 * paid[-1][1] and paid[-1][2] < 1e-4 * paid[0][2],
      "entropy / price: " + ", ".join(f"{s / q:.2g}" for s, q, _ in paid))

b = 1.4847                                                   # entropy radiated per entropy lost (Page, photons and gravitons)


def page(b, steps=200000):
    """Evaporation in small steps. Returns lifetime share and area share when the radiation has as much entropy as the hole."""
    mass = np.linspace(1, 0, steps + 1)
    time = np.concatenate([[0], np.cumsum(3 * ((mass[1:] + mass[:-1]) / 2)**2 / steps)])
    seen = np.concatenate([[0], np.cumsum(b * (mass[:-1]**2 - mass[1:]**2))])
    i = int(np.argmax(seen >= mass**2))
    return time[i], mass[i]**2, mass**2, seen


t_page, area_page, area, seen = page(b)
check("old black hole: the limit is reached after 53.81 % of its life, with 40.25 % of the area gone (Page's published values)",
      abs(t_page - 0.5381) < 1e-4 and abs(1 - area_page - 0.4025) < 1e-4, f"{t_page:.2%}, {1 - area_page:.2%}")
true = np.minimum(seen, area)
stock = lambda S: np.all(S <= area + 1e-12)
flow = lambda S: np.all(np.diff(S + area) > -1e-12)
check("visible entropy: the total with the area always grows, but in the end there is more than the area can pay for", flow(seen) and not stock(seen))
check("true entropy: always paid for, but the total with the area shrinks after that moment", stock(true) and not flow(true))
early = seen < area
check("before that moment both readings hold with either entropy", np.all(seen[early] == true[early]) and np.all(np.diff((true + area)[early]) > 0))

# ---------------------------------------------------------------- C
print("\nC. Can anyone see that the two sides are not quite independent?")
size, mean = [], []
for s in (4, 6, 8):
    N = 2**s
    states = (rng.normal(size=(N, 4 * N)) + 1j * rng.normal(size=(N, 4 * N)))
    states /= np.linalg.norm(states, axis=0)
    gram = np.abs(states.conj().T @ states)**2
    size.append(s)
    mean.append((gram.sum() - 4 * N) / (4 * N * (4 * N - 1)))
check("states that look different inside overlap with probability 1 / N", all(abs(m * 2**s - 1) < 0.02 for s, m in zip(size, mean)),
      ", ".join(f"{m * 2**s:.3f}/N" for s, m in zip(size, mean)))
few = states[:, :8]
low_few = np.linalg.eigvalsh(few.conj().T @ few)[0]
rank = np.linalg.matrix_rank(states)
check("a few of them behave as independent, all of them together cannot be", low_few > 0.5 and rank == N < states.shape[1], f"lowest weight of eight {low_few:.2f}; {states.shape[1]} states fill only {rank} dimensions")
hit = [1 - (1 - 2.0**-s)**s for s in range(1, 60)]
check("a world of N states settles at most log2 N choices, so the chance that one of them ever shows the overlap is below log2 N / N",
      all(h <= s * 2.0**-s + 1e-15 for s, h in zip(range(1, 60), hit)) and hit[39] < 1e-10, f"40 choices: {hit[39]:.0e}")


def coherent(N):
    """Steps of the best known quantum search until the overlap has grown to one half (simulation in the two-dimensional plane)."""
    angle = math.asin(1 / math.sqrt(N))
    turn = np.array([[math.cos(2 * angle), -math.sin(2 * angle)], [math.sin(2 * angle), math.cos(2 * angle)]])
    v, k = np.array([math.cos(angle), math.sin(angle)]), 0
    while v[1]**2 < 0.5:
        v, k = turn @ v, k + 1
    return k


slow = [coherent(4**k) / 2**k for k in (5, 8, 11)]
check("without records in between, a quantum search needs about 0.39 sqrt(N) steps", all(abs(x - math.pi / 8) < 0.03 for x in slow), ", ".join(f"{x:.3f}" for x in slow))
spare = lambda M: 2 * math.pi * M * M + math.log(math.pi / 8) - math.log(5120 * math.pi * M**3)
enough = brentq(spare, 1.0, 3.0)
check("that takes longer than the life of any black hole above about 1.4 Planck masses, at one step per Planck time",
      1.3 < enough < 1.5 and all(spare(M) > 0 for M in np.geomspace(enough * 1.001, 1e6, 200)), f"{enough:.2f}")

# ---------------------------------------------------------------- D
print("\nD. Signals")


def crossing(turn, M):
    """Light from the boundary into the bulk and back (3 space dimensions, central mass M): time and angle covered."""
    x0 = 1 / turn
    b2 = 1 / (x0 * x0 + 1 - 2 * M * x0**3)                   # (angular momentum / energy)^2 for this turning point

    def rate(s):
        x = x0 * (1 - s * s)
        # 1 - b2 (x^2 + 1 - 2 M x^3), divided by x0 s^2
        return math.sqrt(b2 * ((x + x0) - 2 * M * (x * x + x * x0 + x0 * x0)) * x0), x

    angle = 2 * quad(lambda s: 2 * x0 * math.sqrt(b2) / rate(s)[0], 0, 1)[0]
    time = 2 * quad(lambda s: 2 * x0 / (rate(s)[0] * (1 + rate(s)[1]**2 - 2 * M * rate(s)[1]**3)), 0, 1)[0]
    return time, angle


empty = [crossing(r, 0.0) for r in (0.2, 1.0, 5.0)]
check("empty world: light needs the same time through the bulk as along the edge, pi, on every path", all(abs(t - math.pi) < 1e-7 and abs(p - math.pi) < 1e-7 for t, p in empty))
bend = (crossing(0.01, 1e-6)[1] - math.pi) / (4e-6 / 0.01)
check("the same formula gives Einstein's deflection of light, 4 G M / b", abs(bend - 1) < 1e-3, f"{bend:.5f}")
edge = lambda angle: math.pi - abs(angle - math.pi)          # the shorter way along the edge
late = [t - edge(p) for t, p in (crossing(r, 0.05) for r in (0.5, 1.0, 2.0, 5.0))]
check("past a mass, the way through the bulk is always slower than the edge: no short cut", min(late) > 1e-5, ", ".join(f"+{x:.4f}" for x in late))


def through(weight):
    """Light straight through the centre of a smooth cloud, without radial pressure. weight: strength of its energy density."""
    rho = lambda r: weight * math.exp(-r * r)
    r = np.linspace(0, 8, 8001)
    inside = np.concatenate([[0], np.cumsum([(rho(x) * x * x + rho(y) * y * y) / 2 * (y - x) for x, y in zip(r, r[1:])])]) * 4 * math.pi
    B = 1 + r * r - 2 * np.divide(inside, r, out=np.zeros_like(r), where=r > 0)
    pull = 4 * math.pi * r * weight * np.exp(-r * r) / B
    slowing = -np.concatenate([np.cumsum(((pull[1:] + pull[:-1]) / 2 * np.diff(r))[::-1])[::-1], [0]])
    rate = np.exp(-slowing) / B
    # beyond r = 8: only the mass acts, 1 / (1 + r^2 - 2 m / r) = 1 / (1 + r^2) + 2 m / r^5 + ...
    return 2 * (np.sum((rate[1:] + rate[:-1]) / 2 * np.diff(r)) + math.pi / 2 - math.atan(8) + 2 * inside[-1] / (4 * 8**4)) - math.pi


empty_run, slower, faster = through(0.0), through(0.001), through(-0.001)
check("through a cloud with positive energy light is late, with negative energy it would be early. So the speed limit rests on positive energy",
      abs(empty_run) < 1e-5 and slower > 0.005 and abs(slower / faster + 1) < 0.02, f"{slower:+.5f}, {faster:+.5f}")


def reading_time(E, m, r):
    """A probe of mass m at distance r feels the pull of energy E. Its push must exceed the quantum blur 1 / r of its momentum."""
    return (1 / r) / (E * m / r**2)


fastest = min(reading_time(1e-3, share * r / 2, r) for r in np.geomspace(1e2, 1e8, 40) for share in np.linspace(0.01, 1, 100))
check("reading an energy E by its gravity takes at least 2 / E, if the probe is not itself a black hole", abs(fastest * 1e-3 - 2) < 1e-9, f"{fastest * 1e-3:.2f} / E")

# ---------------------------------------------------------------- E
print("\nE. Which black holes evaporate in this world?")


gas = np.geomspace(1e-12, 0.999, 4000)                       # share of the energy in radiation


def pull_to_gas(E, N):
    """Least growth of the total entropy when energy moves from hole to radiation. Below zero: the hole can hold its own.
    Ten-dimensional entropies: hole E^(8/7) N^(-2/7), radiation E^(9/10)."""
    return np.min(0.9 * E**0.9 * gas**-0.1 - 8 / 7 * E**(8 / 7) * N**(-2 / 7) * (1 - gas)**(1 / 7)) / E**0.9


needed = [brentq(lambda e: pull_to_gas(math.exp(e), N), math.log(N), 2 * math.log(N)) for N in (1e6, 1e9, 1e12)]
slope = (needed[2] - needed[0]) / math.log(1e6)
check("black holes above an energy of order N^(20/17) stay in balance with their radiation (Horowitz)", abs(slope - 20 / 17) < 1e-3, f"exponent {slope:.4f}, 20/17 = {20/17:.4f}")
check("in size: only those far smaller than the world evaporate, below about N^(-2/17)", abs((slope - 2) / 7 + 2 / 17) < 1e-3, f"exponent {(slope - 2) / 7:.4f}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
