"""Seq 23: does axiom C predict large length noise in interferometers?

A. What C fixes: the area is the generator of the vacuum. What it leaves open: how much it jitters.
B. From jitter to length. Planck-size, unless one takes a square root by hand.
C. Vacuum noise in two independent ways: zero-point waves, and the quadrupole formula.
D. Vacuum noise cannot exceed e times what Newton's constant at that distance allows.
E. The budget: what noise of size sqrt(l_P L) would need, and where experiments stand.
F. Equal area steps contradict boost symmetry.
G. Inflation: how much room C leaves.
H. Audit of seq 22: which message energies keep a hole near-extremal.

Run:  python -B -X utf8 -W error verification/probes_opus/t023_noise_budget.py
"""
import math
import numpy as np

rng = np.random.default_rng(23)
passed = total = 0


def check(name, ok, info=""):
    global passed, total
    total += 1
    passed += bool(ok)
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({info})" if info else ""))


def entropy(p):
    p = p[p > 1e-300]
    return float(-(p * np.log(p)).sum())


def random_state(d, sharp=1.0):
    g = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    w = np.exp(sharp * rng.normal(size=d))
    r = (g * w) @ g.conj().T
    return r / np.trace(r).real


# --------------------------------------------------------------------------
print("A. What axiom C fixes")
d, eta = 6, 0.7
h = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
area = (h + h.conj().T) / 2


def gibbs(a, price):
    w, v = np.linalg.eigh(a)
    p = np.exp(-price * (w - w.min()))
    return (v * (p / p.sum())) @ v.conj().T


def surplus(rho, vac, a, price):
    """price * (area gained) - (entropy gained), both relative to the vacuum."""
    return (price * np.trace((rho - vac) @ a).real
            - entropy(np.linalg.eigvalsh(rho)) + entropy(np.linalg.eigvalsh(vac)))


def relative_entropy(rho, vac):
    w, v = np.linalg.eigh(rho)
    u, x = np.linalg.eigh(vac)
    log = lambda s, t: (t * np.log(s)) @ t.conj().T
    return np.trace(rho @ (log(w, v) - log(u, x))).real


vac = gibbs(area, eta)
states = [random_state(d, s) for s in (0.1, 0.5, 1, 1.5) for _ in range(100)]
check("if the vacuum is exp(-eta area), C holds for every state, not only to first order",
      min(surplus(r, vac, area, eta) for r in states) > 0)
check("the surplus is exactly the relative entropy to the vacuum",
      max(abs(surplus(r, vac, area, eta) - relative_entropy(r, vac)) for r in states) < 1e-9)
other = random_state(d, 0.5)
check("for any other vacuum, some state breaks C", surplus(vac, other, area, eta) < -1e-3,
      f"{surplus(vac, other, area, eta):.3f}")


def two_level_cells(size):
    """Independent cells, each with variance of -ln p equal to its entropy."""
    lo, hi = 1e-6, 0.4
    s = lambda p: -p * math.log(p) - (1 - p) * math.log(1 - p)
    v = lambda p: p * (1 - p) * math.log((1 - p) / p) ** 2
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if v(mid) < s(mid) else (mid, hi)
    return size, size / s(lo) * v(lo)                # entropy and variance simply add up


def lopsided(x):
    """Half of the weight on one state, the rest spread evenly over exp(x) states."""
    return math.log(2) + x / 2, x * x / 4


S0 = 40.0
flat = (S0, 0.0)
cells = two_level_cells(S0)
lump = lopsided(2 * (S0 - math.log(2)))
check("the same price and the same entropy allow very different jitters of the area",
      max(abs(a[0] - S0) for a in (flat, cells, lump)) < 1e-9 and flat[1] == 0 and lump[1] > 9 * cells[1],
      f"variance 0, {cells[1]:.0f} or {lump[1]:.0f} for 40 nats")
p = np.full(4096, 1 / 4096.0)
q = np.concatenate([[0.5], np.full(4095, 0.5 / 4095)])
check("control: variances of explicit spectra",
      abs((p * np.log(p) ** 2).sum() - entropy(p) ** 2) < 1e-9
      and abs(lopsided(math.log(4095))[0] - entropy(q)) < 1e-9
      and abs(lopsided(math.log(4095))[1] - (q * np.log(q) ** 2).sum() + entropy(q) ** 2) < 1e-9)

# --------------------------------------------------------------------------
print("\nB. From jitter to length")
G, C, HB = 6.67430e-11, 2.99792458e8, 1.054571817e-34
LP = math.sqrt(HB * G / C ** 3)
TP = LP / C
L = 5.0
S = math.pi * L * L / LP ** 2


def radius_shift(dK):
    """delta A = 4 l_P^2 dK, and delta A = 8 pi L delta r."""
    return 4 * LP ** 2 * dK / (8 * math.pi * L)


shift = radius_shift(math.sqrt(S))
root = math.sqrt(LP * L)
print(f"     5 m: S = {S:.2e}; jitter sqrt(S) moves the horizon by {shift:.2e} m = {shift / LP:.3f} l_P")
check("jitter sqrt(S) of the entropy is Planck-size jitter of the radius, for any size",
      abs(shift / LP - 1 / (2 * math.sqrt(math.pi))) < 1e-12)
needed = (root / radius_shift(1.0)) ** 2
check("moving the radius by sqrt(l_P L) needs a variance 10^36 times larger than S",
      1e36 < needed / S < 1e37, f"{needed / S:.1e}")
LR = math.sqrt(8 * math.pi) * LP                      # their Planck length
two_phi = LR / (4 * math.pi * L)
check("the potential in Verlinde and Zurek's paper also moves the horizon by a Planck length only",
      two_phi * L < LP, f"{two_phi * L / LP:.2f} l_P; the square root turns it into {math.sqrt(two_phi) * L:.1e} m")


def delay(size):
    r = np.linspace(0, 1, 20001)
    phi = size * (0.3 + np.cos(3 * r) ** 2)
    f = np.sqrt((1 - 2 * phi) / (1 + 2 * phi)) - 1
    return abs(((f[1:] + f[:-1]) / 2 * np.diff(r)).sum())


sizes = np.array([1e-3, 1e-5, 1e-7])
slope = np.polyfit(np.log(sizes), np.log([delay(s) for s in sizes]), 1)[0]
check("light needs longer in proportion to the potential, not to its square root", abs(slope - 1) < 1e-3,
      f"power {slope:.4f}")

# --------------------------------------------------------------------------
print("\nC. Vacuum noise in two ways")
n = rng.normal(size=(200000, 3))
n /= np.linalg.norm(n, axis=1)[:, None]
pxx = 1 - n[:, 0] ** 2
share = (0.5 * pxx ** 2).mean()                        # sum over the two polarisations of e_xx^2, e_ij e_ij = 1
check("control: one direction gets 2/15 of the total per pair of polarisations", abs(share / 2 - 2 / 15) < 1e-3,
      f"{share / 2:.4f}")
HP = 2 * math.pi * HB


def zero_point(f):
    """Strain noise along one direction from half a quantum in every wave mode."""
    energy = 2 * 4 * math.pi * f * f / C ** 3 * HP * f / 2
    all_h = 32 * math.pi * G / C ** 2 * energy / (2 * math.pi * f) ** 2
    return 2 / 15 * all_h


def from_quadrupole(f):
    """The same from radiated power: a force F at distance l gives I'' = 2 F l,
    the power fixes the damping, and in a vacuum noise = 2 hbar * damping."""
    w, F, l = 2 * math.pi * f, 1.0, 1.0
    power = G / (5 * C ** 5) * (2 / 3) * 0.5 * (2 * F * l * w) ** 2
    damping = 2 * power / (w * F * F)                  # for the distance l h / 2
    return 2 * HB * damping * 4 / l ** 2


f0 = 2.0e7
check("half a quantum per mode and the quadrupole formula give the same noise",
      abs(zero_point(f0) / from_quadrupole(f0) - 1) < 1e-12
      and abs(zero_point(f0) / (128 * math.pi / 15 * TP ** 2 * f0) - 1) < 1e-12,
      f"{math.sqrt(zero_point(f0)):.1e} per sqrt(Hz) at 20 MHz")
N = 60
a = np.diag(np.sqrt(np.arange(1, N)), 1)
pos = (a + a.T) / math.sqrt(2)
for quanta in (0, 3):
    e = np.arange(N) + 0.5
    up = pos[quanta + 1, quanta] ** 2
    down = pos[quanta - 1, quanta] ** 2 if quanta else 0.0
    check(f"control: with {quanta} quanta an oscillator's noise is {2 * quanta + 1} times its damping",
          abs((up + down) / (up - down) - (2 * quanta + 1)) < 1e-12)

# --------------------------------------------------------------------------
print("\nD. Vacuum noise is tied to Newton's constant")
# A boost-invariant vacuum without negative probabilities: the metric's response is a sum
# over masses m with positive weights. Free fall sees s.k = 0, s = x + (k_x/w) t.


def seen(q):
    """Noise of weight-1 mass m, relative to massless gravity; q^2 = 1 - (m/w)^2."""
    return 15 / 8 * q * (1 - 2 * q * q / 3 + q ** 4 / 5)


def polarisation_sum(q, massless):
    """Average of sum |e_mn s^m s^n|^2 over directions, from the projector itself."""
    m = n[:20000]
    k = np.column_stack([np.ones(len(m)), q * m])      # w = 1, metric (-,+,+,+)
    g = np.diag([-1.0, 1, 1, 1])
    s = np.zeros_like(k)
    s[:, 1], s[:, 0] = 1, k[:, 1]
    pk = k @ g
    if massless:
        pb = np.column_stack([np.ones(len(m)), -m]) @ g
        low = g + (np.einsum("ia,ib->iab", pk, pb) + np.einsum("ia,ib->iab", pb, pk)) / 2
        ps = np.einsum("ia,iab,ib->i", s, low, s)
        return (ps ** 2 * (1 - 1 / 2)).mean()
    low = g + np.einsum("ia,ib->iab", pk, pk) / (1 - q * q)
    ps = np.einsum("ia,iab,ib->i", s, low, s)
    return (ps ** 2 * (1 - 1 / 3)).mean()


light = polarisation_sum(1.0, True)
qs = np.array([0.3, 0.6, 0.9])
direct = np.array([q * polarisation_sum(q, False) / light for q in qs])
check("control: polarisation sums confirm the formula, with the 4/3 of a heavy graviton",
      np.abs(direct / (4 / 3 * seen(qs)) - 1).max() < 0.02 and abs(light - 4 / 15) < 3e-3,
      f"{direct.round(3)} against {(4 / 3 * seen(qs)).round(3)}")
grid = np.linspace(0, 1, 1001)
check("heavier states are never noisier per unit of strength", np.diff(seen(grid)).min() >= 0
      and abs(seen(1.0) - 1) < 1e-12)


def excess(masses, weights):
    """Noise at w = 1 and static force at distance 1/w, both relative to massless gravity."""
    q = np.sqrt(np.clip(1 - masses ** 2, 0, None))
    return 1 + (weights * seen(q)).sum(), 1 + (weights * np.exp(-masses)).sum()


ratios = []
for _ in range(5000):
    k = rng.integers(1, 8)
    noise, force = excess(rng.uniform(0, 3, k), 10 ** rng.uniform(-3, 5, k))
    ratios.append(noise / force)
check("vacuum noise is at most e times what the force at distance c/w allows", max(ratios) <= math.e,
      f"5000 random vacua, largest {max(ratios):.2f}")
noise, force = excess(np.array([0.1, 0.5]), np.array([-1e6, 1e6 * math.exp(0.4)]))
check("control: with negative weights the limit fails, so positivity does the work", noise > 100 * abs(force),
      f"noise {noise:.1e}, force {force:.2f}")

# --------------------------------------------------------------------------
print("\nE. The noise budget")
RHO_CRIT = 3 * (67.4e3 / 3.0857e22) ** 2 / (8 * math.pi * G)


def weight_density(h2, w):
    """Mass density of waves with strain variance h2 along one direction."""
    return 15 / 2 * h2 * w * w / (32 * math.pi * G)


w = C / L
h2 = 4 * two_phi                                      # h = 2 dL/L, dL^2/L^2 = 2 Phi
vac_h2 = zero_point(w / 2 / math.pi) * w / 2 / math.pi
quanta = h2 / vac_h2
print(f"     at 5 m: the proposed variance is {quanta:.1e} times the vacuum's")
rho = weight_density(h2, w)
check("as vacuum noise it would need gravity 10^33 times stronger at metre distances",
      quanta / math.e > 1e33, f"{quanta / math.e:.0e}")
check("as real waves it would outweigh the universe's mean density 10^15 times", 1e14 < rho / RHO_CRIT < 1e17,
      f"{rho:.1e} kg/m^3 against {RHO_CRIT:.1e}")
check("control: at half a quantum per mode the density formula returns the zero-point energy",
      abs(weight_density(vac_h2, w) * C * C / (2 * 4 * math.pi * (w / 2 / math.pi) ** 4 / C ** 3 * HP / 2) - 1) < 1e-9)
QUEST = 3e-20                                         # per sqrt(Hz), 13 to 80 MHz, reported in 2025


def loudest(f):
    """Strain noise if waves around f carried the whole mean density of the universe."""
    return math.sqrt(16 * G * RHO_CRIT / (15 * math.pi * f ** 3))


print(f"     20 MHz, per sqrt(Hz): QUEST limit {QUEST:.0e}; whole universe in waves {loudest(f0):.0e}; "
      f"vacuum {math.sqrt(zero_point(f0)):.0e}")
check("control: the loudest-wave formula agrees with the density formula",
      abs(weight_density(loudest(f0) ** 2 * f0, 2 * math.pi * f0) / RHO_CRIT - 1) < 1e-9)
check("everything the framework allows lies 9 or more powers of ten below today's limit",
      loudest(1.3e7) < 1e-9 * QUEST, f"{loudest(1.3e7):.0e} at 13 MHz")

# --------------------------------------------------------------------------
print("\nF. Equal area steps")
for name, alpha in (("8 pi", 8 * math.pi), ("4 ln 3", 4 * math.log(3))):
    step = alpha / 4                                  # eta = 1/4 in Planck units
    s0 = 2 * math.pi / step
    levels = step * np.arange(40)
    weights = np.exp(-levels)
    echo = abs((weights * np.exp(1j * levels * s0)).sum() / weights.sum())
    between = max(abs((weights * np.exp(1j * levels * s0 * t)).sum() / weights.sum())
                  for t in np.linspace(0.1, 0.9, 81))
    rapidity = 2 * math.pi * s0
    check(f"steps of {name} l_P^2: everything repeats after a boost of rapidity {rapidity:.1f}",
          abs(echo - 1) < 1e-9 and between < 0.9999 and abs(rapidity - 16 * math.pi ** 2 / alpha) < 1e-9)
chi = np.linspace(0.5, 60, 2000)
true = 1 / np.sinh(chi / 2) ** 2
check("in a boost-invariant vacuum correlations only die away", np.diff(true).max() < 0,
      f"{1 / math.sinh(math.pi) ** 2 * math.sinh(0.25) ** 2:.1e} of the value at 0.5 after rapidity 2 pi")

# --------------------------------------------------------------------------
print("\nG. Inflation")
P = 2.1e-9
MP = math.sqrt(HB * C / (8 * math.pi * G))            # reduced Planck mass


def new_room(H, slope):
    """Growth of the horizon entropy in one e-fold, by stepping H with dH/dN = -slope H."""
    energy = lambda x: x * MP * C * C / HB            # Hubble rate in 1/s
    ent = lambda x: math.pi * (C / energy(x)) ** 2 / LP ** 2
    dn = 1e-3
    return (ent(H * math.exp(-slope * dn)) / ent(H) - 1) * ent(H) / dn


rooms = [new_room(H, H * H / (8 * math.pi ** 2 * P)) for H in (1e-5, 1e-6)]
check("room for newly sealed entropy is 2/P nats per e-fold, at any energy scale",
      all(abs(r * P / 2 - 1) < 1e-3 for r in rooms), ", ".join(f"{r:.2e}" for r in rooms))

# --------------------------------------------------------------------------
print("\nH. Which message energies keep a charged hole near-extremal?")
for eps in (1e-2, 1e-4):
    Q2 = 1 - eps * eps
    after = lambda m: math.sqrt(1 - Q2 / (1 + m) ** 2)
    excess_mass = 1 - math.sqrt(Q2)
    check(f"eps = {eps:.0e}: dropping in the whole excess mass gives {after(excess_mass) / eps:.2f} eps, "
          f"dropping in M gives eps = {after(1.0):.2f}",
          abs(after(excess_mass) / eps - math.sqrt(2)) < 1e-3 and after(1.0) > 0.8)

print(f"\n{passed}/{total} checks passed")
raise SystemExit(passed != total)
