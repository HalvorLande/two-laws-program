"""Sprint 17, turn 7 (Opus). Seams 1 and 2: along what does one count the moments, along one room or over all rooms of the whole?

Behind the edge of a room with dark energy new rooms keep coming loose: space grows by e^3 per crossing (R/c), so one room becomes about twenty.
If a false thinker there counts as much as one here, the windows of future A and B change. Turns 1 to 6 counted along one room and did not say so.

Part 1  Rooms that part and end by chance: both counts, by an exact tree and by formula.
Part 2  Future A (ends by chance): windows in both counts.
Part 3  Future B (growth): what growth is enough in both counts.
Part 4  A longest life in both counts.

Units: Planck. S = pi R^2. Cost of a false thinker of mass E in a room of radius R: K = 2 pi E R.
Run:  python -B -X utf8 -W error s17_t007_one_room_or_all.py [seed]
"""
import math
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


R = 1.66e26 / 1.616e-35                                                     # the last room, from the measured dark energy
E = 1.5 / 2.176e-8                                                          # 1.5 kg
K = 2 * math.pi * E * R
YEAR = 3.156e7 / 5.391e-44
SUN = 1.989e30 / 2.176e-8
hole = 5120 * math.pi * SUN ** 3
print(f"       R = {R:.2e}, E = {E:.2e}, K = {K:.2e}, life of a hole of one sun = {hole:.1e}")

print("--- 1. Rooms that part")


def one_tree(n, q, depth):
    """each room parts into n per crossing, each of these lives on with odds q; room-crossings lived, over all rooms, and along one line of descent"""
    alive, whole = 1, 1
    for _ in range(depth):
        alive = rng.binomial(n * alive, q) if alive else 0
        whole += alive
    line = 1
    while line < depth and rng.random() < q:
        line += 1
    return whole, line


n = 20                                                                      # e^3 = 20.1
for m in (0.3, 0.6):                                                        # mean number of rooms that follow one room
    q = m / n
    t = np.array([one_tree(n, q, 60) for _ in range(20000)])
    mean, err = t.mean(0), t.std(0) / math.sqrt(len(t))
    ok = abs(mean[0] - 1 / (1 - m)) < 4.5 * err[0] and abs(mean[1] - 1 / (1 - q)) < 4.5 * err[1]
    check(f"n q = {m}: room-crossings over all rooms = 1/(1 - nq), along one room = 1/(1 - q)", ok, f"{mean[0]:.3f} against {1 / (1 - m):.3f}; {mean[1]:.4f} against {1 / (1 - q):.4f}")
total = lambda g, steps: math.fsum(math.exp((3 - g) * k) for k in range(steps))
one = lambda g, steps: math.fsum(math.exp(-g * k) for k in range(steps))
check("The odds g of an end per crossing: along one room every g > 0 gives a finite sum, over all rooms only g > 3", abs(total(3.1, 4000) - 1 / (1 - math.exp(-.1))) < 1e-9 and total(2.9, 4000) > 1e170 and abs(one(.01, 40000) - 1 / (1 - math.exp(-.01))) < 1e-6)

print("--- 2. Future A in both counts")
log10_long = K / math.log(10)
limit_all = R / 3
check("Along one room: a hole of one sun fits in, by far", math.log10(hole) < log10_long / 1e60, f"10^{math.log10(hole):.0f} against 10^({log10_long:.1e}) Planck times")
check("Over all rooms: the mean life of a room must be below R/3. No hole of a star's mass lives to its end there", limit_all < hole and hole / limit_all > 1e56, f"R/3 = {limit_all / YEAR / 1e9:.1f} billion years; the hole needs {hole / limit_all:.0e} times as long")
M_max = (limit_all / (5120 * math.pi)) ** (1 / 3) * 2.176e-8
check("The largest hole that is gone within R/3 is far smaller than any star", M_max < 1e13, f"{M_max:.1e} kg")
N = math.pi * R ** 2
check("`kept` over all rooms: in the time that light needs through the room, the bound N(1 - exp(-s/T)) allows nearly everything to be lost", 1 - math.exp(-R / limit_all) > .95, f"share {1 - math.exp(-3):.3f} of N = {N:.1e}")

print("--- 3. Future B in both counts")


# The sums below use steps of 1e-4 to 3e-4 in R; their own error is about (2 pi E h)^2/12, below 1e-5.
def log_weight(E_, growth, x_end, whole, R0=5., steps=400001):
    """log of the false records up to radius x_end. `growth(R)` = dS/dt. dt = 2 pi R dR / growth. Rooms that have parted: exp(3 int dt/R)"""
    r = np.linspace(R0, x_end, steps)
    g = growth(r)
    dt = 2 * math.pi * r / g
    h = r[1] - r[0]
    parted = np.r_[0, np.cumsum((3 * dt / r)[1:] + (3 * dt / r)[:-1]) * h / 2] if whole else np.zeros_like(r)
    f = parted - 2 * math.pi * E_ * r + np.log(dt)
    top = f.max()
    return top + math.log(np.trapezoid(np.exp(f - top), r)), r[f.argmax()]


for E_ in (2., 5.):
    crit = 3 / E_
    a1, p1 = log_weight(E_, lambda r: np.full_like(r, crit * 1.25), 60, True)
    a2, p2 = log_weight(E_, lambda r: np.full_like(r, crit * 1.25), 120, True)
    b1, _ = log_weight(E_, lambda r: np.full_like(r, crit * .8), 60, True)
    b2, _ = log_weight(E_, lambda r: np.full_like(r, crit * .8), 120, True)
    c1, _ = log_weight(E_, lambda r: np.full_like(r, crit * .01), 60, False)
    c2, _ = log_weight(E_, lambda r: np.full_like(r, crit * .01), 120, False)
    # above the threshold the rest of the sum is known: int 2 pi r/g exp(-(2 pi E - 6 pi/g)(r) - 6 pi R0/g) dr
    g = crit * 1.25
    lam = 2 * math.pi * E_ - 6 * math.pi / g
    exact = math.log(2 * math.pi / g * (5 / lam + 1 / lam ** 2)) - 2 * math.pi * E_ * 5
    check(f"E = {E_}: over all rooms the sum is finite if the room grows by more than 3/E per Planck time, and endless below that. Along one room any growth will do",
          abs(a1 - a2) < 1e-6 and abs(a2 - exact) < 1e-4 and b2 > b1 + 20 and abs(c1 - c2) < 1e-5, f"above {a2:.3f} (formula {exact:.3f}), below {b1:.0f} then {b2:.0f}")
w1 = 2 / 3 * (3 / E) / (2 * math.pi * R)
check("In terms of dark energy: 1 + w > 2/K", abs(w1 * K / 2 - 1) < 1e-12, f"1 + w > {w1:.1e}, far below anything that can be measured")
# drift in small pieces: sigma^2/2 per CROSSING, so dS/dt = sigma^2/(2R)
sig2 = 40.
d1, _ = log_weight(1., lambda r: sig2 / (2 * r), 60, False)
d2, _ = log_weight(1., lambda r: sig2 / (2 * r), 120, False)
e1, _ = log_weight(1., lambda r: sig2 / (2 * r), 60, True)
e2, _ = log_weight(1., lambda r: sig2 / (2 * r), 120, True)
check("Growth in small pieces with a fixed spread per crossing (`drift`) saves the records along one room, and not over all rooms, however large the spread", abs(d1 - d2) < 1e-5 and e2 > e1 + 100, f"along one {d2:.2f}; over all {e1:.0f}, then {e2:.0f}")
need = 6 * R / E
check("Over all rooms `drift` would need a spread that grows with the room: sigma^2 > 6R/E", abs((need / (2 * R)) / (3 / E) - 1) < 1e-12, f"now {need:.0e} per crossing, a share of {math.sqrt(need) / N:.0e} of the room")

print("--- 4. A longest life")
T_all = K * R / 3
M_T = (T_all / (5120 * math.pi)) ** (1 / 3) / SUN
check("Over all rooms a longest life T keeps the records true if exp(3T/R - K) is small: T < KR/3. A hole of one sun fits in, the largest do not", hole < T_all and M_T < 1e6, f"T < {T_all:.1e}; holes up to {M_T:.0e} suns")

print(f"\n{sum(results)}/{len(results)} passed")
sys.exit(0 if all(results) else 1)
