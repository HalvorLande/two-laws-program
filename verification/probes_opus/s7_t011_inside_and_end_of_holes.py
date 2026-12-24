"""Sprint 7, turn 11. The inside of a hole, how a hole ends, and the number n of the first room.

Part 1  A one-to-one rule: a hole gives off, on average over its ways, just what it takes up times a ratio of ways.
Part 2  An old hole is spread evenly over its ways. So it cannot fall asleep.
Part 3  Falling in: all but the last Planck time is told by row 7b, for every hole.
Part 4  How a hole ends, in numbers.
Part 5  n is free: one and the same kind of room for each n.

Run:  python -B -X utf8 -W error s7_t011_inside_and_end_of_holes.py      (a few seconds)
"""
import math

import numpy as np

rng = np.random.default_rng(11)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


G, c, hbar, kB = 6.6743e-11, 2.99792458e8, 1.054571817e-34, 1.380649e-23
SUN, YEAR = 1.98841e30, 3.15576e7
LP, TP, MP = math.sqrt(hbar * G / c**3), math.sqrt(hbar * G / c**5), math.sqrt(hbar * c / G)

print("--- 1. What goes in must come out")


def unitary(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / abs(np.diag(r)))


worst = 0.
for big, small, waves in ((60, 12, 7), (120, 40, 5), (90, 9, 20)):                # same energy: a large hole, or a smaller one and one of some waves
    n = big + small * waves
    for rule in (np.eye(n)[rng.permutation(n)], unitary(n)):
        p = abs(rule) ** 2                                                         # p[to, from]
        out = p[big:, :big].sum() / big                                            # mean over all ways of the large hole
        back = p[:big, big:].sum() / (small * waves)                               # mean over all ways of the small hole and the wave
        worst = max(worst, abs(out - back * small * waves / big))
check("For any one-to-one rule: mean giving off = mean taking up x (ways of the small hole and the wave) / (ways of the large one)", worst < 1e-12, f"misfit {worst:.0e}")

big, small, waves = 400, 100, 8
sleep = 0.9                                                                         # nine in ten ways of the large hole give nothing off
n = big + small * waves
rule = np.eye(n)
awake = np.arange(int(big * sleep), big)
target = big + rng.choice(small * waves, len(awake), replace=False)
rule[:, np.concatenate([awake, target])] = rule[:, np.concatenate([target, awake])]
p = abs(rule) ** 2
out, back = p[big:, :big].sum() / big, p[:big, big:].sum() / (small * waves)
check("Asleep in nine of ten ways: then the small hole takes up little, too. So a hole that takes up all that falls in cannot sleep", abs(out - .1) < 1e-12 and abs(back - .05) < 1e-12, f"gives off {out:.2f}, takes up {back:.2f}")

size = {"hole": 4000, "less 1": 2000, "less 2": 2000, "less both": 1000}              # found by the first fresh reader: more than two groups
flows = lambda x: {("less 1", "hole"): 100, ("less 2", "hole"): 100, ("less both", "less 1"): 100, ("less both", "less 2"): 100,
                   ("hole", "less 1"): 100 + x, ("hole", "less 2"): 100 - x, ("less 1", "less both"): 100 + x, ("less 2", "less both"): 100 - x}
even = all(sum(v for (a, _), v in flows(x).items() if a == g) == sum(v for (_, b), v in flows(x).items() if b == g) for x in (0, 100) for g in size)
check("With two kinds of waves counting alone fixes only the sum: the hole can give off 100 and 100, or 200 and 0, and takes up the same", even)
fair = []                                                                           # a hole in a bath as warm as itself. Each wave answers in proportion to what comes
for warm in (.5, 1., 2.):
    size_n = 60
    step = np.zeros((size_n, size_n))                                                # quanta come out and go in, as ways ask for
    for k in range(size_n):
        if k + 1 < size_n:
            step[k + 1, k] = (k + 1) * math.exp(-warm)
        if k:
            step[k - 1, k] = k
    step -= np.diag(step.sum(0))
    move = np.linalg.matrix_power(np.eye(size_n) + step * .7 / 20000, 20000)
    mean = np.arange(size_n) @ move                                                  # how full the wave is after, for each number before
    fair.append((mean[0], (1 - (mean[1] - mean[0])) / math.expm1(warm), abs((mean[2] - mean[1]) - (mean[1] - mean[0]))))
check("A hole in a bath as warm as itself: what it gives off by itself is (share that goes in) x (how full the bath is)", all(abs(a / b - 1) < 1e-6 and c < 1e-9 for a, b, c in fair), ", ".join(f"{a:.4f}" for a, _, _ in fair))
size_of = [50 * 4 ** k for k in range(4)]                                           # found by the sixth fresh reader: half of the ways are dark for ever if nothing comes, and yet all of them take up
to = {}
for k, many in enumerate(size_of):
    dark, bright = range(many // 2), list(range(many // 2, many))
    less = size_of[k - 1] if k else 0
    for w in dark:
        to[k, w, 0] = (k, (w + 1) % (many // 2), 0)
    for i in range(less):
        to[k - 1, i, 1] = (k, bright[i], 0)                                         # every way of the smaller hole takes up what comes
        to[k, bright[-1 - i], 0] = (k - 1, i, 1)
    for a, b in zip(bright[:len(bright) - less], bright[less:]):
        to[k, a, 0] = (k, b, 0)
for w in range(size_of[-1]):
    to[len(size_of) - 1, w, 1] = (len(size_of) - 1, w, 1)
give_off = np.mean([to[2, w, 0][2] for w in range(size_of[2])])
check("It holds in the mean only. A world in which every way takes up, half of them are dark for ever if left alone, and the mean is right to the last digit", len(set(to.values())) == len(to) and give_off == .25 and all(to[2, w, 1][0] == 3 for w in range(size_of[2])) and all(to[2, w, 0][2] == 0 for w in range(size_of[2] // 2)), f"mean {give_off}")
heat = lambda m: 1 / (8 * math.pi * m)
grow = lambda m, front: front + 4 * math.pi * m * m                                  # the logarithm of the number of ways
full = [1 / math.expm1(grow(20., c) - grow(20. - .01, c)) for c in (0., 1000.)]
check("How a hole shines and takes up says how its ways grow, but not a factor in front (Gemini, turn 20)", abs(full[0] / full[1] - 1) < 1e-6 and abs(full[0] * math.expm1(.01 / heat(20.)) - 1) < 1e-2, f"{full[0]:.4f}, {full[1]:.4f}")
late = 500.                                                                          # a hole that throws back late what it does not take up (found by the tenth fresh reader)
energy = np.linspace(.5, 1.5, 2001)
back, inn = math.sqrt(.7) * np.exp(1j * energy * late), np.full_like(energy, math.sqrt(.3))
kept = abs(back) ** 2 + inn ** 2
own_glow = inn ** 2 / math.expm1(1.)
check("A hole with an echo takes up the same share and gives off the same: what comes back comes 500 later, and nothing is lost (found by the tenth fresh reader)", np.allclose(kept, 1) and np.allclose(own_glow * math.expm1(1.), .3) and abs(np.gradient(np.unwrap(np.angle(back)), energy).mean() - late) < 1e-3)
AGE = 13.8e9
lives = lambda gram: AGE * (gram / 5e14) ** 3
feeds = 4 * math.pi * .7 * (6.674e-11 * 4e11) ** 2 * 5e17 / (.3 * 2.998e8) ** 3        # Bondi's formula, in the middle of a neutron star
sheds = 4e11 / (3 * lives(4e14) * 3.156e7)
check("Two holes of 4 x 10^14 g that become one live more than three times as long as the room is old. In a neutron star one takes up some thousand times what it gives off (tenth fresh reader)", lives(4e14) < AGE and lives(7.6e14) > 3 * AGE and 300 < feeds / sheds < 3e4, f"{lives(4e14):.1e}, {lives(7.6e14):.1e} years, {feeds / sheds:.0f} times")
turned = np.array([[.2, 0.], [.5, .3]])                                              # to, from: a hole that turns waves of the first kind into the second
kept_kind = np.diag([.2, .3])
own = lambda t: (np.ones(2) - t.sum(1), np.ones(2) - t.sum(0))                       # gives off, takes up, in units of how full the bath is
check("If a hole turned one kind of wave into another, each kind by itself would be off, and only the sum would hold. If waves keep their kind, each is right", not np.allclose(*own(turned)) and abs(own(turned)[0].sum() - own(turned)[1].sum()) < 1e-12 and np.allclose(*own(kept_kind)))

x = np.linspace(1e-6, 60, 600001)                                                     # energy over heat. Found by the second fresh reader: what waves draw out must be taken off
power = lambda f: float(((f[1:] + f[:-1]) / 2 * np.diff(x)).sum())
plain, light, matter = power(x**3 * np.exp(-x)), power(x**3 / np.expm1(x)), power(x**3 / (np.exp(x) + 1))
take, give = 1 / -np.expm1(-x), 1 / np.expm1(x)                                     # taken up in all, and given off by itself, if one in all goes in
check("In less out by itself is what the equation outside gives, and out is e^-x of in. That is Hawking's formula", np.allclose(take - give, 1) and np.allclose(give, take * np.exp(-x)))
check("Without that the power would be 8 % too small for light and 6 % too large for matter", abs(plain / light - .924) < .001 and abs(plain / matter - 1.056) < .001, f"{plain / light:.3f}, {plain / matter:.3f}")

print("--- 2. An old hole is spread evenly")
U = unitary(n)
emit = (U.conj().T[:, big:] @ U[big:, :])[:big, :big]                               # the question "has it given something off", asked of the large hole
mean = np.trace(emit).real / big
spread = {}
for paired in (1, 40, 4000):                                                       # how many ways the radiation from before has
    off = []
    for _ in range(12):
        psi = rng.normal(size=(big, paired)) + 1j * rng.normal(size=(big, paired))
        psi /= np.linalg.norm(psi)
        off.append((psi.conj() * (emit @ psi)).sum().real / mean - 1)
    spread[paired] = float(np.sqrt(np.mean(np.square(off))))
check("The more it is paired, the closer to the mean", spread[1] > 3 * spread[40] > 9 * spread[4000], ", ".join(f"{k} ways: {v:.4f}" for k, v in spread.items()))
heat = 1.5                                                                         # openness of the waves per openness lost by the hole (Page, about)
full = math.sqrt(heat / (1 + heat))
at_half = heat * (1 - .25) / .25
check("When a quarter of its mass is gone, a hole is full of pairs. At half of the mass the waves would need several times more than it has", .75 < full < .80 and 4 < at_half < 5, f"full at {full:.2f} of the mass, {at_half:.1f} times too much at half")
fits = []
for k in (2, 5, 7):                                                                # silent for k emission times: a share e^-k of all ways
    quiet = max(1, round(20000 * math.exp(-k)))
    for _ in range(200):
        w = rng.exponential(size=20000) * np.where(np.arange(20000) < quiet, math.exp(rng.uniform(0, 2 * k)), 1.)
        w /= w.sum()
        fits.append(w[:quiet].sum() * math.log(20000 / quiet) <= (w * np.log(w * 20000)).sum() + math.log(2) + 1e-9)
even = np.where(np.arange(20000) < quiet, 1 / quiet, 0.)
lack = float((even[:quiet] * np.log(even[:quiet] * 20000)).sum())
check("A hole that is silent for k emission times lacks openness by k, or by (odds of silence) x k less one bit", all(fits) and abs(lack - 7) < .05, f"600 cases, {lack:.2f} for k = 7")

print("--- 3. Falling in")


def time_inside(M, start, end, steps=200000):
    """Own time from radius `start` to `end`, let go at rest at the edge. Units of Planck. M is half the edge's radius."""
    x = np.linspace(math.sqrt(end / (2 * M)), math.sqrt(start / (2 * M)), steps)      # r = 2M x^2
    f = lambda x: 2 * x ** 2 / np.sqrt(np.maximum(1 - x ** 2, 1e-300))
    mid = (x[1:] + x[:-1]) / 2
    return 2 * M * (f(mid) * np.diff(x)).sum()


per_sun = math.pi * G * SUN / c**3
check("Longest time from the edge to the end: pi M, 15.5 millionths of a second for each mass of the sun", abs(time_inside(1., 2 - 1e-12, 0.) / math.pi - 1) < 2e-3 and abs(per_sun - 15.5e-6) < 1e-7, f"{per_sun * 1e6:.2f} us; Milky Way {per_sun * 4.3e6:.0f} s; M87* {per_sun * 6.5e9 / 3600:.0f} h")
left = []
for mass in (1e6 * MP, 5e11, SUN, 6.5e9 * SUN):
    M = mass / MP
    r = (2 * M) ** (1 / 3)                                                         # there the tide 2M/r^3 is one in units of Planck
    left.append(time_inside(M, r, 0.))
check("Where the tide gets as large as Planck's, two thirds of a Planck time are left, for every hole", all(abs(x - 2 / 3) < 2e-3 for x in left), ", ".join(f"{x:.4f}" for x in left))
r_sun = (2 * SUN / MP) ** (1 / 3) * LP
check("For a hole like the sun that is 10^-22 m from the end", 5e-23 < r_sun < 2e-22, f"{r_sun:.1e} m")

print("--- 4. How a hole ends")
late = 13.8e9 * YEAR / (1.02e12) ** 3                                              # Carr and others 2020: 1.02 x 10^15 g x (kinds / 15.35)^(1/3) lasts until today
check("With the kinds that a cool hole gives off (1.9 against 15.35 for a hot one) the hole that ends today had 5.1 x 10^14 g", abs(1.02e15 * (1.9 / 15.35) ** (1 / 3) / 5.1e14 - 1) < .01)
last = (1 / late) ** (1 / 3)
T = lambda m: hbar * c**3 / (8 * math.pi * G * m * kB) * kB / 1.602e-10             # in GeV
check("In its last second: about 10^9 g, a heat of about 10^4 GeV, and the energy of millions of the largest bombs", 3e5 < last < 2e6 and 3e3 < T(last) < 4e4, f"{last * 1e3:.1e} g, {T(last):.0f} GeV, {last * c**2 / 4.184e15:.1e} megatons")
sleepers = {m: (m * 1e-3) ** 3 * late / YEAR for m in (1e6, 1e8, 1e10)}
check("Holes of 10^6 to 10^10 g are gone within ten minutes of the beginning", all(v * YEAR < 600 for v in sleepers.values()) and sleepers[1e8] * YEAR < 1, ", ".join(f"{m:.0e} g: {v * YEAR:.1e} s" for m, v in sleepers.items()))
ways = {R: math.pi * R**2 / math.log(2) for R in (10, 3, 1)}
check("When it is ten Planck lengths wide in radius it hides at most 453 bits, at one Planck length 4 or 5", round(ways[10]) == 453 and 4 < ways[1] < 5, str({k: round(v, 1) for k, v in ways.items()}))
store = 4 * math.pi * (1e9 / 1e3 / MP) ** 2 / math.log(2)
check("A left-over that keeps all that fell into a hole of 10^9 g would need 10^29 bits or so in one Planck length", 1e28 < store < 1e30, f"{store:.1e} against {ways[1]:.1f}")

print("--- 5. The number n")
ratios = []
for want in (10., 1e5, 9.5e8, 1e12):                                               # one piece x up or down, e^x times as many ways above
    x = 1e-3
    pace = want / (x * (math.exp(x / 2) - math.exp(-x / 2)))                             # n = pace x^2, with some 2 pace pieces per crossing, half of them up
    grow = pace * x * (math.exp(x / 2) - math.exp(-x / 2))
    wide = pace * x**2 * (math.exp(x / 2) + math.exp(-x / 2))
    ratios.append(grow / wide)
check("Growth is half the spread squared for each n from 10 to 10^12. So nothing in the row picks one", all(abs(r - .5) < 1e-6 for r in ratios))
Q = 2 / 5 * math.sqrt(2.1e-9)
lo, hi = 9.5e8 * (Q / 1e-4) ** 2, 9.5e8 * (Q / 1e-6) ** 2
check("Stars like ours need spots between 10^-6 and 10^-4 (Tegmark and Rees): n between some 10^7 and some 10^11", 1e7 < lo < 1e8 and 1e11 < hi < 1e12, f"{lo:.1e} to {hi:.1e}, measured 9.5e8")
print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
