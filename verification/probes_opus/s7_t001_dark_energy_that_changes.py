"""Sprint 7, turn 1. Dark energy that changes: what the chain allows, and what DESI DR2 says.

Part 1  Still: what looks the same however one moves has w = -1, and a field that rolls does not look the same.
Part 2  The data and the machine: can we get DESI's own numbers back?
Part 3  Row 15 against the data: all dark energy that never gets denser, whatever its history.
Part 4  Two redshifts are enough: the test without any model of dark energy.
Part 5  The way out: dark matter that gives something away. How much must it give?
Part 6  A world that obeys row 15 at every moment and still looks as if it did not.
Part 7  How long can a dip below -1 last?
Part 8  What rests on what.

Data: DESI DR2 (arXiv:2503.14738, table 4, digits from the CobayaSampler/bao_data files) and the prior from the
oldest light in its appendix A. No supernovae here. Flat space, neutrinos with 0.06 eV in all.

Run:  python -B -X utf8 -W error s7_t001_dark_energy_that_changes.py      (about 40 seconds)
"""
import math
import re
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import null_space
from scipy.optimize import least_squares

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


print("--- 1. Still")
eta = np.diag([-1., 1, 1, 1])


def boost(v, axis):
    g = 1 / math.sqrt(1 - v * v)
    m = np.eye(4)
    m[0, 0] = m[axis, axis] = g
    m[0, axis] = m[axis, 0] = -g * v
    return m


pairs = [(i, j) for i in range(4) for j in range(i, 4)]


def basis(i, j):
    t = np.zeros((4, 4))
    t[i, j] = t[j, i] = 1
    return t


rows = np.vstack([np.array([(b.T @ basis(*p) @ b - basis(*p)).ravel() for p in pairs]).T for b in (boost(.3, 1), boost(.5, 2), boost(.2, 3))])
left = null_space(rows, rcond=1e-10)
table = sum(left[k, 0] * basis(*p) for k, p in enumerate(pairs))
check("Energy that looks the same however one moves is a multiple of the metric. So pressure = -density", left.shape[1] == 1 and np.allclose(table / table[1, 1], eta, atol=1e-9))
roll = .1                                                                          # share of the density that is motion
moving = np.diag([1., -1 + 2 * roll, -1 + 2 * roll, -1 + 2 * roll])                # a field that rolls
seen = boost(.01, 1).T @ moving @ boost(.01, 1)
check("A field that rolls has a wind: who moves against it sees energy flow by", abs(seen[0, 1]) > 1e-3 and np.allclose(boost(.01, 1).T @ eta @ boost(.01, 1), eta), f"{abs(seen[0, 1]):.4f} of its density at 1 % of the speed of light")

print("--- 2. The data and the machine")
Z = np.array([.295, .51, .51, .706, .706, .934, .934, 1.321, 1.321, 1.484, 1.484, 2.33, 2.33])
KIND = "VMHMHMHMHMHHM"
DATA = np.array([7.94167639, 13.58758434, 21.86294686, 17.35069094, 19.45534918, 21.57563956, 17.64149464, 27.60085612, 14.17602155, 30.51190063, 12.81699964, 8.631545674846294, 38.988973961958784])
COV = np.zeros((13, 13))
COV[0, 0] = 5.78998687e-3
BLOCKS = ((2.83473742e-2, -3.26062007e-2, 1.83928040e-1), (3.23752442e-2, -2.37445646e-2, 1.11469198e-1), (2.61732816e-2, -1.12938006e-2, 4.04183878e-2),
          (1.05336516e-1, -2.90308418e-2, 5.04233092e-2), (5.83020277e-1, -1.95215562e-1, 2.68336193e-1), (1.02136194e-2, -2.31395216e-2, 2.82685779e-1))
for i, (a, b, d) in zip(range(1, 13, 2), BLOCKS):
    COV[i:i + 2, i:i + 2] = [[a, b], [b, d]]
OLD = np.array([.01041, .02223, .14208])                                           # angle of the sound, baryons, baryons + cold dark matter
OLDCOV = 1e-9 * np.array([[.006621, .12444, -1.1929], [.12444, 21.344, -94.001], [-1.1929, -94.001, 1488.4]])
white, whiteold = (np.linalg.cholesky(np.linalg.inv(m)).T for m in (COV, OLDCOV))
LIGHT, SPEED, TNU = 2.4728e-5, 299792.458, 1.95176 / 11604.518
node, weight = np.polynomial.laguerre.laggauss(40)
heavy = lambda y: (weight * np.exp(node) * node ** 2 * np.sqrt(node ** 2 + np.atleast_1d(y)[:, None] ** 2) / (np.exp(node) + 1)).sum(1)
ONE = 7 / 8 * (4 / 11) ** (4 / 3) * (3.044 / 3) * LIGHT
lnA = np.linspace(0, math.log(1e7), 4000)
HEAVY = heavy(.06 / TNU / np.exp(lnA)) / (7 * math.pi ** 4 / 120)
NU0 = 6.4e-4


def known(z, wbc):
    """Light, neutrinos, baryons and cold dark matter, in units of the density for H = 100."""
    z = np.asarray(z, float)
    return LIGHT * (1 + z) ** 4 + ONE * (1 + z) ** 4 * (2 + np.interp(np.log1p(z), lnA, HEAVY)) + wbc * (1 + z) ** 3


ln = np.concatenate([np.linspace(0, math.log(6), 1201), np.linspace(math.log(6), math.log(1100), 801)[1:]])
zz = np.expm1(ln)


def freeze(wb, wm):
    g1, g2 = .0783 * wb ** -.238 / (1 + 39.5 * wb ** .763), .560 / (1 + 21.1 * wb ** 1.81)
    return 1048 * (1 + .00124 * wb ** -.738) * (1 + g1 * wm ** g2)


drag = lambda wb, wbc: 147.05 * (wb / .02236) ** -.13 * (wbc / .1432) ** -.23 * (3.044 / 3.04) ** -.1


def predict(wb, wbc, dark, fix):
    way = SPEED / (100 * np.sqrt(known(zz, wbc) + dark(zz)))
    far = np.concatenate([[0], np.cumsum((way[1:] * (1 + zz[1:]) + way[:-1] * (1 + zz[:-1])) / 2 * np.diff(ln))])
    zs = float(freeze(wb, wbc + NU0))
    end = np.linspace(ln[-1], math.log1p(zs), 3)
    last = far[-1] + np.trapezoid(SPEED / (100 * np.sqrt(known(np.expm1(end), wbc) + dark(np.expm1(end)))) * np.exp(end), end)
    r = np.linspace(0, math.sqrt(1 / (1 + zs)), 1201)[1:]
    a = r * r
    f = SPEED / np.sqrt(3 * (1 + 31500 * wb * (2.7255 / 2.7) ** -4 * a)) / (100 * np.sqrt(known(1 / a - 1, wbc)) * a * a) * 2 * r
    sound = fix * np.trapezoid(np.concatenate([[f[0]], f]), np.concatenate([[0], r]))
    rd = drag(wb, wbc)
    m, h = np.interp(np.log1p(Z), ln, far) / rd, np.interp(np.log1p(Z), ln, way) / rd
    return np.array([{"M": m[i], "H": h[i], "V": (Z[i] * m[i] ** 2 * h[i]) ** (1 / 3)}[k] for i, k in enumerate(KIND)]), sound / last


# one number is set by the standard fit of Planck 2018 (0.02237, 0.1200, 67.36 gives 0.0104110)
FIX = .0104110 / predict(.02237, .1424, lambda z: 0 * z + .6736 ** 2 - float(known(0, .1424)), 1.)[1]


def miss(wb, wbc, dark):
    o, t = predict(wb, wbc, dark, FIX)
    return np.concatenate([white @ (o - DATA), whiteold @ (np.array([t, wb, wbc]) - OLD)])


check("Our short formula for the sound horizon is off by about one in a thousand, and is set right once", abs(FIX - 1) < .0015, f"{FIX:.5f}")
still = least_squares(lambda p: miss(p[0] / 100, p[1], lambda z: 0 * z + p[2]), [2.223, .142, .31], x_scale=[.01, .001, .01])
CHI0 = 2 * still.cost
check("Dark energy that never changes fits: 14.7 for 16 numbers and 3 free ones", abs(CHI0 - 14.7) < .1, f"{CHI0:.2f}")
usual = lambda p: lambda z: p[2] * (1 + z) ** (3 * (1 + p[3] + p[4])) * np.exp(-3 * p[4] * z / (1 + z))
cpl = least_squares(lambda p: miss(p[0] / 100, p[1], usual(p)), [2.223, .142, .27, -.6, -1.2], x_scale=[.01, .001, .01, .1, .3])
p = cpl.x
H2 = float(known(0, p[1])) + p[2]
check("The usual fit (w0, wa) gains 7.8. DESI has 8.0 for the same data", abs(CHI0 - 2 * cpl.cost - 8.0) < .4, f"{CHI0 - 2 * cpl.cost:.2f}")
check("Its numbers are DESI's: Omega_m = 0.353 +- 0.021, w0 = -0.42 +- 0.21, wa = -1.75 +- 0.58", abs((p[1] + NU0) / H2 - .353) < .01 and abs(p[3] + .42) < .1 and abs(p[4] + 1.75) < .25, f"{(p[1] + NU0) / H2:.3f}, {p[3]:.2f}, {p[4]:.2f}")

print("--- 3. Row 15 against the data")
KNOT = np.array([0, .1, .2, .3, .4, .5, .6, .7, .8, .9, 1, 1.15, 1.3, 1.5, 1.75, 2, 2.3, 2.7, 3.5, 5, 10, 30])
LK, n = np.log1p(KNOT), len(KNOT)
line = lambda v: lambda z: np.interp(np.log1p(z), LK, v)


def best(f, starts, low, high):
    return min((least_squares(f, s, bounds=(low, high), x_scale=np.maximum(np.abs(np.array(s)), .02) * .1 + 1e-3, max_nfev=400) for s in starts), key=lambda r: r.cost)


up = best(lambda p: miss(p[0] / 100, p[1], line(p[2] + np.concatenate([[0], np.cumsum(p[3:])]))),
          [[2.24, .14, .326] + [1e-4] * (n - 1), [2.24, .14, .28] + [.005] * (n - 1), [2.22, .142, .25] + [.02] * 6 + [1e-3] * (n - 7)], [2, .12, 0] + [0] * (n - 1), [2.5, .16, 1] + [2] * (n - 1))
free = best(lambda p: miss(p[0] / 100, p[1], line(p[2:])), [[2.24, .14] + [.326] * n], [2, .12] + [0] * n, [2.5, .16] + [3] * n)
GAIN15, GAINALL = CHI0 - 2 * up.cost, CHI0 - 2 * free.cost
check("Of all histories in which dark energy never gets denser, the best gains less than 0.6", 0 <= GAIN15 < .6, f"{GAIN15:.2f}, with {n - 1} free steps")
check("If it may do what it likes, the best gains 13 or more (22 free numbers)", GAINALL > 13, f"{GAINALL:.2f}")
check("So nearly all that the usual fit gains here lies on the side that row 15 forbids", GAIN15 < .1 * (CHI0 - 2 * cpl.cost), f"{GAIN15:.2f} of {CHI0 - 2 * cpl.cost:.2f}")

print("--- 4. Two redshifts are enough")
rng = np.random.default_rng(1)
N = 200000
d = DATA + rng.normal(size=(N, 13)) @ np.linalg.cholesky(COV).T
o = OLD + rng.normal(size=(N, 3)) @ np.linalg.cholesky(OLDCOV).T
at = [i for i, k in enumerate(KIND) if k == "H"]
h2 = (SPEED / (d[:, at] * drag(o[:, 1], o[:, 2])[:, None]) / 100) ** 2
thin = np.array([float(known(z, 0.)) for z in Z[at]])
pull = {}
for i in range(6):
    for j in range(i + 1, 6):
        zi, zj = Z[at][i], Z[at][j]
        om = (h2[:, j] - h2[:, i] - thin[j] + thin[i]) / ((1 + zj) ** 3 - (1 + zi) ** 3)
        gap = om - o[:, 2]
        pull[zi, zj] = gap.mean() / gap.std(), om.mean(), om.std()
low = min(pull, key=lambda k: pull[k][0])
check("In no pair of redshifts does the expansion slow down too little by more than 2 standard deviations", pull[low][0] > -2, f"worst {low}: {pull[low][0]:.2f}")
wide = pull[.51, 2.33]
check("Over the longest stretch it asks for 0.1392 +- 0.0040 of matter. The oldest light says 0.1421", abs(wide[1] - .1392) < .0004 and abs(wide[2] - .0040) < .0003, f"{wide[1]:.4f} +- {wide[2]:.4f}, {wide[0]:.2f}")

print("--- 5. Dark matter that gives something away")
say = {}
for name, Om, h, w0, wa in (("DESI+CMB", .353, .636, -.42, -1.75), ("Pantheon+", .3114, .6751, -.838, -.62), ("Union3", .3275, .6591, -.667, -1.09), ("DESY5", .3191, .6674, -.752, -.86)):
    z = np.linspace(0, 12, 24001)
    cold = Om * h * h - .0222 - NU0
    X = (1 - Om) * h * h * (1 + z) ** (3 * (1 + w0 + wa)) * np.exp(-3 * wa * z / (1 + z))
    share = -(1 + w0 + wa * z / (1 + z)) * X / (cold * (1 + z) ** 3)
    say[name] = share.max(), z[share.argmax()]
check("Read as true, DESI's four mean curves ask dark matter to have lost at least 5 to 10 % by redshift 0.8 or 0.9", all(.05 < s < .105 and .7 < zq < .95 for s, zq in say.values()), ", ".join(f"{k} {s:.3f} at {zq:.2f}" for k, (s, zq) in say.items()))
fine = np.linspace(0, math.log(1101), 4001)
AA, MID = np.exp(fine), (np.exp(fine[1:]) + np.exp(fine[:-1])) / 2


def exchange(wc, d, zt, x0, to):
    """Dark matter loses the share d around redshift zt. It goes to dark energy, or to something that thins out as a^-6."""
    s = .5 * (1 + np.tanh((math.log1p(zt) - fine) / .25))
    g = 1 - d * s / s[0]
    dg = np.diff(g)
    if to == "dark energy":
        rest = x0 - np.concatenate([[0], np.cumsum(wc * MID ** 3 * dg)])
    else:
        rest = x0 + AA ** 6 * np.concatenate([np.cumsum((wc * MID ** -3 * dg)[::-1])[::-1], [0]])
    X = wc * AA ** 3 * (g - 1) + rest
    return lambda z: np.interp(np.log1p(z), fine, X), rest.min()


def with_loss(d, zt, to, thaw):
    def f(p):
        dark, least = exchange(p[1] - p[0] / 100, d, zt, p[2], to)
        t = p[3] if thaw else 0.
        return np.append(miss(p[0] / 100, p[1], lambda z: dark(z) + t * (1 - np.exp(-z / .3))), 200 * max(0, -least - t))
    return CHI0 - 2 * least_squares(f, [2.23, .1415, .30, .02], bounds=([2, .12, 0, 0], [2.5, .16, 1, 2]), x_scale=[.01, .001, .01, .01]).cost


simple = {d: with_loss(d, 3, "dark energy", False) for d in (.01, .02, .03)}
check("If dark matter gives 3 % to a dark energy at -1 around redshift 3, the fit gains 3.2. One number more, and its time", abs(simple[.03] - 3.2) < .3 and simple[.01] < simple[.02] < simple[.03], ", ".join(f"{d}: {v:.2f}" for d, v in simple.items()))
both = {d: with_loss(d, 2, "dark energy", True) for d in (.03, .06, .08)}
away = {d: with_loss(d, 5, "elsewhere", True) for d in (.03, .06)}
check("If dark energy also thins out late, a loss of 6 to 8 % gains 6.5 to 7.1. That is as good as the usual fit", 6.3 < both[.06] < both[.08] < 7.8, ", ".join(f"{d}: {v:.2f}" for d, v in both.items()))
check("It need not go to dark energy at all: the same if it is just lost, around redshift 5", away[.06] > 6, ", ".join(f"{d}: {v:.2f}" for d, v in away.items()))

print("--- 6. A lawful world that looks forbidden")


def world(beta, slope, Oc=.26, Ob=.05, Or=9e-5):
    """A field that rolls and makes dark matter lighter. All of it above -1."""
    def f(x, y, V):
        q, v = y
        m, r, U = Oc * math.exp(-beta * q - 3 * x), Or * math.exp(-4 * x) + Ob * math.exp(-3 * x), V * math.exp(-slope * q)
        hh = (m + r + U) / (1 - v * v / 6)
        turn = -1.5 * (m + r + U + hh * v * v / 6 + Or * math.exp(-4 * x) / 3 + hh * v * v / 6 - U) / hh
        return [v, -(3 + turn) * v + 3 * (slope * U + beta * m) / hh]
    lo, hi = .2, 3.
    for _ in range(36):
        V = (lo + hi) / 2
        s = solve_ivp(f, [-7., 0], [0, 0], args=(V,), rtol=1e-7, atol=1e-9, dense_output=True)
        q, v = s.y[:, -1]
        lo, hi = (lo, V) if (Or + Ob + Oc * math.exp(-beta * q) + V * math.exp(-slope * q)) / (1 - v * v / 6) > 1 else (V, hi)
    x = np.linspace(-1.2, 0, 400)
    q, v = s.sol(x)
    m, U = np.exp(-beta * q), V * np.exp(-slope * q)
    motion = (Or * np.exp(-4 * x) + Ob * np.exp(-3 * x) + Oc * m * np.exp(-3 * x) + U) / (1 - v * v / 6) * v * v / 6
    seems = motion + U + Oc * (m - 1) * np.exp(-3 * x)
    return np.exp(-x) - 1, (motion - U) / (motion + U), -1 - np.gradient(np.log(seems), x) / 3, m


z, own, seems, m = world(.05, .5)
near = lambda x: int(np.argmin(abs(z - x)))
check("Its dark energy is above -1 at every moment", own.min() > -1, f"{own.min():.3f} to {own.max():.3f}")
check("Whoever takes dark matter to be kept reads -0.96 today, -1.03 at redshift 1 and -1.18 at redshift 2", abs(seems[-1] + .963) < .01 and abs(seems[near(1)] + 1.035) < .01 and abs(seems[near(2)] + 1.182) < .02, f"{seems[-1]:.3f}, {seems[near(1)]:.3f}, {seems[near(2)]:.3f}")
check("Dark matter has lost 3 %, and pulls on itself 0.5 % more than gravity does", abs(m[-1] - .969) < .003 and abs(2 * .05 ** 2 - .005) < 1e-9, f"{m[-1]:.3f}")

print("--- 7. How long can a dip last?")
G, hbar, c = 6.6743e-11, 1.0546e-34, 2.998e8
density = .685 * 3 * (2.19e-18) ** 2 / (8 * math.pi * G) * c * c                    # J per cubic metre
deep = .18 * density
shared = hbar * 2.9e9 / (math.pi * deep)                                           # all the openness of light and neutrinos, built up at the speed of light
pairs_ = (hbar * c / deep) ** .25 / c                                              # empty space, squeezed: depth x time^4 is at most about hbar/c^3
check("A dip to -1.18 lasts at most about 10^-15 s if known heat pays, and about 10^-12 s if squeezed empty space does", 5e-16 < shared < 2e-15 and 1e-13 < pairs_ < 1e-12, f"{shared:.0e} s, {pairs_:.0e} s")

print("--- 8. What rests on what")
ROOT = Path(__file__).resolve().parents[2]
page = next(q for q in (ROOT / "collab/from_opus/frozen_s6/1_chain.md", *(ROOT / "docs").glob("toe_sprint6*/frozen_s6/1_chain.md")) if q.is_file()).read_text(encoding="utf-8")
chain = {}
for l in page.split("\n"):
    cell = [x.strip() for x in l.split("|")]
    if len(cell) > 8 and "/" in cell[-2] and cell[1] not in ("Id", "---"):
        chain[cell[1].replace(" *", "")] = cell[4].split(), cell[5]


def turned(slope):
    """Dark energy that rolls down exp(-slope x). How much of the turning of the oldest light does light get that was scattered again at redshift 8?"""
    from scipy.integrate import solve_ivp

    def go(x, y, top):
        m, r, u = .31 * math.exp(-3 * x), 9e-5 * math.exp(-4 * x), top * math.exp(-slope * y[0])
        h2 = (m + r + u) / (1 - y[1] ** 2 / 6)
        push = -1.5 * (m + 4 * r / 3) / h2 - y[1] ** 2 / 2
        return [y[1], -(3 + push) * y[1] + 3 * slope * u / h2]

    low, high = .1, 5.
    for _ in range(30):
        top = (low + high) / 2
        s = solve_ivp(go, [-9, 0], [0, 0], args=(top,), rtol=1e-8, atol=1e-12, dense_output=True)
        full = (.31 + 9e-5 + top * math.exp(-slope * s.y[0, -1])) / (1 - s.y[1, -1] ** 2 / 6)
        low, high = (top, high) if full < 1 else (low, top)
    return (s.y[0, -1] - s.sol(-math.log(9))[0]) / (s.y[0, -1] - s.sol(-math.log(1101))[0])


twist = [turned(b) for b in (.3, 1.)]
check("If dark energy turns the light, light scattered again at redshift 8 is turned by nearly as much, more than 99 % (found by the ninth fresh reader)", all(.99 < t < 1 for t in twist), ", ".join(f"{t:.4f}" for t in twist))


def tracked(steep, flat):
    """Dark energy exp(-steep x) + m exp(-flat x). It goes with light and matter early on, and flattens late. It never gets denser."""
    from scipy.integrate import solve_ivp

    def go(x, y, m):
        dust, light = .31 * math.exp(-3 * x), 9e-5 * math.exp(-4 * x)
        a, b = math.exp(-steep * y[0]), m * math.exp(-flat * y[0])
        h2 = (dust + light + a + b) / (1 - y[1] ** 2 / 6)
        push = -1.5 * (dust + 4 * light / 3) / h2 - y[1] ** 2 / 2
        return [y[1], -(3 + push) * y[1] + 3 * (steep * a + flat * b) / h2]

    low, high = 1e-3, 5.
    first = -math.log(1e-4 * 9e-5 * math.exp(64)) / steep
    for _ in range(35):
        m = (low + high) / 2
        s = solve_ivp(go, [-16, 0], [first, 0], args=(m,), rtol=1e-8, atol=1e-10, dense_output=True, method="LSODA")
        q, v = s.y[:, -1]
        full = (.31 + 9e-5 + math.exp(-steep * q) + m * math.exp(-flat * q)) / (1 - v * v / 6)
        low, high = (m, high) if full < 1 else (low, m)
    at = lambda z: s.sol(-math.log1p(z))[0]
    return (at(0) - at(8)) / (at(0) - at(1100))


third = [tracked(14., .3), tracked(20., .3)]
check("But if it rolled from early on, only by about a third (found by the eleventh fresh reader)", all(.3 < t < .4 for t in third), ", ".join(f"{t:.3f}" for t in third))


def room_wide(nu):
    """A constant and 3 nu / (distance to the edge)^2, the same at every speed, with dark matter paying for it. Energy is kept."""
    from scipy.integrate import solve_ivp
    from scipy.optimize import brentq

    def go(x, y):
        h = math.sqrt((y[0] + 1 + 3 * nu / y[1] ** 2) / 3)
        wide = y[1] - 1 / h
        return [-3 * y[0] + 6 * nu * wide / y[1] ** 3, wide]

    s = solve_ivp(go, [9, -4], [1e-9, math.sqrt(3 * (1 - nu))], rtol=1e-10, atol=1e-14, dense_output=True)
    dark = lambda x: 1 + 3 * nu / s.sol(x)[1] ** 2
    now = brentq(lambda x: s.sol(x)[0] / (s.sol(x)[0] + dark(x)) - .31, -3, 6)
    h, e = lambda x: s.sol(x)[0] + dark(x), 1e-4
    off = (h(now + e) - h(now - e)) / (2 * e) + 3 * s.sol(now)[0]
    return dark(now - math.log(3.3)) / dark(now), off


ratio23, off = room_wide(.05)
check("Without 2c dark energy could go with the size of the whole room: 7.7 % denser at redshift 2.3, with energy kept (found by the eleventh fresh reader)", abs(ratio23 - 1.077) < .004 and abs(off) < 1e-5, f"{ratio23:.4f}")


def closed_flat(units=2e11):
    """A flat room that closes on itself, with a constant and the energy of one empty field that fits into it, -c/L^4. It keeps to itself."""
    from scipy.integrate import solve_ivp
    r = np.arange(-40, 41)
    q = (r[:, None, None] ** 2 + r[None, :, None] ** 2 + r[None, None, :] ** 2).astype(float)
    near = (q > 0) & (q <= 1600)
    c = ((1 / q[near] ** 2).sum() + 4 * math.pi / 40) / (2 * math.pi ** 2)
    far = math.sqrt(units / math.pi)
    constant = 3 / (8 * math.pi * far ** 2)
    least_side = (c / constant) ** .25
    dense, push = (lambda x: constant - c / x ** 4), (lambda x: -constant - c / (3 * x ** 4))
    ways = [solve_ivp(lambda t, y: [y[1], -4 * math.pi / 3 * (dense(y[0]) + 3 * push(y[0])) * y[0]], (0, s * 2 * far), [least_side, 0], rtol=1e-10, atol=1e-12).y[0][-1] for s in (1, -1)]
    return c, least_side, [w / least_side / math.sqrt(math.cosh(4)) for w in ways], dense(least_side) + push(least_side)


c, side, both_ways, together = closed_flat()
check("A small flat room that closes on itself can bounce without paying: 15 does not speak of it (found by the fifteenth fresh reader)", abs(c - .8375) < .002 and 800 < side < 840 and all(abs(b - 1) < 1e-4 for b in both_ways) and together < 0, f"energy of the empty field -{c:.4f}/L^4, least side {side:.0f} Planck lengths")


def under(i, seen=None):
    seen = set() if seen is None else seen
    for j in chain[i][0]:
        if j in chain and j not in seen:
            seen.add(j)
            under(j, seen)
    return seen


needs = [i for i in chain if any("(E)" in chain[j][1] for j in under(i) | {i})]
check("69 rows. 43 of them need (E)", len(chain) == 69 and len(needs) == 43, f"{len(chain)}, {len(needs)}")
check("If 15 is wrong, one of the 23 rows under it is wrong, or 15 itself. Tilt and pace fall with it", len(under("15")) == 23 and sorted(i for i in chain if "15" in under(i)) == ["pace", "tilt"])
check("(E) says what we use here", "nothing is settled but the room and the viewpoint" in page and "In the empty space we know" in page)

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
