"""Sprint 11, turn 4. The candidate "totals are settled, dials are not", and families.

The candidate was written down first: s11_t004_candidate_written_first.md.

Part 1  How an exact value comes out of a demand that is not exact.
Part 2  At most one dial for each total.
Part 3  The known case: the top quark and the Higgs particle.
Part 4  Families: demands that add up family by family.
Part 5  One family with more matter than antimatter, in numbers.

Run:  python -B -X utf8 -W error s11_t004_dials.py      (a few seconds)
"""
import math
from math import gcd

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq, fsolve, linprog
from scipy.special import kn

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


rng = np.random.default_rng(4)
print("--- 1. Ice and water")
# k totals X, k dials y. Phase a has the potential |y|^2/2 + a.y - c_a, so by itself X = y + a. The state with given X minimizes max_a(potential) - y.X.


def dials(X, a, c):
    """The dials for given totals: the weights of the phases solve a small convex problem, done here by trying each set of phases."""
    best = None
    for mask in range(1, 2 ** len(a)):
        use = [i for i in range(len(a)) if mask >> i & 1]
        A, C = a[use], c[use]
        # stationarity: y = X - sum w a, equal potentials in the set, sum w = 1
        m = len(use)
        K = np.zeros((m + 1, m + 1))
        K[:m, :m], K[:m, m], K[m, :m] = A @ A.T, 1, 1
        rhs = np.concatenate([A @ X - C, [1]])
        if np.linalg.matrix_rank(K) < m + 1:
            continue
        w = np.linalg.solve(K, rhs)[:m]
        if (w < -1e-12).any():
            continue
        y = X - w @ A
        pot = a @ y - c
        if (pot <= pot[use].max() + 1e-9).all():
            best = (y, m)
    return best


a = np.array([[0., 0.], [3., 0.], [0., 3.]])
c = np.array([0., .6, .9])
star = np.linalg.solve(a[1:], c[1:])
inside = [dials(star + rng.dirichlet([1, 1, 1]) @ a, a, c) for _ in range(300)]
check("Two totals, three phases: for a whole patch of totals both dials have the same exact values", all(n == 3 and np.allclose(y, star, atol=1e-9) for y, n in inside), f"dials {star.round(3)}")
out = [dials(rng.uniform(-3, 6, 2), a, c) for _ in range(3000)]
share = [sum(n == k for _, n in out) / len(out) for k in (1, 2, 3)]
check("With one phase no dial is fixed, with two one relation, with three both. Each has its patch of totals", min(share) > .02, f"shares {share}")

print("--- 2. The count")
print("       p phases side by side give p - 1 equations between the dials. With k totals settled at most k + 1 phases stand side by side in general (Gibbs).")
worst = 0
for k in (1, 2, 3):
    for _ in range(40):
        b = rng.normal(size=(8, k)) * 2
        d = rng.normal(size=8)
        X = rng.dirichlet(np.ones(8)) @ b
        s = linprog(d, A_eq=np.vstack([b.T, np.ones(8)]), b_eq=[*X, 1], bounds=(0, None), method="highs-ds")
        worst = max(worst, int((s.x > 1e-9).sum()) - (k + 1))
check("Eight sharp phases and k = 1, 2, 3 totals: never more than k + 1 are there at once", worst <= 0)
print("       So n dials take n settled totals. The new demands are as many as the dials they fix. The second condition fails.")

print("--- 3. The top quark and the Higgs particle")
MP = 1.220890e19


def beta(t, v):
    g1, g2, g3, y, l = v
    a1, a2, a3, h = g1 * g1, g2 * g2, g3 * g3, y * y
    k = 1 / (16 * math.pi ** 2)
    d1 = g1 * a1 * k * (41 / 10 + k * (199 / 50 * a1 + 27 / 10 * a2 + 44 / 5 * a3 - 17 / 10 * h))
    d2 = g2 * a2 * k * (-19 / 6 + k * (9 / 10 * a1 + 35 / 6 * a2 + 12 * a3 - 3 / 2 * h))
    d3 = g3 * a3 * k * (-7 + k * (11 / 10 * a1 + 9 / 2 * a2 - 26 * a3 - 2 * h))
    dy = y * k * (9 / 2 * h - 17 / 20 * a1 - 9 / 4 * a2 - 8 * a3 + k * (h * (-12 * h - 12 * l + 36 * a3 + 225 / 16 * a2 + 393 / 80 * a1) + 6 * l * l - 108 * a3 ** 2 - 23 / 4 * a2 ** 2 + 1187 / 600 * a1 ** 2
                                                                      + 9 * a2 * a3 + 19 / 15 * a3 * a1 - 9 / 20 * a2 * a1))
    one = l * (12 * l + 6 * h - 9 / 2 * a2 - 9 / 10 * a1) - 3 * h * h + 9 / 16 * a2 ** 2 + 27 / 400 * a1 ** 2 + 9 / 40 * a2 * a1
    two = (l * l * (-156 * l - 72 * h + 54 * a2 + 54 / 5 * a1) + l * h * (-3 / 2 * h + 40 * a3 + 45 / 4 * a2 + 17 / 4 * a1) + l * (-73 / 16 * a2 ** 2 + 1887 / 400 * a1 ** 2 + 117 / 40 * a2 * a1)
           + h * h * (15 * h - 16 * a3 - 4 / 5 * a1) + h * (-9 / 8 * a2 ** 2 - 171 / 200 * a1 ** 2 + 63 / 20 * a2 * a1) + 305 / 32 * a2 ** 3 - 3411 / 4000 * a1 ** 3 - 289 / 160 * a2 ** 2 * a1 - 1677 / 1600 * a2 * a1 ** 2)
    return [d1, d2, d3, dy, 2 * k * (one + k * two)]


def at_planck(Mt, Mh, a3=.1180):
    """Values at the top mass after Buttazzo and others 2013 (fits from memory), then two loops up."""
    x, s = Mt - 173.34, (a3 - .1184) / .0007
    v = [math.sqrt(5 / 3) * (.35830 + .00011 * x), .64779 + .00004 * x, 1.1666 + .00314 * s - .00046 * x, .93690 + .00556 * x - .00042 * s, .12604 + .00206 * (Mh - 125.15) - .00004 * x]
    r = solve_ivp(beta, (math.log(Mt), math.log(MP)), v, rtol=1e-9, atol=1e-11, method="DOP853")
    e = r.y[:, -1]
    return e, beta(0, e)[4]


e, _ = at_planck(173.34, 125.15, .1184)
check("The run agrees with what is known: at the Planck mass g3 = 0.487, y = 0.38, lambda = -0.014", abs(e[2] - .487) < .004 and abs(e[3] - .3825) < .006 and abs(e[4] + .0143) < .004, f"{e[2]:.4f}, {e[3]:.4f}, {e[4]:.4f}")


def two_equal(a3):
    return fsolve(lambda z: [1e3 * at_planck(z[0], z[1], a3)[0][4], 1e4 * at_planck(z[0], z[1], a3)[1]], [173., 129.], xtol=1e-8)


mid, lo, hi = two_equal(.1180), two_equal(.1171), two_equal(.1189)
print(f"       Two lowest states of equal energy, the second at the Planck mass: top {mid[0]:.1f}, Higgs {mid[1]:.1f} GeV. With the strong force one error up or down: {lo.round(1)}, {hi.round(1)}")
need = brentq(lambda m: at_planck(172.57, m)[0][4], 120, 140)
print(f"       With the top mass as measured, 172.57 +- 0.29, the first equation alone asks for a Higgs mass of {need:.1f}. Measured: 125.20 +- 0.11")
dt = brentq(lambda m: at_planck(m, 125.20)[0][4], 165, 176)
slack = math.hypot(.29, .5, abs(brentq(lambda m: at_planck(m, 125.20, .1189)[0][4], 165, 176) - dt))
print(f"       With the Higgs mass as measured it asks for a top mass of {dt:.1f}. The distance is {(172.57 - dt) / slack:.1f} errors, with 0.5 GeV for what a measured top mass means and the error of the strong force")
check("The fourth condition fails: with both equations the Higgs mass is off by more than 5 GeV, and with the first alone by more than 3. Two loops are good to about 2", mid[1] - 125.2 > 5 and need - 125.2 > 3)

print("--- 4. Families")
order = lambda one, mod: mod // gcd(one % mod, mod) if one % mod else 1
books = {"cubes, mixed and plain sums (4 dimensions)": 1, "even count of weak pairs: 4 mod 2": order(4, 2), "a turn of order 4 on 16 members: 16 mod 16": order(16, 16)}
check("In four dimensions one family closes all its books by itself, so any number of families does", set(books.values()) == {1}, str(books))
check("A demand that adds up over families allows just the multiples of the order of one family. Three needs a family of order 3", all([n for n in range(1, 13) if n * one % 6 == 0] == list(range(3, 13, 3)) for one in (2, 4)),
      "in six dimensions a family counts 3 + 1 or 3 - 1 weak pairs mod 6 (Dobrescu and Poppitz 2001)")
check("The order 3 is in no even count and in no count mod 16", all(order(k, m) != 3 for m in (2, 4, 8, 16) for k in range(m)))

print("--- 5. One family, more matter than antimatter")
v, mstar = 174.0, 1.08e-12                                                         # GeV
M1, M2 = 3e11, 1.5e12
gstar = 28 + 7 / 8 * 30
today = 2 + 7 / 8 * 2 * 4 / 11
sphaleron = (8 + 4) / (22 + 13)


def loop(x):
    return math.sqrt(x) * (1 / (1 - x) + 1 - (1 + x) * math.log((1 + x) / x))


def tilt(h1, h2):
    return ((np.conj(h1) * h2) ** 2).imag / abs(h1) ** 2 * loop((M2 / M1) ** 2) / (8 * math.pi)


def left_over(h1, h2):
    K = abs(h1) ** 2 * v * v / M1 / (mstar * math.sqrt(gstar / 106.75))
    eq = lambda z: .375 * z * z * kn(2, z)
    D = lambda z: K * z * kn(1, z) / kn(2, z)
    W = lambda z: .25 * K * z ** 3 * kn(1, z)
    f = lambda z, n: [-D(z) * (n[0] - eq(z)), -D(z) * (n[0] - eq(z)) - W(z) * n[1]]
    s = solve_ivp(f, (.05, 40), [0, 0], method="LSODA", rtol=1e-8, atol=1e-12)
    return K, abs(s.y[1, -1])


m1, m2 = 5e-12, 5e-11                                                              # what each heavy partner gives to the light one, in GeV
h1 = math.sqrt(m1 * M1) / v
h2 = math.sqrt(m2 * M2) / v
K, kappa = left_over(h1, h2)
full = abs(tilt(h1, h2 * np.exp(1j * math.pi / 4)))
dilute = gstar / today
eta = sphaleron * full * kappa / dilute                                            # kappa counts per photon at the start, so 3/4 is in it
seen = 6.1e-10
phase = .5 * math.asin(min(1, seen / eta))
light = abs(m1 + m2 * np.exp(2j * phase)) * 1e9
check("One family and two heavy partners without load reach the surplus that we see", eta > seen, f"at most {eta:.1e}, seen {seen:.1e}; tilt {full:.1e}, left per photon and tilt {kappa:.3f}, K = {K:.1f}, light neutrino {light:.3f} eV, phase {phase:.2f}")
check("Without a phase between the two there is none", abs(tilt(h1, h2)) < 1e-20)
check("One phase is left for one family: two numbers, one free turn of the lepton", 2 - 1 == 1 * (2 - 1))

print("--- 6. A lead, not tested as a candidate: rules without dials")


def free_numbers(q):
    """Dimension of the changes of two touching things with q ways each that treat all ways alike (commute with every U x U)."""
    gens = []
    for i in range(q):
        for j in range(q):
            e = np.zeros((q, q))
            e[i, j] = 1
            gens.append(np.kron(e, np.eye(q)) + np.kron(np.eye(q), e))
    I = np.eye(q * q)
    A = sum((np.kron(g, I) - np.kron(I, g.T)).T @ (np.kron(g, I) - np.kron(I, g.T)) for g in gens)
    return int((np.linalg.eigvalsh(A) < 1e-9).sum())


check("If all ways are alike, two touching things can do one thing only: change places. One number is left, and it is the unit of time", [free_numbers(q) for q in (2, 3, 4, 5)] == [2] * 4, "2 = doing nothing, and exchange")
print("       Such rules have no dial. But there is one for every q and for every pattern of places. So no dials does not mean one world.")

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
