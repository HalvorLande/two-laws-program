"""Seq 93: do small errors in the premises stay small in the results?

A  Step 5: the walk to far away, and how much blur in C2 our universe tolerates
B  Steps 6 to 8: one rule, one energy law
C  Steps 10 and 11: boosts and rotations. How the error grows, and what cannot change at all
D  Strong boosts: the one place where an error grows exponentially, and what this means for step 16
E  Steps 1, 15 and 17
Tests of single lines in small models. Units as stated.
"""
import itertools
import math

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import expm
from scipy.optimize import brentq, minimize_scalar

rng = np.random.default_rng(93)
checks = []
PLANCK, UNIVERSE = 1.616e-35, 4.4e26                                             # metres


def check(name, ok, note=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({note})" if note else ""))


blur = lambda length: brentq(lambda e: e**2 - 8 / (3 * math.pi) * math.log(length / PLANCK / e), 1.5, 1e3) * PLANCK      # turn 91

# ---------------------------------------------------------------- A
print("A. Step 5")
h, N = 0.01, 400


def worst(jumps, cost):
    """Largest value D can have here, if D(place) <= D(place + jump) + cost(jump) for all allowed jumps, and D = 0 far away."""
    D = np.zeros(N + 1)
    for i in range(N - 1, -1, -1):
        D[i] = min(D[min(i + j, N)] + cost(j) for j in jumps if i + j <= N or j == min(jumps))
    return D[0]


every, same, fair = range(1, N + 1), lambda j: h, lambda j: h * j
check("errors add up on the way out. But a short step costs less than a long one, so only the length of the whole walk counts", abs(worst([1], same) - N * h) < 1e-9 and abs(worst(every, same) - h) < 1e-12 and all(abs(worst(q, fair) - N * h) < 1e-9 for q in ([1], [20], every)), f"same error for every step: {worst([1], same):.2f} or {worst(every, same):.2f}; error in proportion to the step: {worst([1], fair):.2f} or {worst(every, fair):.2f}")
r = np.linspace(0, 1, 200001)[1:]


def rides(kind, length):
    """Average size of the part that is still there after a long step, over all step lengths up to 'length'. Taking the size allows the worst possible weights."""
    x = r * length
    if kind == "smooth":
        f = np.exp(-(x**2) / 2) * np.cos(3 * x)                                  # overlap for a smooth spread of momentum along the ray
    elif kind == "rough":
        f = np.prod([np.cos(x / 3.0**k) for k in range(1, 16)], axis=0)          # Cantor-like spread, neither smooth nor sharp
    else:
        f = np.cos(3 * x)                                                        # rides along for ever
    return np.abs(f).mean()


late = {k: [rides(k, L) for L in (30.0, 3000.0)] for k in ("smooth", "rough", "for ever")}
check("with steps of random length only what rides along for ever survives, whatever the weights", late["smooth"][1] < 1e-3 and late["rough"][1] < 0.4 * late["rough"][0] and late["for ever"][1] > 0.6, ", ".join(f"{k}: {a:.3f} -> {b:.4f}" for k, (a, b) in late.items()))


def hidden(size, room, nats):
    """What can hide in line 4 for a walk of length 'size': blur of C2 shared by all copies, plus second order in the strength of the change."""
    copies = (room / size) ** 2
    best = minimize_scalar(lambda e: nats / (copies * math.exp(e)) + math.exp(e), bounds=(-200, 50), method="bounded", options={"xatol": 1e-10})
    return best.fun


root = UNIVERSE / (2 * PLANCK)                                                    # root of the entropy of a cut through the visible universe
linear = [hidden(q, UNIVERSE, 1.0) / q for q in (0.01, 1.0, 100.0)]
assert max(linear) / min(linear) < 1.001                                          # a step ten times shorter hides ten times less
allowed = brentq(lambda q: hidden(1.0, UNIVERSE, math.exp(q)) - 0.01, 0, 400)
check("in a room like our universe, for a walk of 1 metre: C2 may be wrong by an enormous amount before step 5 is off by one per cent", abs(math.exp(allowed) / (0.005 * UNIVERSE) ** 2 - 1) < 1e-3, f"{math.exp(allowed):.0e} units of entropy")
small = brentq(lambda s: hidden(math.exp(s), UNIVERSE, root) - 0.01, -60, 10)
check("but the worst blur we allow, the root of the entropy, is larger still. Then step 5 is safe only for short walks", root > 1e10 * math.exp(allowed) and abs(math.exp(small) / (0.005 * UNIVERSE / math.sqrt(root)) - 1) < 1e-3, f"{root:.0e} units, below {math.exp(small) * 1e6:.1f} micrometres")

# ---------------------------------------------------------------- B
print("\nB. Steps 6 to 8")
light = [np.array(v) / np.linalg.norm(v) for v in itertools.product((-1, 0, 1), repeat=3) if any(v)]


def amplify(v):
    """Error of the common factor per unit of error in the three relations of a triangle: this piece and the best two rays of light."""
    best = np.inf
    for a, b in itertools.combinations(light, 2):
        s = np.linalg.svd(np.array([v - a, a - b]).T, compute_uv=False)[-1]
        best = min(best, 3 / s if s > 1e-9 else np.inf)
    return best


speeds = [d * s for s in (0, 0.5, 0.9, 1 - 1e-9) for d in (lambda q: q / np.linalg.norm(q, axis=1)[:, None])(rng.normal(size=(40, 3)))]
factors = [amplify(v) for v in speeds]
check("one rule for all: every piece is compared with light directly. The error grows by a small fixed factor, however many pieces there are", max(factors) < 5 and abs(max(factors[-40:]) - max(factors[:-40])) < 3, f"at most {max(factors):.1f}, for pieces at rest and for pieces as fast as light")


def law(size, top=50.0):
    """Energy law from velocity = momentum/energy, with an error of relative size 'size' in the velocity."""
    phase, wave = rng.uniform(0, 6, 5), rng.uniform(0.1, 3, 5)
    wrong = lambda p: size * np.sin(wave * p + phase).mean()
    out = solve_ivp(lambda p, e: p / e * (1 + wrong(p)), (0, top), [1.0], rtol=1e-11, atol=1e-13, dense_output=True)
    p = np.linspace(0.1, top, 500)
    return np.max(np.abs(out.sol(p)[0] ** 2 - 1 - p**2) / (1 + p**2)) / size


drift = [law(s) for s in (1e-2, 1e-4, 1e-6)]
check("the energy law is off by no more than the velocities are, up to any momentum", max(drift) < 1 and min(drift) > 1e-3, ", ".join(f"{d:.2f}" for d in drift))

reach = {"across a room": 1.0, "across the visible universe": UNIVERSE}
photon = 1e10 / 1.22e28                                                            # a flash of 10 GeV, energy in Planck units
check("step 8: a light speed that changes with energy, by energy/Planck energy, would show far above the blur of the light cone", photon * UNIVERSE / blur(UNIVERSE) > 1e40 and photon * 1.0 / blur(1.0) > 1e10, ", ".join(f"{n}: speeds equal to {blur(L) / L:.0e}" for n, L in reach.items()))

# ---------------------------------------------------------------- C
print("\nC. Steps 10 and 11")
metric = np.diag([-1.0, 1, 1, 1])


def lorentz(a, b):
    """Generator of the boost or rotation in the plane (a, b)."""
    m = np.zeros((4, 4))
    m[a, b], m[b, a] = 1, -1
    return m @ metric


K1, K2, J = lorentz(0, 1), lorentz(0, 2), lorentz(1, 2)
bracket = lambda a, b: a @ b - b @ a
tilt = K2 + J
check("a tilt is a boost plus a rotation. The boost across it only rescales it, and a tilt leaves one light ray alone", all(np.allclose(metric @ g + g.T @ metric, 0) for g in (K1, K2, J)) and min(np.abs(bracket(K1, tilt) - q * tilt).max() for q in (1, -1)) < 1e-12 and np.allclose(tilt @ tilt @ tilt, 0) and np.linalg.norm(tilt @ tilt) > 0.5 and np.linalg.matrix_rank(tilt) == 2)
X = rng.normal(size=(4, 4))
X /= np.linalg.norm(X)
Y = rng.normal(size=(4, 4))
Y /= np.linalg.norm(Y)


def moved(t, b, seed):
    """A flat side moved by a passing body: right at first order in the tilt t, wrong at second and third order, and blurred by b."""
    V = expm(t * tilt + t**2 * X + t**3 * Y)
    noise = np.random.default_rng(seed).normal(size=(4, 4))
    return V @ K1 @ np.linalg.inv(V) + b * noise / np.linalg.norm(noise)


truth = bracket(tilt, K1)
one = lambda t, b: (moved(t, b, 1) - K1) / t
two = lambda t, b: (moved(t, b, 1) - moved(-t, b, 2)) / (2 * t)
four = lambda t, b: (4 * two(t / 2, b) - two(t, b)) / 3


def turned(t, b):
    """The naive way: two small boosts, forth and back, make a small rotation."""
    loop = expm(t * K1) @ expm(t * K2) @ expm(-t * K1) @ expm(-t * K2)
    noise = np.random.default_rng(3).normal(size=(4, 4))
    return (loop - np.eye(4) + b * noise / np.linalg.norm(noise)) / t**2


def best(way, b, goal):
    return min(np.linalg.norm(way(t, b) - goal) for t in np.exp(np.linspace(math.log(1e-6), math.log(0.5), 400)))


sizes = np.array([1e-6, 1e-7, 1e-8, 1e-9])
power = {n: np.polyfit(np.log(sizes), [math.log(best(w, b, g)) for b in sizes], 1)[0] for n, w, g in (("two small boosts", turned, bracket(K1, K2)), ("one body", one, truth), ("bodies on both sides", two, truth), ("four bodies", four, truth))}
goal = {"two small boosts": 1 / 3, "one body": 1 / 2, "bodies on both sides": 2 / 3, "four bodies": 4 / 5}
check("the error of a commutator is a power of blur/size. More bodies push the power towards one", all(abs(power[n] - goal[n]) < 0.06 for n in goal), ", ".join(f"{n}: {power[n]:.2f}" for n in goal))
b1 = blur(1.0)
print("      for a laboratory of 1 metre: " + ", ".join(f"{n} {b1 ** goal[n]:.0e}" for n in goal))


def algebra(boost_sign=-1, shifts=True, curvature=0.0):
    """Structure constants c[i,j,k] of boosts, rotations (and shifts) in three space dimensions."""
    pairs = list(itertools.combinations(range(4), 2))
    g = np.diag([boost_sign, 1.0, 1, 1])
    n = 6 + (4 if shifts else 0)
    c = np.zeros((n, n, n))
    where = {p: i for i, p in enumerate(pairs)}

    def add(i, j, a, b, x):
        if a != b:
            c[i, j, where[(min(a, b), max(a, b))]] += x if a < b else -x

    for (m, q), (r_, s) in itertools.product(pairs, pairs):
        i, j = where[(m, q)], where[(r_, s)]
        add(i, j, m, s, g[q, r_])
        add(i, j, m, r_, -g[q, s])
        add(i, j, q, s, -g[m, r_])
        add(i, j, q, r_, g[m, s])
    if shifts:
        for (m, q), a in itertools.product(pairs, range(4)):
            i = where[(m, q)]
            for target, x in ((m, g[q, a]), (q, -g[m, a])):
                c[i, 6 + a, 6 + target] += x
                c[6 + a, i, 6 + target] -= x
        for a, b in itertools.product(range(4), repeat=2):
            add(6 + a, 6 + b, a, b, curvature)
    return c


def jacobi(c):
    t = np.einsum("ijl,lkm->ijkm", c, c)
    return np.abs(t + t.transpose(1, 2, 0, 3) + t.transpose(2, 0, 1, 3)).max()


def freedom(c):
    """Number of truly different small changes of the rules that are still consistent to first order (second cohomology)."""
    n = len(c)
    rows1 = []
    for a, b in itertools.product(range(n), repeat=2):                           # change of basis e_a -> e_a + x e_b
        f = np.zeros((n, n))
        f[a, b] = 1
        d = np.einsum("il,ljk->ijk", f, c) + np.einsum("jl,ilk->ijk", f, c) - np.einsum("ijl,lk->ijk", c, f)
        rows1.append(d.ravel())
    rows2 = []
    for i, j in itertools.combinations(range(n), 2):
        for k in range(n):
            w = np.zeros((n, n, n))
            w[i, j, k], w[j, i, k] = 1, -1
            t = np.einsum("ijl,lkm->ijkm", w, c) + np.einsum("ijl,lkm->ijkm", c, w)
            rows2.append((t + t.transpose(1, 2, 0, 3) + t.transpose(2, 0, 1, 3)).ravel())
    rank = lambda m: np.linalg.matrix_rank(np.array(m) @ np.array(m).T, tol=1e-9)
    return len(rows2) - rank(rows2) - rank(rows1), rows1


lorentz_free, _ = freedom(algebra(shifts=False))
full_free, trivial = freedom(algebra())
check("the rules for boosts and rotations are rigid: no small change is consistent, apart from new names", jacobi(algebra(shifts=False)) < 1e-12 and lorentz_free == 0)
change = (algebra(curvature=1.0) - algebra()).ravel()
left = change - np.linalg.lstsq(np.array(trivial).T, change, rcond=None)[0] @ np.array(trivial)
check("with shifts there is exactly one: constant curvature of empty space, that is dark energy, which our premises leave open", jacobi(algebra()) < 1e-12 and full_free == 1 and max(jacobi(algebra(curvature=q)) for q in (0.3, -0.3)) < 1e-12 and np.linalg.norm(left) > 0.1)


def quaternion_group():
    """The 48 turns that map a cube to itself, with the sign of a full turn kept."""
    a = [np.array(q, float) for q in ((math.sqrt(0.5), math.sqrt(0.5), 0, 0), (math.sqrt(0.5), 0, math.sqrt(0.5), 0))]
    times = lambda p, q: np.array([p[0] * q[0] - p[1:] @ q[1:], *(p[0] * q[1:] + q[0] * p[1:] + np.cross(p[1:], q[1:]))])
    group = [np.array([1.0, 0, 0, 0])]
    for g in group:
        assert len(group) <= 48
        for s in a:
            new = times(g, s)
            if not any(np.allclose(new, o) for o in group):
                group.append(new)
    index = np.array([[next(k for k, o in enumerate(group) if np.allclose(times(p, q), o)) for q in group] for p in group])
    return np.array(group), index


group, product = quaternion_group()


def spin_matrices(twice):
    s = twice / 2
    m = np.arange(s, -s - 1, -1)
    up = np.diag(np.sqrt(s * (s + 1) - m[1:] * (m[1:] + 1)), 1)
    S = [(up + up.T) / 2, (up - up.T) / 2j, np.diag(m)]
    out = []
    for g in group:
        angle = 2 * math.atan2(np.linalg.norm(g[1:]), g[0])
        axis = g[1:] / np.linalg.norm(g[1:]) if np.linalg.norm(g[1:]) > 1e-12 else np.array([0, 0, 1.0])
        out.append(expm(-1j * angle * sum(a * q for a, q in zip(axis, S))))
    return np.array(out)


def polar(m):
    u, _, w = np.linalg.svd(m)
    return u @ w


fits = lambda U: max(np.abs(np.einsum("gab,hbc->ghac", U, U) - U[product]).max(), 0)
full = next(i for i, g in enumerate(group) if np.allclose(g, [-1, 0, 0, 0]))
result = []
for twice in (1, 2, 3):
    exact = spin_matrices(twice)
    for size in (0.03, 0.15):
        noise = rng.normal(size=exact.shape) + 1j * rng.normal(size=exact.shape)
        U = np.array([polar(m) for m in exact + size * noise / np.linalg.norm(noise, axis=(1, 2))[:, None, None]])
        start, before = U.copy(), fits(U)
        for _ in range(8):                                                       # average over the group, then make it unitary again
            U = np.array([polar(m) for m in np.einsum("hba,hgbc->gac", U.conj(), U[product]) / len(group)])
        result.append((before, fits(U), np.abs(U - start).max() / before, np.abs(U[full] - (-1) ** twice * np.eye(twice + 1)).max()))
check("turns that fit together only roughly are always close to turns that fit exactly. The spin and the sign of a full turn do not change at all", len(group) == 48 and all(b > 0.01 and a < 1e-10 and d < 3 and s < 1e-10 for b, a, d, s in result), f"misfit up to {max(q[0] for q in result):.2f} removed by a change of the same size")

# ---------------------------------------------------------------- D
print("\nD. Strong boosts")
strongest = {name: math.log(L / blur(L)) for name, L in (("1 metre", 1.0), ("visible universe", UNIVERSE))}
check("a boost squeezes one side of a region exponentially. Below the blur nothing can be said", all(abs(L * math.exp(-strongest[n]) / blur(L) - 1) < 1e-9 for n, L in (("1 metre", 1.0), ("visible universe", UNIVERSE))), ", ".join(f"{n}: up to rapidity {s:.0f}, energy/mass {math.exp(s) / 2:.0e}" for n, s in strongest.items()))
debt = lambda e, m, y: min(e * math.cosh(y) - math.sqrt(e * e + m * m) * math.sinh(y), 0)      # energy after a boost, for a piece with m*m of the wrong sign
frames = np.linspace(0, strongest["1 metre"], 200)
worst_mass = brentq(lambda q: min(debt(0.0, math.exp(q), y) for y in frames) + 1.0, -200, 5)
check("step 6: strong boosts also help. If energy is never below -1 unit in any frame, m*m can only be negative by next to nothing", abs(math.exp(worst_mass) * math.sinh(strongest["1 metre"]) - 1) < 1e-6 and all(debt(math.hypot(1, q), 0, 0) == 0 for q in (0, 1)), f"m*m > -{math.exp(2 * worst_mass):.0e} units squared")
back = lambda alpha: 16 * math.pi**2 / alpha                                     # with equal steps alpha of area, this boost would do nothing (turn 23)
least = {n: 16 * math.pi**2 / s for n, s in strongest.items()}
known = {"8 pi": 8 * math.pi, "4 ln 3": 4 * math.log(3), "4 ln 2": 4 * math.log(2)}
check("so step 16 excludes equal steps of area only above a certain size. The steps proposed so far are above it", all(back(a) < strongest["1 metre"] for a in known.values()) and 1.9 < least["1 metre"] < 2.1 and 1.0 < least["visible universe"] < 1.3, f"above {least['1 metre']:.1f} Planck areas with 1 metre of room, {least['visible universe']:.1f} with the visible universe; proposed: " + ", ".join(f"{n} = {a:.1f}" for n, a in known.items()))

# ---------------------------------------------------------------- E
print("\nE. Steps 1, 15 and 17")


def nearly(p):
    """A motion that can be undone up to an error p, and how far it is from an exact quantum motion."""
    z = np.diag([1.0, -1.0])
    motion = np.vstack([math.sqrt(1 - p) * np.eye(2), math.sqrt(p) * z])          # the surroundings learn a little
    ideal = np.vstack([np.eye(2), np.zeros((2, 2))])
    bell = np.eye(2).ravel() / math.sqrt(2)
    fidelity = sum(abs(bell @ np.kron(k, np.eye(2)) @ bell) ** 2 for k in (motion[:2], motion[2:]))
    return 1 - fidelity, np.linalg.norm(motion - ideal, 2)


pairs = [nearly(p) for p in (1e-2, 1e-4, 1e-6)]
check("step 1: a motion that can be undone up to an error p is a quantum motion up to the root of p", all(abs(d / math.sqrt(q) - 1) < 0.01 for q, d in pairs), ", ".join(f"{q:.0e} -> {d:.0e}" for q, d in pairs))
HC, DARK, MPC = 3.162e-26, 5.3e-10, 3.086e22
slack = lambda nats, L: nats * HC / (math.pi * DARK * L**4)
check("step 15: even the worst blur of C2 lets dark energy drop below -1 by nothing one could ever see", slack(root, MPC) < 1e-40, f"1 + w > -{slack(root, MPC):.0e} within one megaparsec")
check("step 17: an error of one unit in the entropy moves the size of the smallest black hole needed by one per cent", 0.005 < math.sqrt(54 / 53) - 1 < 0.015, f"{(math.sqrt(54 / 53) - 1) * 100:.1f} %")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
