"""Turn 63 (Opus). Do boosts in different directions combine to rotations?

A. A counterexample: every flat cut by itself is perfect, all directions cost the same, and still tilted cuts do not fit together.
B. Light fronts: all cuts of one front have the same area, whatever their shape. (Turn 65: this makes the flows fit together,
   but it does not make the light rays independent. See t065, part A.)
C. From the rule [flow, tilt] = i tilt to the whole Lorentz algebra: nothing else is left.
D. What we said about "the smallest cut" was wrong as worded. Repair.
E. A full turn made from tilts alone, and the electron's spin in an orbit.

Run: python -B -X utf8 -W error verification/probes_opus/t063_tilted_cuts.py
"""
import itertools
import math

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import expm
from scipy.optimize import minimize

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(63)
sigma = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]).astype(complex)]
S = [s / 2 for s in sigma]
eps = np.zeros((3, 3, 3))
for a, b, c in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
    eps[a, b, c], eps[b, a, c] = 1, -1
comm = lambda a, b: a @ b - b @ a

# ---------------------------------------------------------------- A
print("A. Flat cuts alone are not enough")
m = 1.0
energy = lambda p: math.sqrt(m * m + p @ p)


def spin_part(p, f):
    """B in K = i E d/dp + B, for a particle with two inner states. f is a free function of |p|."""
    return [f(p) * sum(eps[j, a, b] * p[a] * S[b] for a in range(3) for b in range(3)) for j in range(3)]


def grad(p, f, h=1e-5):
    out = []
    for i in range(3):
        d = np.zeros(3)
        d[i] = h
        out.append([(u - v) / (2 * h) for u, v in zip(spin_part(p + d, f), spin_part(p - d, f))])
    return out


def defect(p, f):
    """[K_x, K_y] + i J_z for J = orbital + spin. The orbital part always fits, so only the spin part is left."""
    B, dB, E = spin_part(p, f), grad(p, f), energy(p)
    return 1j * E * (dB[0][1] - dB[1][0]) + comm(B[0], B[1]) + 1j * S[2]


laws = {"relativity": lambda p: 1 / (energy(p) + m), "none": lambda p: 0.0, "twice": lambda p: 2 / (energy(p) + m), "other": lambda p: 0.7 / (1 + p @ p)}
points = rng.normal(size=(20, 3))
size = {k: max(np.abs(defect(p, f)).max() for p in points) for k, f in laws.items()}
check("two tilted boosts give the right rotation for one law only, out of infinitely many", size["relativity"] < 1e-8 and min(size[k] for k in ("none", "twice", "other")) > 0.05, ", ".join(f"{k}: {v:.0e}" for k, v in size.items()))


def along(n, f, start, length):
    """Change of the inner state that turns the generator of direction n into the plain one: i E dW = -B_n W."""
    def rhs(t, w):
        p = start + t * n
        B = sum(n[j] * b for j, b in enumerate(spin_part(p, f)))
        return (1j / energy(p) * B @ w.reshape(2, 2)).ravel()
    return solve_ivp(rhs, (0, length), np.eye(2, dtype=complex).ravel(), rtol=1e-10, atol=1e-12).y[:, -1].reshape(2, 2)


n = np.array([0.6, 0.0, 0.8])
start = np.array([0.3, -0.5, 0.2])
W0, W1, W2 = (along(n, laws["other"], start, t) for t in (0.9999, 1.0, 1.0001))
p1 = start + n
fits = 1j * energy(p1) * (W2 - W0) / 0.0002 + sum(n[j] * b for j, b in enumerate(spin_part(p1, laws["other"]))) @ W1
check("yet for each single direction the wrong law is only a change of labels: that cut is as thermal as any other", np.abs(W1.conj().T @ W1 - np.eye(2)).max() < 1e-8 and np.abs(fits).max() < 1e-6)
turned = expm(-1j * 0.7 * S[2])
R = np.array([[math.cos(0.7), -math.sin(0.7), 0], [math.sin(0.7), math.cos(0.7), 0], [0, 0, 1]])
left = [turned @ b @ turned.conj().T for b in spin_part(start, laws["other"])]
right = spin_part(R @ start, laws["other"])
check("and all directions are treated alike", max(np.abs(left[j] - sum(R[i, j] * right[i] for i in range(3))).max() for j in range(3)) < 1e-12)


def front_defect(p, f):
    """[N_x, N_y] for the tilts N_x = K_x + J_y, N_y = K_y - J_x along one light front. Rotations are exact, so this is the defect."""
    J = [None] * 3
    B, dB, E = spin_part(p, f), grad(p, f), energy(p)
    kk = 1j * E * (dB[0][1] - dB[1][0]) + comm(B[0], B[1])     # spin part of [K_x, K_y]
    return kk + 1j * S[2]                                       # -[J_y, J_x] = + i J_z, and [K_x, J_x] = [J_y, K_y] = 0


check("where it shows: along one light front, two tilts in different directions then depend on their order", np.abs(front_defect(points[0], laws["other"])).max() > 0.01 and np.abs(front_defect(points[0], laws["relativity"])).max() < 1e-8)

# ---------------------------------------------------------------- B
print("\nB. Light fronts")
y = np.linspace(0, 2 * math.pi, 4001)
dy = y[1] - y[0]


def area(u, v):
    """Area of a cut (per unit length in the other direction) at u(y), v(y), with ds^2 = -du dv + dy^2."""
    g = 1 - np.gradient(u, y) * np.gradient(v, y)
    return np.sqrt(np.maximum(g, 0))[:-1].sum() * dy / (2 * math.pi)


shapes = [np.zeros_like(y), 0.8 * y, 3 * np.sin(y), np.cumsum(rng.normal(size=len(y))) * 0.01]
check("every cut of one light front has the same area, flat, tilted or wavy", all(abs(area(g, 0 * y) - 1) < 1e-12 for g in shapes))
check("off the front that is not so", abs(area(shapes[2], 0.3 * np.sin(y)) - 1) > 0.05)


def entropy(rho):
    w = np.linalg.eigvalsh(rho)
    w = w[w > 1e-14]
    return float(-(w * np.log(w)).sum())


def part(rho, keep):
    k = round(math.log2(len(rho)))
    rho = rho.reshape((2,) * (2 * k))
    for q in sorted(set(range(k)) - set(keep), reverse=True):
        rho = np.trace(rho, axis1=q, axis2=q + rho.ndim // 2)
    return rho.reshape(2**len(keep), -1)


def mixed(k):
    x = rng.normal(size=(2**k, 2**k)) + 1j * rng.normal(size=(2**k, 2**k))
    return x @ x.conj().T / np.trace(x @ x.conj().T).real


def surplus(rho):
    """Two rays, each with a near and a far piece (1, 3 near, 0, 2 far). Cuts: ray one near + ray two far, and the other way round."""
    return entropy(part(rho, [0, 1, 2])) + entropy(part(rho, [0, 2, 3])) - entropy(part(rho, [0, 2])) - entropy(rho)


rays = [surplus(np.kron(mixed(2), mixed(2))) for _ in range(20)]
tied = [surplus(mixed(4)) for _ in range(20)]
check("equal areas make the entropies add up exactly. That happens for independent rays, not for randomly connected ones", max(map(abs, rays)) < 1e-10 and min(tied) > 0.01, f"surplus {max(map(abs, rays)):.0e} against {min(tied):.2f}")

# one ray: flow k, shift e with [k, e] = i e. Two rays with different shapes of the cut. Operators on functions of (p, x), as polynomials x^a d^b
def flow_and_shift(f, gamma):
    """Checks [K, E_g] = i E_g on a test function: K = i (p d/dp + 1/2), E_g = p g(x), where x labels the ray."""
    p_, h = 1.3, 1e-5
    K = lambda F: (lambda p, x: 1j * (p * (F(p + h, x) - F(p - h, x)) / (2 * h) + F(p, x) / 2))
    Eg = lambda F: (lambda p, x: p * gamma(x) * F(p, x))
    return max(abs(K(Eg(f))(p_, x) - Eg(K(f))(p_, x) - 1j * Eg(f)(p_, x)) for x in (0.2, 0.9))


check("then the rule for the whole front, [flow, shift] = i shift, holds ray by ray, and so for a cut of any shape",
      all(flow_and_shift(lambda p, x: np.exp(-p * p - (x - 0.5)**2), g) < 1e-8 for g in (lambda x: 1.0, lambda x: x, np.sin)))

# ---------------------------------------------------------------- C
print("\nC. From light fronts to the whole group")


def lorentz(d):
    """Basis of so(1, d) as matrices, with metric (-, +, ..., +)."""
    eta = np.diag([-1.0] + [1.0] * d)
    basis = []
    for a, b in itertools.combinations(range(d + 1), 2):
        w = np.zeros((d + 1, d + 1))
        w[a, b], w[b, a] = 1, -1
        basis.append(w @ eta)
    return eta, basis


def fixed_brackets(d, trials=None, other_front=False):
    """How many of the independent brackets are fixed by '[flow, tilt] = tilt' on all fronts?"""
    eta, basis = lorentz(d)
    A = np.array([w.ravel() for w in basis]).T
    coordinates = lambda w: np.linalg.lstsq(A, w.ravel(), rcond=None)[0]
    wedge = lambda a, b: (np.outer(a, b) - np.outer(b, a)) @ eta
    D = len(basis)
    rows, worst, signs = [], 0, set()
    for _ in range(trials or D * D):
        q = np.linalg.qr(rng.normal(size=(d, d)))[0]
        k, k0 = np.append(1, q[0]), np.append(1, -q[0])
        if rng.random() < 0.7:                                 # the other light ray need not be opposite
            r = rng.normal(size=d)
            r = np.append(1, r / np.linalg.norm(r))
            k0 = r if abs(k @ eta @ r) > 0.2 else k0
        k0 = k0 / (k @ eta @ k0)
        e = np.append(0, q[1]) if d > 1 else None
        e = e - (e @ eta @ k0) * k - (e @ eta @ k) * k0
        e = e / math.sqrt(e @ eta @ e)
        flow, tilt = wedge(k, k0), wedge(k, e)
        if other_front:
            tilt = wedge(k0, e)
        c = comm(flow, tilt)
        sign = np.sign((c * tilt).sum())
        worst = max(worst, np.abs(c - sign * tilt).max() / np.abs(tilt).max())
        signs.add(sign)
        x, z = coordinates(flow), coordinates(tilt)
        rows.append((np.outer(x, z) - np.outer(z, x))[np.triu_indices(D, 1)])
    rows = np.array(rows)
    return np.linalg.matrix_rank(rows / np.linalg.norm(rows, axis=1)[:, None], tol=1e-8), D * (D - 1) // 2, worst if len(signs) == 1 else 1, sum(signs)


table = {d: fixed_brackets(d) for d in (2, 3, 4)}
check("flow and tilt on one front obey [flow, tilt] = tilt in relativity", all(t[2] < 1e-9 for t in table.values()))
check("each cut has two fronts: a tilt along one grows under its flow, along the other it shrinks", table[3][3] == 1 and fixed_brackets(3, other_front=True)[3] == -1)
check("this rule, on all fronts, fixes every bracket. No freedom is left, in any dimension tried", all(t[0] == t[1] for t in table.values()), ", ".join(f"d = {d}: {t[0]} of {t[1]}" for d, t in table.items()))
one = fixed_brackets(3, trials=6)
check("a few fronts are not enough", one[0] < one[1], f"6 pairs fix {one[0]} of {one[1]}")

# can any two flat cuts be joined by steps along shared fronts?
null = lambda: (lambda v: np.append(1, v / np.linalg.norm(v)))(rng.normal(size=3))
eta = np.diag([-1.0, 1, 1, 1])


def step(k, a, b):
    """Lorentz motion that keeps the light ray k and moves the light ray a to b (up to scale)."""
    a, b = a / (k @ eta @ a), b / (k @ eta @ b)
    e = b - a
    e = e - (e @ eta @ a) * k - (e @ eta @ k) * a
    norm = e @ eta @ e
    g = expm((np.outer(k, e) - np.outer(e, k)) @ eta)
    return min((g_ for g_ in (g, np.linalg.inv(g))), key=lambda g_: np.abs(g_ @ a / (k @ eta @ g_ @ a) - b).max()), norm


worst = 0
for _ in range(50):
    k, l, k2, l2 = null(), null(), null(), null()
    g1 = step(k, l, l2)[0]                                     # (k, l) -> (k, l2), shared ray k
    g2 = step(l2, k, k2)[0]                                    # (k, l2) -> (k2, l2), shared ray l2
    g = g2 @ g1
    parallel = lambda a, b: np.abs(a / a[0] - b / b[0]).max()
    worst = max(worst, parallel(g1 @ k, k), parallel(g1 @ l, l2), parallel(g @ k, k2), parallel(g @ l, l2))
check("any two flat cuts are joined by two steps, each along a shared light front", worst < 1e-8, f"50 random pairs, error {worst:.0e}")

# ---------------------------------------------------------------- D
print("\nD. The smallest cut, reworded")
steep = [0.0, 0.9, 0.99, 0.9999]
fold = np.arcsin(np.sin(40 * y)) / 40
zigzag = [area(s * fold, s * fold) for s in steep]             # u = v: pure time
check("'the smallest cut that encloses this side' is zero: a cut that zigzags in time has as little area as you like", zigzag[0] > 0.999 and zigzag[-1] < 0.04 and all(a > b for a, b in zip(zigzag, zigzag[1:])), ", ".join(f"{z:.2f}" for z in zigzag))


def smallest(tilt, wave=lambda y: np.sin(y)):
    """Smallest cut in a snapshot that leaves the front with slope `tilt`, pushed outward by s >= 0 from the cut u = wave."""
    grid = np.linspace(0, 2 * math.pi, 61)
    h = grid[1] - grid[0]

    def value(s):
        s = np.append(s, s[0])
        du, dv = np.diff(wave(grid) - s) / h, tilt * np.diff(s) / h
        return np.sqrt(np.maximum(1 - du * dv, 1e-9)).mean()
    r = minimize(value, np.full(60, 0.5), bounds=[(0, None)] * 60, method="L-BFGS-B")
    return min(r.fun, value(np.zeros(60)))


low = [smallest(t) for t in (0.4, 0.1, 0.02)]
check("snapshot by snapshot it works: the smallest cut of a snapshot is a little smaller than the wavy cut of the front", all(0.9 < a < 1 for a in low), ", ".join(f"{a:.4f}" for a in low))
check("and the largest of these values, over all snapshots, is the area of the cut itself", 1 - low[0] > 3 * (1 - low[1]) > 9 * (1 - low[2]) and 1 - low[2] < 0.002)

# ---------------------------------------------------------------- E
print("\nE. Spin")


vector = [np.zeros((4, 4)) for _ in range(3)]
for j in range(3):
    vector[j][0, j + 1] = vector[j][j + 1, 0] = 1
half = [s / 2 for s in sigma]                                  # boosts on a spin-1/2 particle


def leftover(r, angle, gens):
    """Rotation left after boosting by r along x, then by r at `angle`, and straight back."""
    b = lambda a, x: expm(x * (math.cos(a) * gens[0] + math.sin(a) * gens[1]))
    total = b(0, r) @ b(angle, r)
    if len(total) == 4:
        v = total[:, 0]
    else:
        h = total @ total.conj().T
        v = np.array([np.trace(h).real / 2] + [np.trace(h @ s).real / 2 for s in sigma])
    return b(math.atan2(v[2], v[1]), -math.acosh(v[0])) @ total


def angle_of(r):
    q = leftover(r, math.pi / 2, vector)
    return math.atan2(q[2, 1], q[1, 1])


low_r, high_r = 0.1, 5.0
for _ in range(80):
    mid = (low_r + high_r) / 2
    low_r, high_r = (mid, high_r) if abs(angle_of(mid)) < math.pi / 6 else (low_r, mid)
turn12 = [np.linalg.matrix_power(leftover(mid, math.pi / 2, g), 12) for g in (vector, half)]
check("twelve loops of three boosts, no rotation used: a full turn. Vectors come back, spin 1/2 changes sign", np.abs(turn12[0] - np.eye(4)).max() < 1e-7 and np.abs(turn12[1] + np.eye(2)).max() < 1e-7, f"boosts of {math.tanh(mid):.3f} of light speed")
small = 0.01
thomas = angle_of(small) / small**2
check("a small loop turns by half the product of the two speeds: Thomas's factor 1/2 for the electron in the atom", abs(abs(thomas) - 0.5) < 1e-4, f"{abs(thomas):.4f}")
slow = np.array([1e-3, 0, 0])
check("the counterexample from part A would get another factor", abs(laws["relativity"](slow) * m - 0.5) < 1e-6 and abs(laws["other"](slow) * m - 0.5) > 0.1, f"{laws['other'](slow):.2f} instead of 0.50")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
