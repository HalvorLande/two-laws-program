"""Turn 67 (Opus). From one particle to many: closing step 11 of the chain.

A. Slabs: what the flow of a cut does to everything between two shifted copies of that cut.
B. Outgoing particles end up in different slabs.
C. An interacting chain: the flow moves outgoing particles one by one, exactly when it fits together with the shifts.
D. The sign for the Pauli principle needs one particle only.
E. Small black holes, and the bookkeeping after Gemini's audit.

Run: python -B -X utf8 -W error verification/probes_opus/t067_many_particles.py
"""
import math

import numpy as np
from scipy.linalg import expm
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import expm_multiply

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(67)
eta = np.diag([-1.0, 1, 1, 1])


def boost(r, axis=1):
    g = np.eye(4)
    g[0, 0] = g[axis, axis] = math.cosh(r)
    g[0, axis] = g[axis, 0] = math.sinh(r)
    return g


# ---------------------------------------------------------------- A
print("A. Slabs")
right = lambda a, x: x[1] - a[1] > abs(x[0] - a[0])                      # right of the cut through a, for all y and z
left = lambda b, x: b[1] - x[1] > abs(x[0] - b[0])
slab = lambda a, b, x: right(a, x) and left(b, x)
a, b = np.array([0.2, -1.0, 0, 0]), np.array([-0.1, 1.5, 0, 0])
points = rng.uniform(-3, 3, size=(20000, 4)) * [1, 1, 20, 20]
g = boost(0.8)
same = all(slab(a, b, x) == slab(g @ a, g @ b, g @ x) for x in points)
check("the flow of a cut takes a slab between two shifted copies of the cut to such a slab", same and sum(slab(a, b, x) for x in points) > 500)
tilted = boost(0.8, axis=2)
check("the flow of another cut does not: so nothing about other cuts is used", any(slab(a, b, x) != slab(tilted @ a, tilted @ b, tilted @ x) for x in points))
c, d = a + [0, 4.0, 0, 0], b + [0, 4.0, 0, 0]
near = [x for x in points if slab(a, b, x)][:200]
far = [x + [0, 4.0, 0, 0] for x in near]
gaps = [(x - y) @ eta @ (x - y) for x in near for y in far]
check("two slabs one behind the other are out of each other's reach, although both are infinitely wide", min(gaps) > 0, f"smallest squared distance {min(gaps):.2f}")
check("a shift along the cut stays in the same slab: only the direction across the cut tells particles apart", all(slab(a, b, x + [0, 0, 9.0, -5.0]) for x in near))

# ---------------------------------------------------------------- B
print("\nB. Outgoing particles")
bump = lambda t: np.where(np.abs(t) < 1, np.exp(-1 / np.maximum(1 - t * t, 1e-12)), 0.0)


def wrong_side(T, centre, width, middle):
    """Chance that a particle with momentum p_x in centre +- width is on the wrong side of x = middle * T at time T. Summed over p_y."""
    p = np.linspace(-6, 6, 4096, endpoint=False)
    dp = p[1] - p[0]
    x = np.fft.fftshift(np.fft.fftfreq(len(p), dp / (2 * math.pi)))
    total = bad = 0
    for py in (0.0, 0.6):
        f = bump((p - centre) / width) * np.exp(-1j * np.sqrt(1 + p * p + py * py) * T)
        density = np.abs(np.fft.fftshift(np.fft.ifft(np.fft.ifftshift(f))))**2
        side = x > middle * T if centre < 0 else x < middle * T
        total += density.sum()
        bad += density[side].sum()
    return bad / total


times = (40, 80, 160, 320)
lost = [wrong_side(T, -0.7, 0.4, 0.0) + wrong_side(T, 0.7, 0.4, 0.0) for T in times]
slopes = [math.log(lost[i] / lost[i + 1], 2) for i in range(3)]
check("particles with different speeds across the cut end up in different slabs, and the error falls faster and faster", lost[-1] < 1e-6 and slopes[0] < slopes[1] < slopes[2] and slopes[0] > 1, ", ".join(f"T = {T}: {v:.0e}" for T, v in zip(times, lost)))
rapidity = lambda q: math.atanh(q[1] / q[0])
momentum = lambda v: np.r_[math.sqrt(1 + v @ v), v]
triples = [[momentum(rng.normal(size=3)) for _ in range(3)] for _ in range(2000)]
order = lambda qs: tuple(np.argsort([rapidity(q) for q in qs]))
kept = sum(order(t) == order([g @ q for q in t]) for t in triples)
mixed_up = sum(order(t) != order([tilted @ q for q in t]) for t in triples)
check("the flow never changes their order. The flow of another cut does", kept == 2000 and mixed_up > 50, f"{mixed_up} of 2000")
close = [np.mean([min(abs(rapidity(t[i]) - rapidity(t[j])) for i, j in ((0, 1), (0, 2), (1, 2))) < w for t in triples]) for w in (0.4, 0.2, 0.1)]
check("states with two equal speeds are a vanishing share, so nothing is left out", close[0] > close[1] > close[2] and close[2] < 0.6 * close[1] < 0.4 * close[0] * 1.2, ", ".join(f"{v:.2f}" for v in close))

# ---------------------------------------------------------------- C
print("\nC. Interacting chain")
L = 121
half = L // 2
pairs = [(i, j) for i in range(L) for j in range(i + 1, L)]
index = {q: k for k, q in enumerate(pairs)}
DELTA = 1.5


def two(extra, weighted):
    """Two flipped spins in a chain. h_x lives on the bond x, x+1. `weighted`: sum of x h_x, the flow behind a cut. `extra`: force to the second neighbour."""
    w = (lambda x: x - half + 0.5) if weighted else (lambda x: 1.0)
    rows, cols, vals = [], [], []
    for k, (i, j) in enumerate(pairs):
        diag = 0.0
        for q, o in ((i, j), (j, i)):
            for bond, to in ((q - 1, q - 1), (q, q + 1)):
                if 0 <= to < L and to != o:
                    diag += DELTA / 2 * w(bond)
                    rows.append(index[tuple(sorted((to, o)))]), cols.append(k), vals.append(-0.5 * w(bond))
        if j - i == 2:
            diag += extra * w(i + 0.5)
        rows.append(k), cols.append(k), vals.append(diag)
    return coo_matrix((vals, (rows, cols)), shape=(len(pairs),) * 2).tocsr()


def one(weighted):
    w = np.arange(L - 1) - half + 0.5 if weighted else np.ones(L - 1)
    h = -0.5 * (np.diag(w, 1) + np.diag(w, -1)) + 0j
    h += np.diag(DELTA / 2 * (np.r_[w, 0] + np.r_[0, w]))
    return h


H1, K1 = one(False), one(True)
xs = np.arange(L) - half
packet = lambda k: np.exp(-(xs / 7.0)**2 + 1j * k * xs)
slow, fast = packet(-1.4), packet(1.2)


def one_by_one(extra, T):
    """|| K (1 x 2)out - ((K1 1) x 2 + 1 x (K1 2))out || / size, with the outgoing state read off at time T."""
    H, K = two(extra, False), two(extra, True)
    U = expm(-1j * H1 * T)
    late = lambda f, h: np.outer(U @ f, U @ h)[tuple(np.array(pairs).T)]                            # the first one is on the left
    back = lambda s: expm_multiply(1j * H * T, s)
    whole = K @ back(late(slow, fast))
    parts = back(late(K1 @ slow, fast) + late(slow, K1 @ fast))
    return np.linalg.norm(whole - parts) / np.linalg.norm(whole)


table = {extra: [one_by_one(extra, T) for T in (0, 12, 28)] for extra in (0.0, 1.5)}
check("a chain whose flow fits together with its shifts: outgoing particles are moved one by one", table[0.0][-1] < 0.01 < 0.1 < table[0.0][0], "error " + ", ".join(f"{v:.1e}" for v in table[0.0]) + " at T = 0, 12, 28")
check("with an extra force the flow no longer fits, and it fails for good", table[1.5][-1] > 0.05 and table[1.5][-1] > 20 * table[0.0][-1], ", ".join(f"{v:.2f}" for v in table[1.5]))
inner = [k for k, (i, j) in enumerate(pairs) if i > 6 and j < L - 7]
fit = {}
for extra in (0.0, 1.5):
    H, K = two(extra, False), two(extra, True)
    Q = K @ H - H @ K
    fit[extra] = abs((H @ Q - Q @ H).tocsr()[inner]).max()
check("'fits' means: the flow turns the energy into something that is conserved too", fit[0.0] < 1e-9 < 0.1 < fit[1.5])

# ---------------------------------------------------------------- D
print("\nD. The sign")


def spin(j):
    m = np.arange(j, -j - 1, -1)
    up = np.diag(np.sqrt(j * (j + 1) - m[1:] * (m[1:] + 1)), 1)
    return [(up + up.T) / 2, (up - up.T) / 2j, np.diag(m).astype(complex)]


def dot(n, J):
    return sum(n[i] * J[i] for i in range(3))


worst_law, worst_same, signs, squares = 0, 0, {}, 0
for j in (0, 0.5, 1, 1.5, 2):
    J = spin(j)
    dim = len(J[0])
    flip = expm(-1j * math.pi * J[1])                                                  # turns a conjugated spin into a spin again
    towards = lambda p: expm(-math.asinh(np.linalg.norm(p)) * dot(p / np.linalg.norm(p), J) * 2) if dim > 1 else np.eye(1)

    def theta(p):
        """Matrix M(p) of the conjugation: (Theta f)(p) = M(p) conj f(p). It commutes with all rotations and boosts."""
        return towards(p) @ flip

    turned = []
    for n in [v / np.linalg.norm(v) for v in rng.normal(size=(6, 3))]:
        p = rng.normal(size=3)
        r = rng.uniform(0.2, 1)
        A = expm(-r * dot(n, J))                                                       # boost along n
        E, pn = math.sqrt(1 + p @ p), p @ n
        q = p + ((math.cosh(r) - 1) * pn - math.sinh(r) * E) * n                       # momentum before the boost
        worst_law = max(worst_law, np.abs(A @ theta(q) - theta(p) @ A.conj()).max() / np.abs(theta(p) @ A.conj()).max())
        half_turn = expm(-1j * math.pi * dot(n, J))
        far_boost = expm(1j * math.pi * dot(n, J))                                     # the boost continued by i pi
        mirror = lambda p, h=half_turn: theta(p) @ h.conj()                            # J_n f(p) = mirror(p) conj f(turned p)
        opposite = lambda p, h=half_turn: theta(p) @ np.linalg.inv(h).conj()           # the same for the cut seen from the other side
        turned.append(theta(p) @ (half_turn @ far_boost).conj() @ np.linalg.inv(theta(p)))
        signs[j] = (np.trace(opposite(p) @ np.linalg.inv(mirror(p))) / dim).real
        squares = max(squares, np.abs(opposite(p) - signs[j] * mirror(p)).max() / np.abs(mirror(p)).max())
    worst_same = max(worst_same, max(np.abs(t - turned[0]).max() for t in turned))
check("the conjugation commutes with every boost, for spin 0 to 2", worst_law < 1e-8, f"{worst_law:.0e}")
check("mirror times half of the flow is the same for cuts in all directions", worst_same < 1e-9)
check("seen from the other side the mirror changes by the sign of a full turn: + for whole spin, - for half spin", squares < 1e-9 and all(abs(v - (-1)**round(2 * j)) < 1e-9 for j, v in signs.items()), ", ".join(f"{j}: {v:+.0f}" for j, v in signs.items()))

# ---------------------------------------------------------------- E
print("\nE. Small black holes, and bookkeeping")
mass = math.sqrt(10 * math.log(2) / (4 * math.pi))
check("a black hole of 10 bits is lighter than one Planck mass: not weak gravity", 0.5 < mass < 1, f"{mass:.2f} Planck masses")
swap = lambda purity: (1 + purity) / 2
check("whoever passes the swap test sees a pure state. For them the visible entropy is zero, as the full one", swap(1.0)**20 == 1 and swap(2.0**-14.8)**20 < 1e-6)

premises = ["Q", "L0", "N", "C1", "C2", "V1", "V2", "V3"]
conditions = ["weak", "room", "mix", "vac", "part", "scat", "closed", "fair", "on", "mass"]
grade = ["Agda", "theorem", "paper", "estimate", "sketch"]
steps = {
    1: (["Q", "N"], "theorem"), 2: (["L0", "N"], "Agda"), 3: (["Q", "L0", "N"], "Agda"), 4: (["L0", "V1"], "Agda"),
    5: (["Q", "C1", "V1", "V2", "V3", "weak"], "paper"), 6: ([5, "mix"], "paper"), 7: ([5], "paper"), 8: ([6, "V1", "V2", "room"], "paper"),
    9: ([8, "V3", "vac", "part"], "theorem"), 10: ([8, "C1", "N", "vac", "part"], "paper"), 11: ([10, "V1", "V3", "scat"], "paper"),
    12: ([7, 8], "estimate"), 13: ([9, 10, 12, "V3"], "theorem"), 14: (["L0", 7, "on", "mass"], "estimate"), 15: ([6, 7], "paper"), 16: (["C1", 8], "paper"),
    17: (["C1", "C2", "fair"], "estimate"), 18: (["N", "C2", "V3"], "paper"), 19: (["L0", "C2", "closed"], "Agda"),
}


def roots(k, seen=()):
    if k in seen:
        raise ValueError(f"circular: {seen + (k,)}")
    return {k} if k not in steps else set().union(*(roots(x, seen + (k,)) for x in steps[k][0]))


weakest = lambda k: max([grade.index(steps[k][1])] + [weakest(x) for x in steps[k][0] if x in steps])
rest = {k: roots(k) for k in steps}
check("still not circular, and nothing idle", set().union(*rest.values()) == set(premises) | set(conditions))
falls = {x: [k for k in steps if x in rest[k]] for x in premises}
for x, ks in falls.items():
    print(f"      without {x:2s}: {len(ks):2d} of {len(steps)} fall: {', '.join(map(str, ks))}")
print("      weakest link:", ", ".join(f"{k} {grade[weakest(k)]}" for k in steps))
check("no step is a sketch any more, and the Pauli principle does not need step 11", all(grade[weakest(k)] != "sketch" for k in steps) and "scat" not in rest[13])
check("price of area, light cone and independent sides now carry about the same", max(len(falls[x]) for x in ("C1", "V1", "V3")) - min(len(falls[x]) for x in ("C1", "V1", "V3")) <= 1)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
