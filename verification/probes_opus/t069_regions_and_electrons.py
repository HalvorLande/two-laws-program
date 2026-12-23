"""Turn 69 (Opus). Regions follow relativity too, and what that means for the electron.

A. The flow theorem: energy through a piece of a light front can only grow or shrink at the one natural rate.
B. A piece and the rest of the front: together they leave only the growing rate, for all states and not only for particles.
C. Charges: neutral matter fixes everything except one sign.
D. The sign: the wrong one breaks independent sides at order one, for free particles.
E. What a viewpoint can still reach.
F. Bookkeeping.

Run: python -B -X utf8 -W error verification/probes_opus/t069_regions_and_electrons.py
"""
import cmath
import itertools
import math

import numpy as np
from scipy.integrate import quad
from scipy.special import kv

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(69)

# ---------------------------------------------------------------- A
print("A. The flow theorem")
# M: everything behind a cut, generator K. N_c inside M: the cut pushed outward by c on one piece of the front, generator K - 2 pi c P, P >= 0.
# General theorem on regions inside regions: w(z) = exp(-izK) exp(iz(K - 2 pi c P)) has size at most 1 for -1/2 < Im z < 0 and is unitary at Im z = -1/2.
# With P^z = exp(-izK) P exp(izK) it obeys w' = -2 pi i c P^z w.


def edge(flowed, c, n, steps=400):
    """w(-i/2), and the largest size of w on the way there, for a given P^z."""
    w, largest, h = np.eye(n, dtype=complex), 0.0, -0.5j / steps
    rhs = lambda z, w: -2j * math.pi * c * flowed(z) @ w
    for k in range(steps):
        z = k * h
        k1 = rhs(z, w)
        k2 = rhs(z + h / 2, w + h / 2 * k1)
        k3 = rhs(z + h / 2, w + h / 2 * k2)
        k4 = rhs(z + h, w + h * k3)
        w = w + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        largest = max(largest, np.linalg.norm(w, 2))
    return np.linalg.norm(w.conj().T @ w - np.eye(n)), largest


one = np.eye(1)
rates = {"grows at the natural rate": lambda z: cmath.exp(2 * math.pi * z) * one, "shrinks at it": lambda z: cmath.exp(-2 * math.pi * z) * one,
         "both": lambda z: (0.3 * cmath.exp(2 * math.pi * z) + 0.7 * cmath.exp(-2 * math.pi * z)) * one, "constant": lambda z: one,
         "half the rate": lambda z: cmath.exp(math.pi * z) * one, "twice the rate": lambda z: cmath.exp(4 * math.pi * z) * one,
         "three times": lambda z: cmath.exp(6 * math.pi * z) * one}
result = {k: edge(f, 0.4, 1) for k, f in rates.items()}
allowed = [k for k, (off, big) in result.items() if off < 1e-8 and big < 1 + 1e-8]
check("only the natural rate is allowed, growing, shrinking or both", allowed == ["grows at the natural rate", "shrinks at it", "both"], "; ".join(f"{k}: {a:.0e}, {b:.2f}" for k, (a, b) in result.items()))

inner = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
A = inner @ inner.conj().T / 6
turn = np.array([0.0, 0.8, 2.1])
twisted = lambda z: cmath.exp(2 * math.pi * z) * np.diag(np.exp(-1j * z * turn)) @ A @ np.diag(np.exp(1j * z * turn))
straight = lambda z: cmath.exp(2 * math.pi * z) * A
check("a flow that also turns something inside is excluded, without any limit on the number of inner states", edge(straight, 0.4, 3)[0] < 1e-8 < 0.01 < edge(twisted, 0.4, 3)[0], f"{edge(twisted, 0.4, 3)[0]:.2f}")

# ---------------------------------------------------------------- B
print("\nB. All states")
# For a state s let h_A(z) = lim (1 - Re<s, w(z) s>)/c for the piece A, x = Re z, y = -Im z. Then h_A >= 0 (w has size at most 1), h_A is harmonic,
# h_A = 0 at y = 0 with slope 2 pi <P_A^x>. Value and slope at y = 0 fix a harmonic function, and P_A + P_rest = P_whole (step 5), so h_A + h_rest = h_whole.
# Step 8: the whole front grows at the natural rate, h_whole = exp(2 pi x) sin(2 pi y). Hence 0 <= h_A <= h_whole. No smoothness at y = 1/2 is needed.
rate = lambda k: lambda x, y: np.exp(k * math.pi * x) * np.sin(abs(k) * math.pi * y)
shapes = {"natural": rate(2), "shrinks": rate(-2), "constant": lambda x, y: y, "half the rate": rate(1), "twice the rate": rate(4), "a tenth slower": rate(1.8), "a tenth faster": rate(2.2)}


def laplace(f, h=0.004):
    x, y = np.meshgrid(np.linspace(-1, 1, 21), np.linspace(0.02, 0.48, 24), indexing="ij")
    lap = (f(x + h, y) + f(x - h, y) + f(x, y + h) + f(x, y - h) - 4 * f(x, y)) / h**2
    return np.abs(lap).max() / np.abs(f(x, y)).max()


check("all candidates are harmonic and start from zero", all(laplace(f) < 0.1 and abs(f(0.3, 0.0)) < 1e-15 for f in shapes.values()) and laplace(lambda x, y: np.exp(2 * math.pi * x) * np.sin(math.pi * y)) > 10)
xs, ys = np.meshgrid(np.linspace(-15, 15, 301), np.linspace(0, 0.5, 202)[1:-1], indexing="ij")
part = {k: f(xs, ys) / shapes["natural"](xs, ys) for k, f in shapes.items()}
fits = [k for k, q in part.items() if q.min() >= 0 and 1e-3 * q.max() <= 1]
check("a piece may only take a fixed share of the whole: even a thousandth of any other rate makes the piece or the rest negative", fits == ["natural"], ", ".join(fits))


def pushed(push, t, y0=(0.3, 0.9), p=(0.7, 1.1), steps=2000):
    """Energy through the rays with y > 1/2, weighted smoothly, along the flow of two rays that push each other (turn 65)."""
    y1, y2 = y0
    h = t / steps
    F = lambda d: math.exp(-d * d) * d
    for _ in range(steps):
        d = y1 - y2
        k1 = push * F(d)
        k2 = push * F(d + h * k1)                                              # y1 moves by +F, y2 by -F, so d by 2F: midpoint
        y1, y2 = y1 + h * k2, y2 - h * k2
    g = lambda y: 1 / (1 + math.exp(-6 * (y - 0.5)))
    return math.exp(2 * math.pi * t) * (p[0] * g(y1) + p[1] * g(y2))


times = np.linspace(-0.6, 0.6, 25)
base = np.array([np.exp(2 * math.pi * times), np.exp(-2 * math.pi * times)]).T


def misfit(push):
    v = np.array([pushed(push, t) for t in times])
    w = 1 / np.exp(2 * math.pi * times)
    c = np.linalg.lstsq(base * w[:, None], v * w, rcond=None)[0]
    return np.linalg.norm((base @ c - v) * w) / np.linalg.norm(v * w)


check("so the pushing rays of turn 65 are excluded, for any number of particles", misfit(0.0) < 1e-10 < 0.01 < misfit(1.0), f"misfit {misfit(1.0):.3f}")

# ---------------------------------------------------------------- C
print("\nC. Charges")
known = {  # name: (charge, twice the spin, other conserved labels)
    "electron": (-1, 1), "muon": (-1, 1), "tau": (-1, 1), "neutrino": (0, 1), "proton": (1, 1), "neutron": (0, 1), "pi+": (1, 0), "pi0": (0, 0), "K+": (1, 0), "Delta++": (2, 3),
    "Omega-": (-1, 3), "W+": (1, 2), "Z": (0, 2), "photon": (0, 2), "helium nucleus": (2, 0), "deuteron": (1, 2), "lithium-7 nucleus": (3, 3)}
names = list(known)
rows = []
for size in (1, 2, 3, 4):
    for combo in itertools.combinations_with_replacement(range(len(names)), size):
        if sum(known[names[i]][0] for i in combo) == 0:
            row = np.zeros(len(names), dtype=np.uint8)
            for i in combo:
                row[i] ^= 1
            rows.append(row)


def solutions(rows, n):
    """All sign patterns 'breaks the connection' (0 or 1 per kind) that leave every neutral combination in order."""
    M = np.array(rows, dtype=np.uint8) if len(rows) else np.zeros((0, n), dtype=np.uint8)
    pivots, r = [], 0
    for c in range(n):
        hit = np.flatnonzero(M[r:, c]) if r < len(M) else []
        if len(hit) == 0:
            continue
        M[[r, r + hit[0]]] = M[[r + hit[0], r]]
        for i in np.flatnonzero(M[:, c]):
            if i != r:
                M[i] ^= M[r]
        pivots.append(c)
        r += 1
    free = [c for c in range(n) if c not in pivots]
    out = []
    for f in free:
        v = np.zeros(n, dtype=np.uint8)
        v[f] = 1
        for i, c in enumerate(pivots):
            v[c] = M[i, f]
        out.append(v)
    return out


left_over = solutions(rows, len(names))
pattern = left_over[0] if left_over else None
check("if all neutral combinations are in order, exactly one pattern of violations is left: all odd charges together", len(left_over) == 1 and {"electron", "proton"} <= {k for i, k in enumerate(names) if pattern[i]} and all(pattern[i] == abs(known[k][0]) % 2 for i, k in enumerate(names)), ", ".join(k for i, k in enumerate(names) if pattern[i]))
settled = rows + [np.eye(len(names), dtype=np.uint8)[names.index("electron")]]
check("one single odd charge in order puts all of them in order", solutions(settled, len(names)) == [])
check("without the neutral combinations nothing would follow", len(solutions([], len(names))) == len(names))

# ---------------------------------------------------------------- D
print("\nD. The sign")


g0 = np.diag([1, 1, -1, -1]).astype(complex)
sigma = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]], complex)]
g = [np.block([[np.zeros((2, 2)), s], [-s, np.zeros((2, 2))]]) for s in sigma]
nodes = lambda n, a, b: (lambda q: ((b - a) / 2 * q[0] + (a + b) / 2, (b - a) / 2 * q[1]))(np.polynomial.legendre.leggauss(n))
CUT = 16.0
pp, wp = nodes(260, 0, 5 * CUT)
cc, wc = nodes(160, -1, 1)
ff = 2 * math.pi * np.arange(3) / 3
P, C, F = (q.ravel() for q in np.meshgrid(pp, cc, ff, indexing="ij"))
W = (wp[:, None, None] * wc[None, :, None] * np.full(3, 2 * math.pi / 3)[None, None, :]).ravel() * P**2 * np.exp(-(P / CUT) ** 2) / (2 * math.pi) ** 3
E = np.sqrt(1 + P**2)
vec = np.array([P * C, P * np.sqrt(1 - C**2) * np.cos(F), P * np.sqrt(1 - C**2) * np.sin(F)])
slash = E[:, None, None] * g0 - np.einsum("in,iab->nab", vec, np.array(g))
u = ((slash + np.eye(4)) / np.sqrt(E + 1)[:, None, None])[:, :, :2]            # particles, two spins
v = ((np.eye(4) - slash) / np.sqrt(E + 1)[:, None, None])[:, :, 2:]            # antiparticles, two spins
check("both kinds of waves solve their own equation", max(np.abs(slash @ u - u).max(), np.abs(slash @ v + v).max()) < 1e-9 * CUT**2)


def two_ways(r, spin):
    """<psi(x) psi*(0)> and <psi*(0) psi(x)> at equal times and distance r, both summed over positive energies only."""
    wave = W * np.exp(1j * vec[0] * r) / (2 * E)
    if spin == 0:
        return np.array([[wave.sum()]]), np.array([[(W * np.exp(-1j * vec[0] * r) / (2 * E)).sum()]])
    return np.einsum("n,nas,nbs->ab", wave, u, u.conj()) @ g0, np.einsum("n,nas,nbs->ab", W * np.exp(-1j * vec[0] * r) / (2 * E), v, v.conj()) @ g0


table = {}
for spin in (0, 0.5):
    for r in (0.75, 1.0, 2.0):
        ahead, back = two_ways(r, spin)
        size = np.abs(ahead).max()
        table[spin, r] = (np.abs(ahead - back).max() / size, np.abs(ahead + back).max() / size)     # Bose, Fermi
known_D = lambda r: kv(1, r) / (4 * math.pi**2 * r)
blurred = lambda r, h=1e-3: known_D(r) + ((known_D(r + h) - 2 * known_D(r) + known_D(r - h)) / h**2 + (known_D(r + h) - known_D(r - h)) / (h * r)) / CUT**2      # the soft cut-off blurs a little
off = [abs(two_ways(r, 0)[0][0, 0].real / blurred(r) - 1) for r in (0.75, 1.0, 2.0)]
check("the sum over waves gives the known free propagation", max(off) < 0.005, f"{max(off):.1e}")
check("spin 0 with Bose and spin 1/2 with Fermi: the two sides do not disturb each other", all(table[0, r][0] < 1e-6 and table[0.5, r][1] < 1e-6 for r in (0.75, 1.0, 2.0)))
check("the wrong way round they do, twice as strongly as they are correlated at all", all(abs(table[0, r][1] - 2) < 1e-6 and abs(table[0.5, r][0] - 2) < 1e-6 for r in (0.75, 1.0, 2.0)), "at every distance tried")
alpha = 1 / 137.036
check("size only: repairing this would take a change of 100 %, ten times alpha/pi is 2 %", 10 * alpha / math.pi < 0.03, f"alpha/pi = {alpha / math.pi:.4f}; not a calculation of the correction")

# ---------------------------------------------------------------- E
print("\nE. What a viewpoint can still reach")


def caught(record, chaser, late):
    """When a chaser who starts later catches a record that left at speed `record`, in flat space."""
    return chaser * late / (chaser - record) if chaser > record else math.inf


speeds = [0.5, 0.99, 1 - 1e-6]
check("flat space: whatever has rest mass can still be caught by someone who starts later", all(caught(q, (1 + q) / 2, 1.0) < math.inf for q in speeds), ", ".join(f"{caught(q, (1 + q) / 2, 1.0):.0e}" for q in speeds))
check("light cannot, however short the delay", all(caught(1.0, q, late) == math.inf for q in speeds + [1.0] for late in (1.0, 1e-9)))
reach = quad(lambda t: math.exp(-t) * 0.5 * math.exp(-t) / math.sqrt(0.75 + 0.25 * math.exp(-2 * t)), 0, 60)[0]
check("with dark energy a slow record escapes as well, once the chaser waits too long", abs(reach - (1 - math.sqrt(0.75)) / 0.5) < 1e-9 and reach < 1, f"start at half light speed: after {-math.log(reach):.1f} Hubble times")

# ---------------------------------------------------------------- F
print("\nF. Bookkeeping")
premises = ["Q", "L0", "N", "C1", "C2", "V1", "V2", "V3"]
conditions = ["weak", "room", "mix", "vac", "short", "closed", "fair", "on", "mass", "alpha"]
steps = {
    1: (["Q", "N"], "theorem"), 2: (["L0", "N"], "Agda"), 3: (["Q", "L0", "N"], "Agda"), 4: (["L0", "V1"], "Agda"),
    5: (["Q", "C1", "V1", "V2", "V3", "weak"], "paper"), 6: ([5, "mix"], "paper"), 7: ([5], "paper"), 8: ([6, "V1", "V2", "room"], "paper"),
    9: ([11, "V3", "short"], "theorem"), 10: ([5, 8, "V1", "vac"], "paper"), 11: ([10, "V1", "V3"], "paper"),
    12: ([7, 8], "estimate"), 13: ([11, 12, "C1", "V3", "short"], "theorem"), 14: (["L0", 7, "on", "mass"], "estimate"), 15: ([6, 7], "paper"), 16: (["C1", 8], "paper"),
    17: (["C1", "C2", "fair"], "estimate"), 18: (["N", "C2", "V3"], "paper"), 19: (["L0", "C2", "closed"], "Agda"), 20: ([13, "V3", "alpha"], "estimate"),
}


def roots(k, seen=()):
    if k in seen:
        raise ValueError(f"circular: {seen + (k,)}")
    return {k} if k not in steps else set().union(*(roots(x, seen + (k,)) for x in steps[k][0]))


rest = {k: roots(k) for k in steps}
check("not circular, nothing idle", set().union(*rest.values()) == set(premises) | set(conditions))
falls = {v: [k for k in steps if v in rest[k]] for v in premises}
for v, ks in falls.items():
    print(f"      without {v:2s}: {len(ks):2d} of {len(steps)} fall: {', '.join(map(str, ks))}")
check("full symmetry and antimatter no longer need N, sharp masses or outgoing particles", not {"N", "mass"} & (rest[9] | rest[11]))
check("still no use of Law 0 in relativity, gravity, antimatter or the Pauli principle", not any("L0" in rest[k] for k in (5, 6, 7, 8, 9, 10, 11, 13, 20)))

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
