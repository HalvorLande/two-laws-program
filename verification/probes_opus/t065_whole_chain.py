"""Turn 65 (Opus). The whole chain, with every premise in its final wording.

A. Repairing step 3 of turn 63: light rays of a front, after Gemini's counterexample.
B. The rule for the entropy of a side: the largest value always exists, but in a closed world it is zero for every side.
C. Thomas's factor in a storage ring.
D. Bookkeeping: what rests on what, is anything circular, and what falls with each premise.

Run: python -B -X utf8 -W error verification/probes_opus/t065_whole_chain.py
"""
import itertools
import math

import numpy as np
import sympy as sp
from scipy.optimize import least_squares
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(65)
comm = lambda a, b: a @ b - b @ a

# ---------------------------------------------------------------- A
print("A. Light rays of a front")


def mixed(d):
    x = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    return x @ x.conj().T / np.trace(x @ x.conj().T).real


def on(rho, dims, keep, power=None):
    """Reduced state on `keep`, then its generator -log rho (or rho^{i t}), put back on the whole space."""
    n = len(dims)
    r = rho.reshape(dims + dims)
    for q in sorted(set(range(n)) - set(keep), reverse=True):
        r = np.trace(r, axis1=q, axis2=q + r.ndim // 2)
    d = math.prod(dims[k] for k in keep)
    w, u = np.linalg.eigh(r.reshape(d, d))
    f = np.where(w > 1e-13, -np.log(np.maximum(w, 1e-300)), 0.0)
    g = (u * (f if power is None else np.where(w > 1e-13, np.exp(-1j * power * f), 0))) @ u.conj().T
    rest = [k for k in range(n) if k not in keep]
    full = np.kron(g, np.eye(math.prod(dims[k] for k in rest)))
    order = list(keep) + rest
    back = np.argsort(order)
    full = full.reshape([dims[k] for k in order] * 2)
    return full.transpose(list(back) + [b + n for b in back]).reshape(rho.shape)


# far piece of ray 1 (2), near pieces (shared bit x 2 x 2), far piece of ray 2 (2)
dims = [2, 2, 2, 2, 2]


def two_rays(shared_bit=True):
    rho = np.zeros((32, 32), complex)
    for bit in (0, 1):
        label = np.zeros((2, 2))
        label[bit, bit] = 0.5
        a, b = mixed(4).reshape(2, 2, 2, 2), mixed(4).reshape(2, 2, 2, 2)
        rho += np.einsum("ij,akcl,mbnd->iakmbjclnd", label, a, b).reshape(32, 32)      # bit, far 1, near 1, near 2, far 2
    return rho if shared_bit else mixed(32)


B, AB, BC, ABC = [0, 2, 3], [0, 1, 2, 3], [0, 2, 3, 4], [0, 1, 2, 3, 4]
errors = {}
for kind in (True, False):
    rho = two_rays(kind)
    k = {name: on(rho, dims, keep) for name, keep in (("B", B), ("AB", AB), ("BC", BC), ("ABC", ABC))}
    u = {name: on(rho, dims, keep, 0.7) for name, keep in (("B", B), ("AB", AB), ("BC", BC), ("ABC", ABC))}
    errors[kind] = (np.abs(k["AB"] + k["BC"] - k["B"] - k["ABC"]).max(), np.abs(comm(k["ABC"], k["BC"]) - comm(k["AB"], k["B"])).max(),
                    np.abs(u["ABC"] @ u["BC"].conj().T - u["AB"] @ u["B"].conj().T).max())
check("Gemini is right: rays that share a bit are not independent, and still the generators add up", errors[True][0] < 1e-11 < 0.1 < errors[False][0])
check("more than that: the flows themselves fit, and with them the commutators. For other states neither holds", max(errors[True][1:]) < 1e-11 and min(errors[False][1:]) > 0.01)

# A shift with positive energy cannot leave a trace that commutes, except the vacuum's own
s = np.linspace(-20, 20, 2001)
energies = np.linspace(0, 6, 25)
ahead, behind = np.exp(1j * np.outer(s, energies)), np.exp(-1j * np.outer(s, energies))
sizes = np.linalg.svd(np.hstack([ahead, -behind]) / math.sqrt(len(s)), compute_uv=False)
gap_only = np.linalg.svd(np.hstack([ahead[:, 1:], -behind[:, 1:]]) / math.sqrt(len(s)), compute_uv=False)
check("a correlation between two rays has only positive energies, and read backwards only negative ones: nothing but the constant is left", sizes[-1] < 1e-12 < 1e-3 < sizes[-2] and gap_only[-1] > 1e-3, f"{sizes[-1]:.0e}, next {sizes[-2]:.2f}")

# But additivity alone does not give [flow, tilt] = i tilt: rays that push each other
p1, p2, m = sp.symbols("p1 p2 m", positive=True)
y1, y2 = sp.symbols("y1 y2", real=True)
F = sp.exp(-(y1 - y2)**2) * (y1 - y2)
test = sp.exp(-p1 - 2 * p2 - y1**2 - (y2 - 1)**2)


def flow(push):
    def act(w):
        v = p1 * sp.diff(w, p1) + p2 * sp.diff(w, p2) + push * F * (sp.diff(w, y1) - sp.diff(w, y2)) + (2 + push * (sp.diff(F, y1) - sp.diff(F, y2))) * w / 2
        return sp.I * v
    return act


through = lambda f: (lambda w: (p1 * f(y1) + p2 * f(y2)) * w)                                      # energy through the rays, weighted with f
other = lambda w: (m**2 * w - sp.diff(w, y1, 2)) / p1 + (m**2 * w - sp.diff(w, y2, 2)) / p2        # shift along the other light ray
place = {p1: 0.7, p2: 1.1, y1: 0.3, y2: 0.9, m: 1.0}


def broken(push, op, sign):
    """Relative error of [flow, op] = +- i op on a test function."""
    K = flow(push)
    at = lambda w: abs(complex(w.subs(place).evalf()))
    return at(K(op(test)) - op(K(test)) - sign * sp.I * op(test)) / at(op(test))


whole, tilt = through(lambda y: 1), through(lambda y: y)
check("yet it does not settle everything: two rays that push each other keep all these rules and break [flow, tilt] = i tilt", broken(1, whole, 1) < 1e-12 and broken(0, tilt, 1) < 1e-12 and broken(1, tilt, 1) > 0.01)
check("what catches them is the other light direction", broken(0, other, -1) < 1e-10 and broken(1, other, -1) > 0.01)

# One particle: what is left is a matrix X on the inner states that turns like a vector and commutes with its adjoint
gap = 0
for _ in range(200):
    q = rng.integers(-3, 4, size=7)
    X = np.where(q[:, None] == q[None, :] + 1, rng.normal(size=(7, 7)) + 1j * rng.normal(size=(7, 7)), 0)
    gap = max(gap, abs(np.trace(np.diag(q) @ comm(X, X.conj().T)).real - np.linalg.norm(X)**2))
check("for one particle nothing is left over, if it has finitely many inner states: size of X squared = trace(spin x [X, X+]) = 0", gap < 1e-9)
n = 41
ring = np.roll(np.eye(n), 1, axis=0)
spin = np.diag(np.arange(n) - n // 2)
inside = slice(2, n - 2)
check("with infinitely many inner states something is left ('continuous spin')", np.abs(comm(ring, ring.T)).max() < 1e-12 and np.abs((comm(spin, ring) - ring)[inside, inside]).max() < 1e-12)

# And the resulting condition picks relativity out of all laws for the inner state
sigma = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]).astype(complex)]
S = [x / 2 for x in sigma]
eps = np.zeros((3, 3, 3))
for a, b, c in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
    eps[a, b, c], eps[b, a, c] = 1, -1
cross = lambda p, j: sum(eps[j, a, b] * p[a] * S[b] for a in range(3) for b in range(3))


def order_matters(p, f, slope):
    """[N_x, N_y] for tilts along the front z, for an inner law f(|p|) with this value and slope. Only the spin part can fail."""
    P, E = np.linalg.norm(p), math.sqrt(1 + p @ p)
    d = lambda i, j: slope * p[i] / P * cross(p, j) + f * sum(eps[j, i, b] * S[b] for b in range(3))
    return 1j * E * (d(0, 1) - d(1, 0)) + f * f * comm(cross(p, 0), cross(p, 1)) + 1j * S[2]


worst, singular = 0, []
for P in (0.05, 0.4, 1.3, 5.0):
    directions = [P * v / np.linalg.norm(v) for v in rng.normal(size=(6, 3))]
    miss = lambda x: np.concatenate([np.r_[o.real.ravel(), o.imag.ravel()] for o in (order_matters(p, *x) for p in directions)])
    E = math.sqrt(1 + P * P)
    allowed = [1 / (E + 1), 1 / (E - 1)]
    found = [r.x[0] for r in (least_squares(miss, [f0, g0], xtol=1e-14, ftol=1e-14, gtol=1e-14) for f0 in (-1, 0.1, 0.5, 3 / P**2) for g0 in (-1, 0, 1)) if r.cost < 1e-16]
    worst = max(worst, max(min(abs(x / a - 1) for a in allowed) for x in found)) if found else 1
    singular.append(allowed[1])
check("'two tilts along one front commute' leaves relativity's law and one that blows up at rest, nothing else", worst < 1e-6 and singular[0] > 500, f"error {worst:.0e}")

# ---------------------------------------------------------------- B
print("\nB. The entropy of a side")
A0, edge = 5.0, 1.5
area = lambda x, t: A0 + x * x + t * t                                                             # Gemini's throat that grows without end


def value(steepness, stop=None):
    """Smallest cut in one snapshot t(x) through the edge (x = edge, t = 0). Enclosing cuts lie at x <= edge. `stop`: ends too early."""
    x = np.linspace(-60, edge, 40001)
    if stop is not None:
        x = x[x >= stop]
    t = steepness * (edge - x)
    return area(x, t).min()


values = [value(k) for k in np.linspace(-0.999, 0.999, 81)]
check("the largest value over all snapshots always exists: the edge itself encloses the side, so no value exceeds its area", max(values) <= area(edge, 0) + 1e-9 and min(values) >= A0, f"between {min(values):.2f} and {max(values):.2f}, edge {area(edge, 0):.2f}")
check("without a fixed edge it would grow without limit, as Gemini found", min(area(x, 20.0) for x in np.linspace(-60, 60, 1001)) > 400)
check("but the snapshot must be complete", value(0, stop=1.0) > value(0) + 0.5)


def smallest_cut(size, closed, viewpoint=False, wall=False):
    """Smallest cut around the left half of a grid that is closed in y, and closed or open in x."""
    n = size * size
    node = lambda x, y: (x % size) * size + y % size
    rows, cols, caps = [], [], []

    def link(a, b, c):
        rows.extend((a, b)), cols.extend((b, a)), caps.extend((c, c))
    for x in range(size):
        for y in range(size):
            link(node(x, y), node(x, y + 1), 1)
            if closed or x + 1 < size:
                link(node(x, y), node(x + 1, y), 1)
            if x < size // 2:
                link(n, node(x, y), 1000)
            if not closed and x == size - 1:
                link(node(x, y), n + 1, 1000)                                                       # far away: the other side goes on for ever
            if viewpoint and abs(x - 3 * size // 4) < 1 and (wall or y in (0, 1)):
                link(node(x, y), n + 1, 1000)
    g = csr_matrix((np.array(caps, dtype=np.int32), (rows, cols)), shape=(n + 2, n + 2))
    return maximum_flow(g, n, n + 1).flow_value


table = {size: (smallest_cut(size, False), smallest_cut(size, True), smallest_cut(size, True, True)) for size in (12, 24)}
check("open world: the smallest cut around a half is the flat cut", all(t[0] == size for size, t in table.items()), ", ".join(f"{t[0]} of {size}" for size, t in table.items()))
check("closed world: it is no cut at all, so the full entropy of EVERY side is zero", all(t[1] == 0 for t in table.values()))
check("with a viewpoint left outside, it is the cut around the viewpoint, however large the world is", table[12][2] == table[24][2] == 6, f"{table[24][2]}")

check("a viewpoint as wide as the world brings the flat cuts back, two of them", smallest_cut(12, True, True, True) == 24)

# ---------------------------------------------------------------- C
print("\nC. Thomas's factor in a storage ring")


def precession(anomaly, gamma, thomas):
    """Turning rate of the spin against the velocity, in units eB/m. Magnet in the rest frame, minus Thomas, minus the orbit."""
    return (1 + anomaly) - 2 * thomas * (gamma - 1) / gamma - 1 / gamma


a_mu, gamma = 1.16592e-3, 29.3
check("with the factor 1/2 the rate is the anomaly itself, at any speed", max(abs(precession(a_mu, g, 0.5) - a_mu) for g in (1.0, 1.7, 29.3, 1e4)) < 1e-12)
measured, spread = 116592071.5e-11, 14.5e-11
limits = {}
for name, theory, error in (("2025", 116592033e-11, 62e-11), ("2020", 116591810e-11, 43e-11)):
    limits[name] = (abs(measured - theory) + 2 * math.hypot(spread, error)) / (2 * (gamma - 1) / gamma)
check("so muons at 0.9994 of light speed fix the factor to better than 1 part in 10^8, with either theoretical value", all(1e-10 < 2 * v < 1e-8 for v in limits.values()), ", ".join(f"{k}: {2 * v:.0e}" for k, v in limits.items()))
f_other = lambda P: 0.7 / (1 + P * P)
factor = lambda P: f_other(P) * (math.sqrt(1 + P * P) + 1) / 2
P_mu = math.sqrt(gamma**2 - 1)
check("the counterexample of turn 63 has the factor 0.70 only for slow particles", abs(factor(1e-4) - 0.7) < 1e-6 and factor(P_mu) < 0.05, f"{factor(P_mu):.3f} at this speed")

# ---------------------------------------------------------------- D
print("\nD. Bookkeeping")
premises = {"Q": "quantum theory", "L0": "Law 0", "N": "no loss without a carrier", "C1": "price of area, for a viewpoint", "C2": "full entropy", "V1": "smooth spacetime, exact light cone",
            "V2": "cuts sharp up to eps", "V3": "independent sides", "S": "one scale for charges"}
conditions = {"weak": "weak gravity", "room": "unlimited room", "mix": "everything can collide, horizons settle", "vac": "one neutral vacuum", "part": "sharp mass, no long-range field",
              "scat": "outgoing particles describe everything", "closed": "closed world", "fair": "unbiased emission"}
grade = ["Agda", "theorem", "paper", "estimate", "sketch"]
steps = {  # number: (what, needs, status)
    1: ("change without loss is quantum evolution", ["Q", "N"], "theorem"),
    2: ("a sealed box cannot collapse for ever", ["L0", "N"], "Agda"),
    3: ("records agree", ["L0", "Q"], "Agda"),
    4: ("exactly one time", ["L0", "V1"], "Agda"),
    5: ("the generator behind a cut grows linearly with distance", ["Q", "C1", "V1", "V2", "weak"], "paper"),
    6: ("the vacuum gives no work", [5, "mix"], "paper"),
    7: ("Einstein's equation, G = 1/(4 hbar eta)", [5], "paper"),
    8: ("one top speed, E^2 = m^2 + p^2", [6, "V1", "V2", "room"], "paper"),
    9: ("antimatter with equal mass", [8, "V3", "vac", "part"], "theorem"),
    10: ("tilted cuts fit together, for one particle", [8, "C1", "N", "vac", "part"], "paper"),
    11: ("full symmetry of relativity, any number of particles", [10, "V3", "scat"], "sketch"),
    12: ("at least three space dimensions", [7, 8], "estimate"),
    13: ("Pauli principle", [9, 11, 12], "theorem"),
    14: ("not four space dimensions", ["L0", "S"], "estimate"),
    15: ("dark energy never below w = -1", [6, 7], "paper"),
    16: ("no extra noise, no equal steps of area", ["C1", 8], "paper"),
    17: ("neutral means exactly neutral", ["C1", "C2", "fair"], "estimate"),
    18: ("old black holes postpone facts, they do not undo them", ["N", "C2", "V3"], "paper"),
    19: ("in a closed world facts exist only for a viewpoint", ["L0", "C2", "closed"], "Agda"),
}


def roots(k, seen=()):
    """Premises and conditions a step rests on. Raises an error if a step rests on itself."""
    if k in seen:
        raise ValueError(f"circular: {seen + (k,)}")
    if k not in steps:
        return {k}
    return set().union(*(roots(x, seen + (k,)) for x in steps[k][1]))


def weakest(k):
    return max([grade.index(steps[k][2])] + [weakest(x) for x in steps[k][1] if x in steps])


rest = {k: roots(k) for k in steps}
check("no step rests on itself, and every step ends in premises or listed conditions", all(r <= set(premises) | set(conditions) for r in rest.values()))
check("every premise and every condition is used", set().union(*rest.values()) == set(premises) | set(conditions))
for k, (what, needs, status) in steps.items():
    print(f"      {k:2d}. {what:58s} {status:9s} weakest link: {grade[weakest(k)]:9s} rests on {', '.join(x for x in [*premises, *conditions] if x in rest[k])}")
falls = {x: [k for k in steps if x in rest[k]] for x in premises}
for x, ks in falls.items():
    print(f"      without {x:2s}: {len(ks):2d} of {len(steps)} fall: {', '.join(map(str, ks))}")
check("the price of area carries the most", max(falls, key=lambda x: len(falls[x])) in ("C1", "Q") and len(falls["C1"]) >= 11, f"{len(falls['C1'])} of {len(steps)}")
check("the full entropy rule is needed for three results only, none of them about gravity or relativity", falls["C2"] == [17, 18, 19])
check("relativity's full symmetry and the Pauli principle now hang on a sketch", [k for k in steps if grade[weakest(k)] == "sketch"] == [11, 13])

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
