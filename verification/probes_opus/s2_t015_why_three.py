"""Sprint 2, turn 15. Why does space have three dimensions?

Two routes are tested.
  Matching   The smallest thing is one yes or no. No turn of the viewpoint is
             without effect on it, and no clear state of it is preferred.
  Facing     Something elementary can face one way, and nothing more.

A thing is elementary if turning it leads from any of its states to all the
others (an irreducible representation of the rotations).
A pointer is a clear state that is left alone by every turn about a direction,
and that differs from the state facing the opposite way.

Run:  python -B -X utf8 -W error s2_t015_why_three.py [seed]
"""
import sys
from itertools import combinations

import numpy as np
from scipy.linalg import expm

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 15
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def null(M, tol=1e-9):
    """Vectors that M sends to zero, as columns."""
    _, s, vh = np.linalg.svd(M, full_matrices=True)
    rank = int((s > tol).sum())
    return vh[rank:].conj().T


# A thing in d dimensions is a dictionary: plane (i, j) -> generator of the turn in it.
def planes(d):
    return list(combinations(range(d), 2))


def vector(d):
    out = {}
    for i, j in planes(d):
        a = np.zeros((d, d), complex)
        a[i, j], a[j, i] = -1, 1
        out[i, j] = a
    return out


def gammas(d):
    X, Y, Z = np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])
    k, out = d // 2, []
    for i in range(k):
        for P in (X, Y):
            g = np.eye(1)
            for q in range(k):
                g = np.kron(g, Z if q < i else P if q == i else np.eye(2))
            out.append(g.astype(complex))
    if d % 2:
        g = np.eye(1)
        for _ in range(k):
            g = np.kron(g, Z)
        out.append(g.astype(complex))
    return out


def spinor(d):
    g = gammas(d)
    return {(i, j): -g[i] @ g[j] / 2 for i, j in planes(d)}


def restrict(thing, V):
    return {p: V.conj().T @ a @ V for p, a in thing.items()}


def chiral(d, sign):
    g, c = gammas(d), np.eye(2 ** (d // 2), dtype=complex)
    for x in g:
        c = c @ x
    c = c / np.sqrt(complex((c @ c)[0, 0]))
    return restrict(spinor(d), null(c - sign * np.eye(len(c))))


def tensor(a, b):
    m, n = len(next(iter(a.values()))), len(next(iter(b.values())))
    return {p: np.kron(a[p], np.eye(n)) + np.kron(np.eye(m), b[p]) for p in a}


def casimir(thing):
    return -sum(a @ a for a in thing.values())


def top_part(thing):
    """The part of a product with the largest total turning."""
    w, V = np.linalg.eigh(casimir(thing))
    return restrict(thing, V[:, w > w[-1] - 1e-6])


def forms(d):
    """Oriented planes: the antisymmetric part of vector x vector."""
    P = []
    for i, j in planes(d):
        v = np.zeros(d * d, complex)
        v[i * d + j], v[j * d + i] = 1 / np.sqrt(2), -1 / np.sqrt(2)
        P.append(v)
    return restrict(tensor(vector(d), vector(d)), np.array(P).T)


def pair(j1, j2):
    """Things in four dimensions: two independent spins."""
    A, B = spin(j1), spin(j2)
    m, n = len(A[0]), len(B[0])
    L, R = [np.kron(a, np.eye(n)) for a in A], [np.kron(np.eye(m), b) for b in B]
    J, K = [a + b for a, b in zip(L, R)], [a - b for a, b in zip(L, R)]
    # direction 0 is singled out: J turns the three others, K mixes them with it
    return {(2, 3): -1j * J[0], (1, 3): 1j * J[1], (1, 2): -1j * J[2],
            (0, 1): -1j * K[0], (0, 2): -1j * K[1], (0, 3): -1j * K[2]}


def spin(j):
    m = np.arange(j, -j - 0.5, -1)
    up = np.diag(np.sqrt(j * (j + 1) - m[1:] * (m[1:] + 1)), 1).astype(complex)
    return [(up + up.T) / 2, (up - up.T) / 2j, np.diag(m).astype(complex)]


def three(j):
    x, y, z = spin(j)
    return {(1, 2): -1j * x, (0, 2): 1j * y, (0, 1): -1j * z}        # turns about 0 are plane (1, 2)


def fits(thing, d):
    """Does it obey the rules for turns in d dimensions?"""
    V, worst = vector(d), 0
    for p, q in combinations(planes(d), 2):
        want = V[p] @ V[q] - V[q] @ V[p]
        got = thing[p] @ thing[q] - thing[q] @ thing[p]
        worst = max(worst, abs(got - sum(want[j, i] * thing[i, j] for i, j in planes(d))).max())
    return worst


def commutant(thing):
    """How many independent quantities are the same for all viewpoints."""
    gens = list(thing.values())
    n = len(gens[0])
    M = np.vstack([np.kron(a, np.eye(n)) - np.kron(np.eye(n), a.T) for a in gens])
    return n * n - np.linalg.matrix_rank(M.conj().T @ M, tol=1e-8, hermitian=True)


def pointers(thing, d):
    """Clear states left alone by all turns about direction 0, and whether they differ from the opposite one."""
    about = [thing[p] for p in planes(d) if 0 not in p]
    n = len(thing[0, 1])
    flip = expm(np.pi * thing[0, 1])
    if d == 3:                                                      # turns about 0 commute: eigenstates
        w, V = np.linalg.eigh(1j * about[0])
        states = [V[:, k] for k in range(n)]
    elif d == 2:                                                    # no turns about 0 at all
        states = [v / np.linalg.norm(v) for v in rng.normal(size=(5, n)) + 1j * rng.normal(size=(5, n))]
    else:                                                           # such turns have no signs or phases
        V = null(np.vstack(about))
        states = [V[:, k] for k in range(V.shape[1])]
    return len(states), sum(abs(s.conj() @ flip @ s) < 1 - 1e-9 for s in states)


print("--- 1. Counting")
match = [(n, d) for n in range(1, 60) for d in range(1, 120)
         if 2 * (n - 1) == d - 1 and n == 1 + (-1) ** (d - 1)]
check("Directions and clear states have the same dimension and the same Euler number only for two levels and three dimensions",
      match == [(2, 3)], f"{match}")
other, twin = [], []
for n in (2, 3, 4, 5):
    psi = rng.normal(size=(1, n)) + 1j * rng.normal(size=(1, n))
    other.append(null(psi.conj()).shape[1])
check("A direction has one opposite. A clear state has one opposite only if there are two levels", other == [1, 2, 3, 4],
      f"independent opposites for 2, 3, 4, 5 levels: {other}")


def reach(thing):
    """Dimension of the set of clear states that small turns lead to from a random one."""
    n = len(next(iter(thing.values())))
    psi = rng.normal(size=n) + 1j * rng.normal(size=n)
    psi /= np.linalg.norm(psi)
    moves = [a @ psi - np.vdot(psi, a @ psi) * psi for a in thing.values()]
    return int(np.linalg.matrix_rank(np.array([np.r_[m.real, m.imag] for m in moves]), tol=1e-9))


def idle(thing):
    """How many independent turns do nothing to it."""
    M = np.array([np.r_[a.real.ravel(), a.imag.ravel()] for a in thing.values()])
    return len(M) - int(np.linalg.matrix_rank(M, tol=1e-9))


print("--- 2. Can something elementary point?")
things = {2: [("turning number 1", {(0, 1): np.array([[-1j]])}), ("turning number 1/2", {(0, 1): np.array([[-.5j]])})],
          3: [(f"spin {j}", three(j)) for j in (.5, 1, 1.5, 2, 2.5)],
          4: [(f"spins {a}, {b}", pair(a, b)) for a in (0, .5, 1, 1.5) for b in (0, .5, 1, 1.5) if a + b > 0]}
for d in (5, 6, 7):
    s = [("spinor", spinor(d))] if d % 2 else [("left spinor", chiral(d, 1)), ("right spinor", chiral(d, -1))]
    things[d] = s + [("vector", vector(d)), ("planes", forms(d)), ("two-fold", top_part(tensor(vector(d), vector(d))))]
    if d < 7:
        things[d].append(("spinor x vector", top_part(tensor(s[0][1], vector(d)))))
bad = max(fits(t, d) for d, l in things.items() if d > 2 for _, t in l)
single = {commutant(t) for d, l in things.items() for _, t in l if len(next(iter(t.values()))) <= 27}
total = sum(map(len, things.values()))
check("All things tested obey the rules for turns, and are elementary", bad < 1e-9 and single == {1}, f"{total} things in 2 to 7 dimensions")
found = {d: [pointers(t, d) for _, t in l] for d, l in things.items()}
arrows = {d: sum(b for _, b in l) for d, l in found.items()}
check("Pointers exist in three dimensions only", all((v > 0) == (d == 3) for d, v in arrows.items()),
      ", ".join(f"d={d}: {v}" for d, v in arrows.items()))
check("In three dimensions every elementary thing with spin can point", all(b >= 1 for _, b in found[3]))
axes = sum(a for d in (4, 5, 6, 7) for a, _ in found[d])
check("In four and more some things are alike all around an axis, but then both ends of it look the same", axes >= 7, f"{axes} such states")


def asymmetry(thing, d, psi):
    """0 if psi is left alone by all turns about some direction (tried by search)."""
    best = np.inf
    L = np.array([[np.vdot(psi, 1j * thing[p] @ psi).real] for p in ((1, 2), (0, 2), (0, 1))]).ravel() * [1, -1, 1]
    n = L / np.linalg.norm(L)
    J = 1j * (n[0] * thing[1, 2] - n[1] * thing[0, 2] + n[2] * thing[0, 1])
    return min(best, np.linalg.norm(J @ psi - np.vdot(psi, J @ psi) * psi))


rest = {}
for j in (.5, 1, 1.5):
    T, vals = three(j), []
    for _ in range(40):
        psi = rng.normal(size=int(2 * j + 1)) + 1j * rng.normal(size=int(2 * j + 1))
        vals.append(asymmetry(T, 3, psi / np.linalg.norm(psi)))
    rest[j] = (min(vals), max(vals))
check("Only for the smallest spin is 'which way' all there is: every clear state is a pointer",
      rest[.5][1] < 1e-12 and rest[1][0] > 1e-3 and rest[1.5][0] > 1e-3, "larger spins have clear states that face no single way")

print("--- 3. Matching turns with clear states")
full = {}
for d, l in things.items():
    for name, t in l:
        n = len(next(iter(t.values())))
        if n > 1 and reach(t) == 2 * (n - 1):
            full.setdefault(d, []).append((n, idle(t)))
check("Turns lead from any clear state to any other only for these smallest things",
      full == {3: [(2, 0)], 4: [(2, 3), (2, 3)], 5: [(4, 0)], 6: [(4, 0), (4, 0)]},
      "levels, idle turns: " + "; ".join(f"d={d}: {v[0]}" for d, v in full.items()))
check("With two levels and no idle turn only three dimensions are left",
      [d for d, v in full.items() if (2, 0) in v] == [3])
half = {(0, 1): np.diag([-.5j, .5j])}
check("In two dimensions two levels do not match: the turn never leads from the pole to the equator", reach(half) == 1 and idle(half) == 0)

x, y, z = spin(.5)
swap = sum(np.kron(a, a) for a in (x, y, z))
both = tensor(three(.5), three(.5))
check("Two smallest things have only one way to act on each other that prefers nothing, the exchange",
      commutant(both) == 2 and max(np.linalg.norm(a @ swap - swap @ a) for a in both.values()) < 1e-12)
miss = []
axis = rng.normal(size=3)
axis /= np.linalg.norm(axis)
start = rng.normal(size=2) + 1j * rng.normal(size=2)
start /= np.linalg.norm(start)
for j in (2, 8, 32):
    J = spin(j)
    along = np.linalg.eigh(sum(c * a for c, a in zip(axis, J)))[1][:, -1]
    H = sum(np.kron(a, b) for a, b in zip((x, y, z), J)) / j
    out = (expm(-2j * H) @ np.kron(start, along)).reshape(2, -1)
    rho = out @ out.conj().T
    turned = expm(-2j * sum(c * a for c, a in zip(axis, (x, y, z)))) @ start
    miss.append(1 - np.vdot(turned, rho @ turned).real)
check("Many alike things facing one way turn another about that way: like acts on like, and the many are a direction",
      miss[0] > 3 * miss[1] > 9 * miss[2] and miss[2] < .03, "missing " + ", ".join(f"{m:.3f}" for m in miss) + " for 4, 16 and 64 of them")

print("--- 4. The same without quantum theory: directions as a room of states")
area = []
for d in range(2, 8):
    k = d - 1
    if k == 1:
        area.append(0)
        continue
    rows = []
    for J in vector(k).values():
        J = J.real
        rows.append(np.kron(J, np.eye(k)) + np.kron(np.eye(k), J))
    sw = np.zeros((k * k, k * k))
    for i in range(k):
        for j in range(k):
            sw[i * k + j, j * k + i] = 1
    area.append(null(np.vstack(rows + [sw + np.eye(k * k)])).shape[1])
check("A sphere of directions has an oriented area that turns leave alone only in three dimensions", area == [0, 1, 0, 0, 0, 0],
      f"d = 2 to 7: {area}")

print("--- 5. Ways around it, and what they cost")
levels, lasts = {}, {}
for d in (4, 5, 6, 7):
    both = {p: np.pad(a, ((1, 0), (1, 0))) for p, a in vector(d).items()}       # one level that does not turn, and a vector
    up = np.zeros(d + 1, complex)
    up[0] = up[1] = np.sqrt(.5)
    still = max(np.linalg.norm(both[p] @ up) for p in planes(d) if 0 not in p)
    down = expm(np.pi * both[0, 1]) @ up
    H = np.diag([1.0] + [0] * d)
    later = expm(-1j * np.pi * H) @ up
    levels[d] = (still < 1e-12 and abs(np.vdot(up, down)) < 1e-12)
    lasts[d] = abs(np.vdot(down, later))
check("Two different kinds put together can point in any dimension, with d + 1 levels", all(levels.values()))
check("But it does not last: unless both kinds have exactly the same energy, it turns over by itself", min(lasts.values()) > 1 - 1e-9)
g = gammas(5)
P = (np.eye(4) + g[0]) / 2
about = [spinor(5)[p] for p in planes(5) if 0 not in p]
sharp = max(np.linalg.norm(a @ P - P @ a) for a in about)
psi = P @ (rng.normal(size=4) + 1j * rng.normal(size=4))
psi /= np.linalg.norm(psi)
more = max(np.linalg.norm(a @ psi - np.vdot(psi, a @ psi) * psi) for a in about)
check("In five dimensions an elementary thing can answer 'this way or that way', but one more yes or no stays open",
      sharp < 1e-12 and round(np.trace(P).real) == 2 and more > 0.1, "each answer leaves two levels, and any clear state picks out more than the direction")
L4 = pair(.5, 0)
about = [L4[p] for p in planes(4) if 0 not in p]
check("In four dimensions two levels do turn, but nothing about them points", null(np.vstack(about)).shape[1] == 0 and commutant(L4) == 1)

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
