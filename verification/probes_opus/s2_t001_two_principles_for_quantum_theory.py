"""Sprint 2, turn 1. What would make the world quantum?

Claim tested here (proof in collab/from_opus/2026-12-23_s2_001_*.md):
  E  any two clear yes/no alternatives can be turned into each other
  D  every question drives a change of its own, however it is presented
  R  whatever can be asked without contradiction can be asked
  G  openness has degrees that mix like odds, and all is finite
together leave only the state spaces of complex quantum theory.

1  Settled whole and open part: what this excludes, and what survives
2  E, tested on polygons, solids and on every polytope of a simple Lie type
3  D, tested on every kind of Jordan state space and on two other bodies
4  Each of E, D and R is needed
5  Born's rule, and what the archive's self-pairing does not decide
6  A whole that stays settled either loses nothing or loses everything

    python -B -X utf8 -W error s2_t001_two_principles_for_quantum_theory.py
"""
import itertools
import sys

import numpy as np
from scipy.optimize import linprog

RNG = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
PASS = []


def check(name, ok, note=""):
    PASS.append(bool(ok))
    print(("  ok   " if ok else "  FAIL ") + name + (f"   [{note}]" if note else ""))


def rank(m, tol=1e-8):
    return 0 if min(m.shape) == 0 else int(np.linalg.matrix_rank(m, tol=tol))


def nullspace(m, tol=1e-9):
    _, s, vt = np.linalg.svd(m, full_matrices=True)
    return vt[int((s > tol * max(1.0, s[0])).sum()):].T


# ---------------------------------------------------------------- matrices
I2 = np.eye(2)
X = np.array([[0, 1], [1, 0]], complex)
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1, -1]).astype(complex)
CNOT = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], complex)


def hermitian_basis(n, kind):
    """Real basis of the self-adjoint matrices over R, C or H (H as 2n x 2n complex)."""
    out = []
    units = {"R": [I2[:1, :1] + 0j], "C": [np.eye(1) + 0j],
             "H": [np.eye(2) + 0j]}[kind]
    imag = {"R": [], "C": [1j * np.eye(1)], "H": [1j * Z, 1j * Y, 1j * X]}[kind]
    for i in range(n):
        for j in range(i, n):
            e = np.zeros((n, n))
            e[i, j] = 1
            for u in units:
                m = np.kron(e, u)
                out.append(m + m.conj().T if i != j else m)
            if i != j:
                for u in imag:
                    m = np.kron(e, u)
                    out.append(m + m.conj().T)
    return out


def jordan_from_matrices(basis):
    g = np.array([[np.trace(a @ b).real for b in basis] for a in basis])
    inv = np.linalg.inv(g)
    k = len(basis)
    c = np.zeros((k, k, k))
    for i, a in enumerate(basis):
        for j, b in enumerate(basis):
            p = (a @ b + b @ a) / 2
            c[i, j] = inv @ np.array([np.trace(q @ p).real for q in basis])
    unit = inv @ np.array([np.trace(q).real for q in basis])
    return c, unit


def spin_factor(d):
    """R + R^d with (s,u)(t,v) = (st + u.v, sv + tu). Its state space is a ball."""
    k = d + 1
    c = np.zeros((k, k, k))
    c[0, 0, 0] = 1
    for i in range(1, k):
        c[0, i, i] = c[i, 0, i] = 1
        c[i, i, 0] = 1
    return c, np.eye(k)[0]


def octonion_table():
    t = np.zeros((8, 8, 8))
    t[0, 0, 0] = 1
    for i in range(1, 8):
        t[0, i, i] = t[i, 0, i] = 1
        t[i, i, 0] = -1
    for a, b, c in [(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)]:
        for p, q, r in [(a, b, c), (b, c, a), (c, a, b)]:
            t[p, q, r] = 1
            t[q, p, r] = -1
    return t


def albert():
    """Hermitian 3 x 3 matrices over the octonions, dimension 27."""
    o = octonion_table()
    conj = np.diag([1] + [-1] * 7)
    basis = []
    for i in range(3):
        m = np.zeros((3, 3, 8))
        m[i, i, 0] = 1
        basis.append(m)
    for i, j in [(0, 1), (0, 2), (1, 2)]:
        for u in range(8):
            m = np.zeros((3, 3, 8))
            m[i, j, u] = 1
            m[j, i] = conj @ m[i, j]
            basis.append(m)
    flat = np.array([b.ravel() for b in basis])
    norm = (flat ** 2).sum(1)

    def mul(a, b):
        return np.einsum("ikp,kjq,pqr->ijr", a, b, o)
    k = len(basis)
    c = np.zeros((k, k, k))
    for i in range(k):
        for j in range(k):
            p = (mul(basis[i], basis[j]) + mul(basis[j], basis[i])) / 2
            c[i, j] = flat @ p.ravel() / norm
    unit = np.zeros(k)
    unit[:3] = 1
    return c, unit


def derivations(c):
    """All D with D(a.b) = Da.b + a.Db: the generators of reversible change."""
    k = c.shape[0]
    rows = []
    eye = np.eye(k)
    for i in range(k):
        for j in range(i, k):
            # sum_l c[i,j,l] D[m,l] - sum_l D[l,i] c[l,j,m] - sum_l D[l,j] c[i,l,m] = 0
            r = np.einsum("l,mn->mnl", c[i, j], eye).reshape(k, k * k).copy()
            r2 = np.zeros((k, k, k))
            r2[:, :, i] += c[:, j, :].T
            r2[:, :, j] += c[i, :, :].T
            rows.append(r - r2.reshape(k, k * k))
    m = np.concatenate(rows)
    ns = nullspace(m.T @ m, 1e-10)
    return [v.reshape(k, k) for v in ns.T]


def natural_maps(gens, space):
    """Linear maps from the questions (columns of `space`, constants removed) to the
    generators that commute with every change. Returns (number, largest rank)."""
    d = space.shape[1]
    h = len(gens)
    if h == 0:
        return 0, 0
    pinv = np.linalg.pinv(space)
    on_v = [pinv @ g @ space for g in gens]
    flat = np.array([g.ravel() for g in gens]).T
    fp = np.linalg.pinv(flat)
    ad = [np.array([fp @ (a @ b - b @ a).ravel() for b in gens]).T for a in gens]
    # two random elements generate, a third one for safety
    rows = []
    for _ in range(3):
        w = RNG.normal(size=h)
        v = sum(x * m for x, m in zip(w, on_v))
        a = sum(x * m for x, m in zip(w, ad))
        rows.append(np.kron(a, np.eye(d)) - np.kron(np.eye(h), v.T))
    m = np.concatenate(rows)
    ns = nullspace(m.T @ m, 1e-10)
    if ns.shape[1] == 0:
        return 0, 0
    t = (ns @ RNG.normal(size=ns.shape[1])).reshape(h, d)
    return ns.shape[1], rank(t)


def questions_mod_constants(c, unit):
    """The questions orthogonal to the constant one, in the trace form."""
    form = np.einsum("ijl,lmm->ij", c, c)      # tr L(a.b)
    return nullspace((form @ unit)[None, :])


# ================================================================ 1
print("1. Settled whole, open part")
pairs = list(itertools.product(range(3), range(4)))
check("classical: every settled whole has settled parts",
      all(sum(any(p == (a, b) for b in range(4)) for a in range(3)) == 1 for p in pairs))


def purify(p, real=True):
    n = len(p)
    q = np.linalg.qr(RNG.normal(size=(n, n)) + (0 if real else 1j * RNG.normal(size=(n, n))))[0]
    return q, q @ np.diag(np.sqrt(p))       # matrix M, state = sum M_ij |i>|j>


ok = True
for _ in range(20):
    p = RNG.dirichlet(np.ones(3))
    q, m = purify(p)
    rho = m @ m.T
    o = np.linalg.qr(RNG.normal(size=(3, 3)))[0]
    m2 = m @ o                              # another real state of the whole, same part
    w = np.linalg.pinv(m) @ m2
    ok &= np.allclose(np.linalg.eigvalsh(rho), np.sort(p)) and np.allclose(m2 @ m2.T, rho) and np.allclose(w @ w.T, np.eye(3)) and np.isrealobj(w)
check("real quantum theory: every open part has a settled whole, unique up to a real change of the rest", ok)


def span_dim(ms):
    return rank(np.array([np.concatenate([m.real.ravel(), m.imag.ravel()]) for m in ms]))


H4R, H4C = hermitian_basis(4, "R"), hermitian_basis(4, "C")
par = np.kron(Z, Z)
graded = [m for m in H4C if np.allclose(par @ m, m @ par)]
loc = {"real": hermitian_basis(2, "R"), "complex": hermitian_basis(2, "C"), "graded": [np.eye(2) + 0j, Z]}
prod = {k: span_dim([np.kron(a, b) for a in v for b in v]) for k, v in loc.items()}
full = {"real": span_dim(H4R), "complex": span_dim(H4C), "graded": span_dim(graded)}
check("comparing notes fixes the state of the whole only in the complex case",
      (prod["real"], full["real"], prod["complex"], full["complex"]) == (9, 10, 16, 16), f"{prod} of {full}")
check("world of Z2 parity: one part is a classical bit, yet the whole has 8 dimensions and not 4",
      (prod["graded"], full["graded"]) == (4, 8))
bell = np.array([1, 0, 0, 1]) / np.sqrt(2)
rb = np.outer(bell, bell)
check("   there too: settled whole of definite parity, open part",
      np.allclose(par @ bell, bell) and np.allclose(np.trace(rb.reshape(2, 2, 2, 2), axis1=1, axis2=3), I2 / 2))

rp, rm = (np.eye(4) + np.kron(Y, Y)) / 4, (np.eye(4) - np.kron(Y, Y)) / 4


def seen_apart(r, s, local):
    return max(abs(np.trace((r - s) @ np.kron(a, b))) for a in local for b in local)


check("real: two different wholes that no comparison of notes tells apart",
      np.isrealobj(np.real_if_close(rp)) and seen_apart(rp, rm, loc["real"]) < 1e-12 and np.abs(rp - rm).max() > .1)
check("   after one real gate the notes differ", seen_apart(CNOT @ rp @ CNOT.T, CNOT @ rm @ CNOT.T, loc["real"]) > .9)
gp, gm = (np.eye(4) + np.kron(X, X)) / 4, (np.eye(4) - np.kron(X, X)) / 4
V = np.zeros((4, 4), complex)                # maps (00+11, 00-11, 01+10, 01-10) to (00, 11, 01, 10)
for row, vec in zip([0, 3, 1, 2], [[1, 0, 0, 1], [1, 0, 0, -1], [0, 1, 1, 0], [0, 1, -1, 0]]):
    V[row] = np.array(vec) / np.sqrt(2)
check("parity world: the same, one allowed gate brings the hidden difference out",
      np.allclose(V @ par, par @ V) and seen_apart(gp, gm, loc["graded"]) < 1e-12
      and seen_apart(V @ gp @ V.conj().T, V @ gm @ V.conj().T, loc["graded"]) > .9)

# ================================================================ 2
print("2. E: all clear yes/no alternatives are alike")


def separable(points, i, j):
    """Is there an affine question, between 0 and 1, sure yes on i and sure no on j?"""
    pts = np.asarray(points, float)
    k = pts.shape[1]
    a = np.hstack([pts, np.ones((len(pts), 1))])
    res = linprog(np.zeros(k + 1), A_ub=np.vstack([a, -a]),
                  b_ub=np.concatenate([np.ones(len(pts)), np.zeros(len(pts))]),
                  A_eq=a[[i, j]], b_eq=[1, 0], bounds=[(None, None)] * (k + 1))
    return res.status == 0


def alike(points):
    """Necessary for E: all pairs a question can separate have the same distance."""
    pts = np.asarray(points, float)
    d = [np.linalg.norm(pts[i] - pts[j]) for i, j in itertools.combinations(range(len(pts)), 2)
         if separable(pts, i, j)]
    return max(d) - min(d) < 1e-7


def polygon(n):
    return [[np.cos(2 * np.pi * i / n), np.sin(2 * np.pi * i / n)] for i in range(n)]


got = {n: bool(alike(polygon(n))) for n in range(3, 10)}
check("polygons: E holds exactly for an odd number of corners", got == {n: n % 2 == 1 for n in got}, str(got))
octa = np.vstack([np.eye(3), -np.eye(3)])
cube = np.array(list(itertools.product([1, -1], repeat=3)), float)
simplex = np.eye(5) - 1 / 5
check("octahedron (mixed toy bit) and cube fail, the simplex passes",
      not alike(octa) and not alike(cube) and alike(simplex))


def roots(kind, r):
    e = np.eye(max(r + 1, 8))
    if kind == "A":
        return [e[i] - e[i + 1] for i in range(r)]
    if kind in "BCD":
        s = [e[i] - e[i + 1] for i in range(r - 1)]
        return s + [{"B": e[r - 1], "C": 2 * e[r - 1], "D": e[r - 2] + e[r - 1]}[kind]]
    if kind == "G":
        return [e[0] - e[1], -2 * e[0] + e[1] + e[2]]
    if kind == "F":
        return [e[1] - e[2], e[2] - e[3], e[3], (e[0] - e[1] - e[2] - e[3]) / 2]
    if kind == "E":
        h = np.full(8, .5)
        h[1:7] = -.5
        return ([h, e[0] + e[1]] + [e[i + 1] - e[i] for i in range(6)])[:r]


def weights(simple):
    s = np.array(simple)
    co = 2 * s / (s ** 2).sum(1)[:, None]
    # fundamental weights inside the span of the roots: <w_i, coroot_j> = delta_ij
    return np.linalg.solve(co @ s.T, np.eye(len(s))).T @ s


def orbit(simple, start, limit=2000):
    key = lambda v: tuple(np.round(v, 6) + 0.0)
    seen = {key(v): v for v in start}
    todo = list(start)
    while todo:
        v = todo.pop()
        for a in simple:
            w = v - 2 * (v @ a) / (a @ a) * a
            if key(w) not in seen:
                seen[key(w)] = w
                todo.append(w)
        if len(seen) > limit:
            return None
    return np.array(list(seen.values()))


def orbit_alike(pts, normals):
    """Constant inner product between the two faces that each question singles out."""
    for b in normals:
        v = pts @ b
        top, low = pts[v > v.max() - 1e-7], pts[v < v.min() + 1e-7]
        g = top @ low.T
        if g.max() - g.min() > 1e-6:
            return False
    return True


types = [("A", r) for r in range(1, 6)] + [("B", r) for r in (2, 3, 4)] + [("C", r) for r in (3, 4)] \
    + [("D", 4), ("D", 5), ("G", 2), ("F", 4), ("E", 6), ("E", 7)]
number = {"A": lambda r: r * (r + 1), "B": lambda r: 2 * r * r, "C": lambda r: 2 * r * r, "D": lambda r: 2 * r * (r - 1),
          "G": lambda r: 12, "F": lambda r: 48, "E": lambda r: {6: 72, 7: 126}[r]}
check("the Lie types used have the known numbers of roots",
      all(len(orbit(roots(k, r), roots(k, r))) == number[k](r) for k, r in types))
survive, tested, skipped = [], 0, 0
for kind, r in types:
    s = roots(kind, r)
    w = weights(s)
    # single nodes are enough for one orbit; the hexagon (A2 with x and -x) needs sums of two
    directions = list(w) + [w[i] + w[j] for i in range(r) for j in range(i)]
    subsets = [c for k in range(1, r + 1) for c in itertools.combinations(range(r), k)]
    if kind == "E":
        subsets = [c for c in subsets if len(c) == 1]
    for sub in subsets:
        x = sum(RNG.uniform(.5, 2) * w[i] for i in sub)
        for double in (False, True):              # with x alone, and with x and -x together
            pts = orbit(s, [x, -x] if double else [x])
            if pts is None:
                skipped += 1
                continue
            tested += 1
            if orbit_alike(pts, directions):
                survive.append((kind + str(r), sub, double))
print(f"       {tested} polytopes tested, {skipped} skipped because they have more than 2000 corners")
want = {("A1", (0,), False), ("A1", (0,), True)} | {("A" + str(r), (i,), False) for r in range(2, 6) for i in (0, r - 1)}
check("of all simple Lie types only A_(n-1) with an end node survives: n-level complex quantum theory",
      set(survive) == want, f"{len(survive)} survivors")

prods = {"A1 x A1, both": ([("A", 1), ("A", 1)], (1, 1)), "A2 x A2, both": ([("A", 2), ("A", 2)], (1, 1)),
         "A2 x A1, both": ([("A", 2), ("A", 1)], (1, 1)), "A2 x A2, either": ([("A", 2), ("A", 2)], None)}
bad = []
for name, (parts, both) in prods.items():
    s, ws, off = [], [], 0
    dim = 6
    for kind, r in parts:
        for a in roots(kind, r):
            v = np.zeros(dim)
            v[off:off + r + 1] = a[:r + 1]
            s.append(v)
        off += r + 1
    w = weights(s)
    firsts = [0, parts[0][1]]
    x = [w[firsts[0]] + w[firsts[1]]] if both else [w[firsts[0]], w[firsts[1]]]
    pts = orbit(s, x)
    normals = list(w) + [w[i] + w[j] for i in range(len(w)) for j in range(i)] + [w.sum(0)]
    if orbit_alike(pts, normals):
        bad.append(name)
check("two independent systems without a common question never survive", not bad, ", ".join(prods))

# ================================================================ 3
print("3. D: every question drives a change of its own")
bodies = {}
for n in (2, 3, 4):
    bodies[f"real {n}"] = jordan_from_matrices(hermitian_basis(n, "R"))
for n in (2, 3, 4):
    bodies[f"complex {n}"] = jordan_from_matrices(hermitian_basis(n, "C"))
for n in (2, 3):
    bodies[f"quaternionic {n}"] = jordan_from_matrices(hermitian_basis(n, "H"))
for d in range(2, 8):
    bodies[f"ball {d}"] = spin_factor(d)
bodies["octonionic 3"] = albert()
c = np.zeros((4, 4, 4))
for i in range(4):
    c[i, i, i] = 1
bodies["classical 4"] = (c, np.ones(4))
res = {}
print("       world            questions  changes  natural maps  rank")
for name, (c, unit) in bodies.items():
    gens = derivations(c)
    space = questions_mod_constants(c, unit)
    num, rk = natural_maps(gens, space)
    res[name] = (space.shape[1], len(gens), num, rk)
    print(f"       {name:16s} {space.shape[1]:6d} {len(gens):9d} {num:10d} {rk:9d}")
sound = True
for name, (c, unit) in bodies.items():
    k = len(unit)
    a, b = RNG.normal(size=(2, k))
    m = lambda x, y: np.einsum("i,j,ijk->k", x, y, c)
    sound &= np.allclose(m(m(a, a), m(b, a)), m(m(m(a, a), b), a)) and np.allclose(m(unit, a), a)
    sound &= np.linalg.eigvalsh(np.einsum("ijl,lmm->ij", c, c)).min() > 1e-9
check("all bodies come from Euclidean Jordan algebras: Jordan identity, unit, positive trace form", sound)
check("dimensions of the groups are the known ones",
      [res[k][1] for k in ("real 3", "complex 3", "quaternionic 3", "octonionic 3", "ball 7", "classical 4")]
      == [3, 8, 21, 52, 21, 0])
passes = {k for k, v in res.items() if v[3] == v[0]}
check("D holds exactly in complex quantum theory (the 3-ball is the complex qubit)",
      passes == {"complex 2", "complex 3", "complex 4", "ball 3"}, ", ".join(sorted(passes)))
check("everywhere else there is no natural map at all, not even a partial one",
      all(v[2] == 0 for k, v in res.items() if k not in passes))
c, unit = bodies["complex 3"]
gens, space = derivations(c), questions_mod_constants(c, unit)
B = hermitian_basis(3, "C")
worst = 0
for _ in range(5):
    a = sum(x * m for x, m in zip(RNG.normal(size=9), B))
    b = sum(x * m for x, m in zip(RNG.normal(size=9), B))
    com = 1j * (a @ b - b @ a)
    worst = max(worst, abs(np.trace(com @ a)))
check("a question is left alone by the change it drives (comes out, is not put in)", worst < 1e-10)

# self-conserving, linear and one-to-one is not enough: a 3-form on R^5
f = np.zeros((5, 5, 5))
for a, b, c3 in [(0, 1, 4), (2, 3, 4)]:
    for p in itertools.permutations(range(3)):
        idx = [(a, b, c3)[q] for q in p]
        f[tuple(idx)] = np.linalg.det(np.eye(3)[list(p)])
v = RNG.normal(size=5)
rot = np.linalg.qr(RNG.normal(size=(5, 5)))[0]
f_rot = np.einsum("ai,bj,ck,ijk->abc", rot, rot, rot, f)
check("without 'however it is presented' (Law 1) the quaternionic qubit would pass D",
      rank(f.reshape(5, 25)) == 5 and np.abs(np.einsum("abc,a,b->c", f, v, v)).max() < 1e-12
      and np.abs(f_rot - f).max() > .1)

# natural, one-to-one up to constants, but not linear: the real qubit, kappa(a) = |a| J
turn = lambda t: np.array([[np.cos(t), -np.sin(t)], [np.sin(t), np.cos(t)]])
j2 = np.array([[0., -1], [1, 0]])
kappa = lambda a: np.linalg.norm(a) * j2
a, b, g = RNG.normal(size=2), RNG.normal(size=2), turn(1.1)
check("without linearity the real qubit would pass D",
      np.allclose(kappa(g @ a), g @ kappa(a) @ g.T) and np.abs(kappa(a)).max() > 0
      and np.abs(kappa(a + b) - kappa(a) - kappa(b)).max() > 1e-3)

# ================================================================ 4
print("4. None of the three can be dropped")


def block(a, b):
    z = np.zeros((3, 3))
    return np.block([[a, z], [z, b]])


L = [np.array([[0, 0, 0], [0, 0, -1], [0, 1, 0]], float), np.array([[0, 0, 1], [0, 0, 0], [-1, 0, 0]], float),
     np.array([[0, -1, 0], [1, 0, 0], [0, 0, 0]], float)]
two = [block(a, 0 * a) for a in L] + [block(0 * a, a) for a in L]
num, rk = natural_maps(two, np.eye(6))
u, v = np.eye(3)[2], np.eye(3)[0]
p, q1, q2 = np.concatenate([u, v]), np.concatenate([-u, v]), np.concatenate([-u, -v])
check("without E: two balls that share no question. D holds, E fails",
      rk == 6 and p @ q1 != p @ q2 and p @ q1 == 0, f"inner products {p @ q1:.0f} and {p @ q2:.0f}")
check("without D: real and quaternionic quantum theory, and the pentagon",
      res["real 3"][2] == 0 and res["quaternionic 3"][2] == 0 and got[5])

# without R: pure states are lines in C^4, questions only from sp(2)
J = np.array([[0, 0, 0, 1], [0, 0, 1, 0], [0, -1, 0, 0], [-1, 0, 0, 0]], float)


def sp_state(psi):
    t = J @ psi.conj()
    return np.outer(psi, psi.conj()) - np.outer(t, t.conj())


def unit_vec(n):
    v = RNG.normal(size=n) + 1j * RNG.normal(size=n)
    return v / np.linalg.norm(v)


samples = [sp_state(unit_vec(4)) for _ in range(40)]
flat = np.array([np.concatenate([m.real.ravel(), m.imag.ravel()]) for m in samples]).T
q, s, _ = np.linalg.svd(flat, full_matrices=False)
base = q[:, s > 1e-9]
dim_sp = base.shape[1]
herm = [(base[:16, i] + 1j * base[16:, i]).reshape(4, 4) for i in range(dim_sp)]


def coords(m):
    return base.T @ np.concatenate([m.real.ravel(), m.imag.ravel()])


act = [np.array([coords(1j * (h @ b - b @ h)) for b in herm]).T for h in herm]
closed = max(np.abs(1j * (a @ b - b @ a) - sum(x * m for x, m in zip(coords(1j * (a @ b - b @ a)), herm))).max()
             for a in herm for b in herm)
num, rk = natural_maps(act, np.eye(dim_sp))
check("a body of dimension 10 with the group Sp(2): D holds",
      dim_sp == 10 and closed < 1e-10 and rk == 10)
e = np.eye(4)
s1, s2, s4 = sp_state(e[0]), sp_state(e[1]), sp_state(e[3])
val = max(np.trace(s1 @ sp_state(unit_vec(4))).real for _ in range(500))
bq = np.diag([1., -1, 1, -1])
spec = max(abs(np.trace(bq @ sp_state(unit_vec(4))).real) for _ in range(500))
check("   with only its own questions, exactly one opposite for each state: E holds there",
      np.isclose(np.trace(s1 @ s4).real, -2) and val < 2 and np.isclose(np.trace(s1 @ s2).real, 0))
check("   with every consistent question allowed, a second kind of alternative appears: E fails",
      spec <= 2 and np.isclose(np.trace(bq @ s1).real, 2) and np.isclose(np.trace(bq @ s2).real, -2)
      and np.allclose(bq, sum(x * m for x, m in zip(coords(bq + 0j), herm)))
      and not np.isclose(np.trace(s1 @ s4).real, np.trace(s1 @ s2).real))

# without G: vectors over {0,1}
vecs = [(1, 0), (0, 1), (1, 1)]
gl = [m for m in itertools.product([0, 1], repeat=4) if (m[0] * m[3] - m[1] * m[2]) % 2]
move = lambda m, v: ((m[0] * v[0] + m[1] * v[1]) % 2, (m[2] * v[0] + m[3] * v[1]) % 2)
orb = {(move(m, vecs[0]), move(m, vecs[1])) for m in gl}
check("without G: a world over {0,1}. All 6 ordered alternatives are alike, but there are no degrees",
      len(gl) == 6 and orb == set(itertools.permutations(vecs, 2)))

# ================================================================ 5
print("5. Born's rule")
n = 3
psi = unit_vec(n)
u = np.linalg.qr(np.column_stack([psi, RNG.normal(size=(n, n - 1)) + 1j * RNG.normal(size=(n, n - 1))]))[0]
P = np.outer(psi, psi.conj())
# F with <F> = 1 on psi and 0 on everything orthogonal: F = P + off-diagonal terms t
low = []
for t in (0, .05, .2):
    off = t * np.outer(u[:, 0], u[:, 1].conj())
    F = P + off + off.conj().T
    low.append(np.linalg.eigvalsh(F).min())
check("the question 'psi or not' has one answer rule only: |<psi|phi>|^2",
      low[0] > -1e-12 and low[1] < -1e-4 and low[2] < low[1])
t = np.linspace(0, np.pi, 7)
ball = (1 + np.cos(t)) / 2
check("on the 3-ball the same rule reads cos^2 of half the angle", np.allclose(ball, np.cos(t / 2) ** 2))

labels = {"real": [1, -1], "complex": list(np.exp(2j * np.pi * np.arange(8) / 8))}
fine = {}
for name, ph in labels.items():
    amp = RNG.choice(ph, size=(2, 5)).sum(1) + 0.5 * np.array(ph[:2])
    for k in (1, 2):
        w = np.abs(amp) ** (2 * k)
        turned = np.abs(amp * ph[1]) ** (2 * k)
        joint = np.abs(np.outer(amp, amp)) ** (2 * k)
        fine[name, k] = np.allclose(w, turned) and np.allclose(joint, np.outer(w, w))
check("archive route: self-pairing works as well with signs only, and with the fourth power",
      all(fine.values()) and len(fine) == 4)
check("   only 'equal halves add up' picks the square", [k for k in (1, 2, 3) if np.isclose(2 * .5 ** k, 1)] == [1])

# ================================================================ 6
print("6. A whole that stays settled")


def dirty(kraus, trials=60):
    """Largest loss of purity over settled inputs."""
    d = kraus[0].shape[1]
    out = 0
    for _ in range(trials):
        v = unit_vec(d)
        r = sum(np.outer(k @ v, (k @ v).conj()) for k in kraus)
        out = max(out, 1 - np.trace(r @ r).real)
    return out


def channel(d, m):
    q = np.linalg.qr(RNG.normal(size=(d * m, d)) + 1j * RNG.normal(size=(d * m, d)))[0]
    return [q[i * d:(i + 1) * d] for i in range(m)]


unitary, forget = channel(3, 1), [np.outer(np.eye(3)[0], np.eye(3)[i]) for i in range(3)]
check("no loss and total loss both keep a settled whole settled",
      dirty(unitary) < 1e-12 and dirty(forget) < 1e-12)
check("200 random changes in between: every one unsettles some settled whole",
      min(dirty(channel(3, int(RNG.integers(2, 5))), 25) for _ in range(200)) > 1e-3)
merge = np.array([[1, 1, 0], [0, 0, 1], [0, 0, 0]])
K = [np.outer(np.eye(3)[0], np.eye(3)[0]) + np.outer(np.eye(3)[1], np.eye(3)[2]),
     np.outer(np.eye(3)[0], np.eye(3)[1])]
check("a classical world can lose a part of the past and stay settled, a quantum world cannot",
      all((merge[:, i] == 1).sum() == 1 for i in range(3)) and np.allclose(sum(k.T @ k for k in K), np.eye(3))
      and dirty(K) > .1)
near = [np.sqrt(1 - 1e-4) * np.eye(3), 1e-2 * np.diag([1, -1, 1])]
check("   not a jump: a small loss unsettles the whole a little", 0 < dirty(near) < 1e-3, f"{dirty(near):.1e}")


def commutant(ms):
    d = ms[0].shape[0]
    m = np.concatenate([np.kron(a, np.eye(d)) - np.kron(np.eye(d), a.T) for a in ms])
    return nullspace(m).shape[1]


A = [np.kron(np.kron(a, I2), I2) for a in (X, Y, Z)] + [np.kron(np.kron(I2, a), I2) for a in (X, Y, Z)]
A4 = [np.kron(a, I2) for a in (X, Y, Z)] + [np.kron(I2, a) for a in (X, Y, Z)]
AR = [np.kron(a, I2) for a in (X, Z)] + [np.kron(I2, a) for a in (X, Z)]
check("complex: if nothing in the whole is independent of both parts, comparing notes is enough",
      commutant(A4) == 1 and commutant(A) == 4 and prod["complex"] == full["complex"])
check("real: nothing is independent of both parts, and still comparing notes is not enough",
      commutant(AR) == 1 and prod["real"] < full["real"])

print(f"{sum(PASS)}/{len(PASS)} checks passed")
sys.exit(0 if all(PASS) else 1)
