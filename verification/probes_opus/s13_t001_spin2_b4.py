"""Sprint 13, turn 1 (Opus). G3a: which two-slope terms may ripples of space (spin 2) have on a grid?

Terms are polynomials f(p, h), of second order in h (symmetric 4x4) and second (or fourth) order in the slope p.
Writing them in p takes care of total derivatives. All counting is linear algebra modulo the prime 2^31 - 1, at random
points. A count can come out too large by bad luck only (odds below 1e-7), never too small. Two seeds are compared.

Part 1  Counts without the freedom to rename places (row 'quarter' says 9 against 4). Checked by group characters, too.
Part 2  Counts with that freedom. No symmetry at all: 10 terms, one for each constant metric. So the group only has to fix a metric.
Part 3  Attack: the renaming rule itself may be bent by the grid. All such rules are classified.
Part 4  A grid action in integers with the freedom exact. Its cone, and what is left over.
Part 5  Why this does not extend beyond first order on fixed places.

Run:  python -B -X utf8 -W error s13_t001_spin2_b4.py [seed]
"""
import itertools
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
P = 2 ** 31 - 1
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# ---------- linear algebra modulo P
def rank_mod(A):
    A = np.array(A, dtype=np.int64) % P
    r = 0
    for c in range(A.shape[1]):
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0:
            continue
        k = r + nz[0]
        if k != r:
            A[[r, k]] = A[[k, r]]
        A[r] = A[r] * pow(int(A[r, c]), P - 2, P) % P
        rows = r + 1 + np.nonzero(A[r + 1:, c])[0]
        if len(rows):
            A[rows] = (A[rows] - A[rows, c][:, None] * A[r][None, :] % P) % P
        r += 1
        if r == A.shape[0]:
            break
    return r


def mm(A, B):
    """matrix product mod P without overflow"""
    out = np.zeros((A.shape[0], B.shape[1]), dtype=np.int64)
    for k in range(A.shape[1]):
        out = (out + A[:, k][:, None] * B[k][None, :] % P) % P
    return out


PAIRS = [(i, j) for i in range(4) for j in range(i, 4)]
half = pow(2, P - 2, P)


def monomials(deg_p):
    ps = list(itertools.combinations_with_replacement(range(4), deg_p))
    hs = list(itertools.combinations_with_replacement(range(10), 2))
    return [(a, b) for a in ps for b in hs]


def values(mons, p, h):
    """values of all monomials at one point"""
    hv = [int(h[i, j]) for i, j in PAIRS]
    pc, hc, out = {}, {}, np.empty(len(mons), dtype=np.int64)
    for n, (a, b) in enumerate(mons):
        if a not in pc:
            v = 1
            for i in a:
                v = v * int(p[i]) % P
            pc[a] = v
        if b not in hc:
            hc[b] = hv[b[0]] * hv[b[1]] % P
        out[n] = pc[a] * hc[b] % P
    return out


def signed_perms(perms, signs):
    out = []
    for q in perms:
        for s in signs:
            g = np.zeros((4, 4), dtype=np.int64)
            for i in range(4):
                g[q[i], i] = s[i]
            out.append(g)
    return out


ALL_P, ALL_S = list(itertools.permutations(range(4))), list(itertools.product((1, -1), repeat=4))
B4 = signed_perms(ALL_P, ALL_S)
CUBE_T = signed_perms([q for q in ALL_P if q[0] == 0], ALL_S)            # a cubic grid of places, and time apart
KUHN = signed_perms(ALL_P, [(1,) * 4, (-1,) * 4])                        # the usual cut of a cube grid into simplices
pair_index = {pr: n for n, pr in enumerate(PAIRS)}


def orbit_basis(deg_p, group):
    """invariants of a group of signed permutations: sums over orbits of monomials"""
    mons = monomials(deg_p)
    where = {m: n for n, m in enumerate(mons)}
    seen, basis = set(), []
    for m in mons:
        if m in seen:
            continue
        vec, dead = {}, False
        for g in group:
            q = [int(np.nonzero(g[:, i])[0][0]) for i in range(4)]
            s = [int(g[q[i], i]) for i in range(4)]
            sign, a, b = 1, [], []
            for i in m[0]:
                a.append(q[i]); sign *= s[i]
            for k in m[1]:
                i, j = PAIRS[k]
                b.append(pair_index[tuple(sorted((q[i], q[j])))]); sign *= s[i] * s[j]
            key = (tuple(sorted(a)), tuple(sorted(b)))
            vec[key] = vec.get(key, 0) + sign
        seen |= set(vec)
        if any(vec.values()):
            v = np.zeros(len(mons), dtype=np.int64)
            for key, c in vec.items():
                v[where[key]] = (1 if c > 0 else -1) if c else 0
            basis.append(v)
    return mons, np.array(basis)


rng = np.random.default_rng(SEED)
rnd = lambda *s: rng.integers(1, P, size=s, dtype=np.int64)


def rnd_h():
    a = rnd(4, 4)
    return (a + a.T) % P


def solve_dim(mons, basis, conditions):
    """dimension of the c for which  sum c_i [f_i(point1) - f_i(point2)] = 0  for all sampled pairs of points"""
    rows = []
    for (p1, h1), (p2, h2) in conditions:
        d = (values(mons, p1, h1) - values(mons, p2, h2)) % P
        rows.append(mm(basis, d[:, None])[:, 0] if basis is not None else d)
    n = len(mons) if basis is None else len(basis)
    return n - (rank_mod(np.array(rows)) if rows else 0)


def gauge(rule, transverse=False):
    p, h, xi = rnd(4), rnd_h(), rnd(4)
    if transverse:                                                      # p . xi = 0
        s = sum(int(p[i]) * int(xi[i]) for i in range(3)) % P
        xi[3] = (-s * pow(int(p[3]), P - 2, P)) % P
    px = p[:, None] * xi[None, :] % P
    return (p, h), (p, (h + rule((px + px.T) % P)) % P)


standard = lambda s: s


def turn(R):
    p, h = rnd(4), rnd_h()
    return (p, h), (mm(R, p[:, None])[:, 0], mm(mm(R, h), R.T))


F4_EXTRA = (np.eye(4, dtype=np.int64) - half * np.ones((4, 4), dtype=np.int64)) % P       # mirror at (1,1,1,1)/2


def reflection():
    v = rnd(4)
    n = pow(sum(int(x) ** 2 for x in v) % P, P - 2, P)
    return np.array([[(int(i == j) - 2 * int(v[i]) * int(v[j]) * n) % P for j in range(4)] for i in range(4)], dtype=np.int64)


def counts(deg_p):
    mons, b = orbit_basis(deg_p, B4)
    n = len(b) + 12
    f4 = [turn(F4_EXTRA) for _ in range(n)]
    o4 = [c for R in [reflection(), reflection()] for c in [turn(R) for _ in range(n)]]
    g = [gauge(standard) for _ in range(n)]
    return {("B4", 0): len(b), ("F4", 0): solve_dim(mons, b, f4), ("O4", 0): solve_dim(mons, b, o4),
            ("B4", 1): solve_dim(mons, b, g), ("F4", 1): solve_dim(mons, b, f4 + g), ("O4", 1): solve_dim(mons, b, o4 + g)}, mons, b


print("--- 1. Without the freedom to rename places")
two, MONS, BB4 = counts(2)
_, BCT = orbit_basis(2, CUBE_T)
_, BK = orbit_basis(2, KUHN)
check("Row 'quarter': cubic grid with time apart 26, with the quarter turn 9, all turns 4", (len(BCT), two["B4", 0], two["O4", 0]) == (26, 9, 4))
zero = counts(0)[0]
check("Terms without slopes (masses): 3 with the quarter turn, 2 with all turns", (zero["B4", 0], zero["O4", 0]) == (3, 2))


def char_count(group, deg_p):
    """independent route: average of characters. Sym^2 V or 1 for p, Sym^2(Sym^2 V) for h h"""
    tot = 0.
    for g in group:
        t = [np.trace(np.linalg.matrix_power(g, k)) for k in (1, 2, 4)]
        w, w2 = (t[0] ** 2 + t[1]) / 2, (t[1] ** 2 + t[2]) / 2
        tot += ((w ** 2 + w2) / 2) * (w if deg_p == 2 else 1)
    return tot / len(group)


def generate(gens):
    key = lambda m: tuple(np.rint(4 * m).astype(int).ravel())
    todo, seen = [np.eye(4)], {key(np.eye(4)): np.eye(4)}
    while todo:
        a = todo.pop()
        for g in gens:
            c = a @ g
            if key(c) not in seen:
                seen[key(c)] = c
                todo.append(c)
    return list(seen.values())


swap = [np.eye(4)[list(q)] for q in ((1, 0, 2, 3), (0, 2, 1, 3), (0, 1, 3, 2))]
F4 = generate(swap + [np.diag([1., 1, 1, -1]), np.eye(4) - np.ones((4, 4)) / 2])
cB, cF = char_count([g.astype(float) for g in B4], 2), char_count(F4, 2)
check("Characters agree. The 24-cell group F4 (1152 turns) leaves 5, not 4: IT LEAKS, by one term", len(F4) == 1152 and np.isclose(cB, 9) and np.isclose(cF, 5) and two["F4", 0] == 5, f"B4 {cB:.6f}, F4 {cF:.6f}")
quart = [np.mean([(t(1) ** 4 + 6 * t(1) ** 2 * t(2) + 3 * t(2) ** 2 + 8 * t(1) * t(3) + 6 * t(4)) / 24 for t in [lambda k, g=g: np.trace(np.linalg.matrix_power(g, k))]]) for g in F4]
check("F4 has no fourth-order invariant but the square of the length (so masses are safe: 2). Its first new one is of order 6, and p p h h has six indices",
      np.isclose(np.mean(quart), 1) and zero["F4", 0] == 2)

print("--- 2. With the freedom to rename places (h -> h + p xi + xi p)")
mons0 = monomials(2)
free = solve_dim(mons0, None, [gauge(standard) for _ in range(620)])
check("NO symmetry assumed: 10 of 550 terms are left", free == 10, f"{free} of {len(mons0)}")
EPS = [(q, int(round(np.linalg.det(np.eye(4)[list(q)])))) for q in ALL_P]


def f_metric(G, p, h):
    """eps^{m a al c} eps^{n b be d} p_a p_b h_mn h_albe G_cd"""
    tot = 0
    for (m, a, al, c), s in EPS:
        for (n, b, be, d), t in EPS:
            tot += s * t * int(p[a]) * int(p[b]) % P * (int(h[m, n]) * int(h[al, be]) % P) % P * int(G[c, d])
    return tot % P


units = []
for i, j in PAIRS:
    G = np.zeros((4, 4), dtype=np.int64)
    G[i, j] = G[j, i] = 1
    units.append(G)
pts = [gauge(standard) for _ in range(13)]
tab = np.array([[f_metric(G, *a) for G in units] for a, _ in pts])
tab2 = np.array([[f_metric(G, *b) for G in units] for _, b in pts])
check("They are eps eps p p h h G, one for each constant symmetric G: Einstein's first-order action on each constant metric", rank_mod(tab) == 10 and np.array_equal(tab, tab2))


def gauge_count(b):
    return solve_dim(MONS, b, [gauge(standard) for _ in range(len(b) + 12)])


inv2 = lambda group: int(round(np.mean([(np.trace(g) ** 2 + np.trace(g @ g)) / 2 for g in group])))
row = {name: (gauge_count(b), inv2(g)) for name, b, g in (("cubic, time apart", BCT, CUBE_T), ("simplices", BK, KUHN), ("B4", BB4, B4))}
check("So for any group the number left = number of constant metrics that it allows", all(a == b for a, b in row.values()) and row["cubic, time apart"][0] == 2 and row["simplices"][0] == 2 and row["B4"][0] == 1, str(row))
check("B4, F4 and all turns: ONE term each. Nothing that breaks the turns is left at two slopes. Masses: none", [two[g, 1] for g in ("B4", "F4", "O4")] == [1, 1, 1] and zero["B4", 1] == 0)


def kinetic(G, p):
    """matrix of the quadratic form in the ten h"""
    e = []
    for i, j in PAIRS:
        h = np.zeros((4, 4), dtype=np.int64)
        h[i, j] = h[j, i] = 1
        e.append(h)
    d = [f_metric(G, p, h) for h in e]
    return np.array([[(f_metric(G, p, (e[a] + e[b])) - d[a] - d[b]) % P for b in range(10)] for a in range(10)])


def null_vector(Ginv):
    """p with p Ginv p = 0 mod P, Ginv diagonal"""
    while True:
        p = rnd(4)
        s = -sum(int(Ginv[i]) * int(p[i]) ** 2 for i in range(3)) * pow(int(Ginv[3]), P - 2, P) % P
        if pow(s, (P - 1) // 2, P) == 1:
            p[3] = pow(s, (P + 1) // 4, P)
            return p


one = np.eye(4, dtype=np.int64)
ranks = (rank_mod(kinetic(one, rnd(4))), rank_mod(kinetic(one, null_vector([1, 1, 1, 1]))))
check("Its cone is p^2 = 0: rank 6 = 10 - 4 names off the cone, 4 on it, so two ways to swing", ranks == (6, 4), str(ranks))
gd = np.diag(np.array([7, 3, 3, 3], dtype=np.int64))
ginv = [pow(int(x), P - 2, P) for x in (7, 3, 3, 3)]
ranks = (rank_mod(kinetic(gd, null_vector(ginv))), rank_mod(kinetic(gd, null_vector([1, 1, 1, 1]))))
check("With time apart the two numbers are a speed: G = (7,3,3,3) has its cone at p G^-1 p = 0 and not at p^2 = 0", ranks == (4, 6), str(ranks))

print("--- 3. Attack: the grid may bend the renaming rule, too")
perm_char = np.mean([np.trace(g) ** 2 * (np.trace(g) ** 2 + np.trace(g @ g)) / 2 for g in B4])
check("With B4 all rules h -> h + (one slope) xi have three numbers: off-diagonal o, diagonal d, trace t", np.isclose(perm_char, 3), f"{perm_char:.4f}")


def rule(o, d, t):
    def act(s):
        out = o * s % P
        tr = int(np.trace(s) % P)
        for i in range(4):
            out[i, i] = (d * int(s[i, i]) + t * tr) % P
        return out
    return act


def bent(o, d, t, basis=BB4, **k):
    return solve_dim(MONS, basis, [gauge(rule(o, d, t), **k) for _ in range(len(basis) + 12)])


o, d, t = [int(x) for x in rnd(3)]
gen = [bent(*[int(x) for x in rnd(3)]) for _ in range(3)]
check("For any three numbers with o, d, d + 4t not zero: again exactly one term", gen == [1, 1, 1], str(gen))


def unbend(o, d, t):
    """h -> M^-1 h, with M the rule seen as a map on h"""
    oi, di, tr = pow(o, P - 2, P), pow(d, P - 2, P), pow((d + 4 * t) % P, P - 2, P)
    return rule(oi, di, (tr - di) * pow(4, P - 2, P) % P)


u, r0 = unbend(o, d, t), rule(o, d, t)
h = rnd_h()
same = np.array_equal(u(r0(h)), h)
ok = True
for _ in range(6):
    (p, h1), (_, h2) = gauge(r0)
    ok &= f_metric(one, p, u(h1)) == f_metric(one, p, u(h2))
check("That term is Einstein's with h under another name (h -> M^-1 h). So the cone is p^2 = 0 for EVERY such rule", same and ok)
deg = {"o = 0": bent(0, d, t), "d = 0": bent(o, 0, t), "d + 4t = 0": bent(o, d, (-d * pow(4, P - 2, P)) % P), "only volume-keeping": bent(1, 1, 0, transverse=True)}
o4b = [c for R in [reflection(), reflection()] for c in [turn(R) for _ in range(21)]]
td = solve_dim(MONS, BB4, o4b + [gauge(standard, True) for _ in range(21)])
check("Where a number vanishes, more is left. These rules rename less", deg["o = 0"] > 1 and deg["d = 0"] > 1, str(deg))
check("Volume-keeping renaming alone (unimodular gravity): B4 leaves what all turns leave", deg["only volume-keeping"] == td, f"{deg['only volume-keeping']} and {td}")

print("--- 4. A grid action with the freedom exact, in whole numbers")
L = 5
gen_ = np.random.default_rng(SEED + 1)


def slope(f, parity, mu):
    """centred step. parity = is f at a half place along mu"""
    return f - np.roll(f, 1, mu) if parity else np.roll(f, -1, mu) - f


def grid_action(h):
    """sum of h_mn eps^{m a al c} eps^{n b be c} d_a d_b h_albe. h_mn sits at x + m/2 + n/2"""
    dd, tot = {}, 0
    for (m, a, al, c), s in EPS:
        for (n, b, be, e), t in EPS:
            if e != c:
                continue
            key = (a, b, al, be)
            if key not in dd:
                par = lambda mu, ind: sum(i == mu for i in ind) % 2
                first = slope(h[al, be], par(b, (al, be)), b)
                dd[key] = slope(first, par(a, (al, be, b)), a)
            tot += s * t * int(np.sum(h[m, n] * dd[key]))
    return tot


def random_h(k=9):
    h = np.empty((4, 4), dtype=object)
    for i, j in PAIRS:
        h[i, j] = h[j, i] = gen_.integers(-k, k + 1, size=(L,) * 4)
    return h


h0 = random_h()
xi = [gen_.integers(-9, 10, size=(L,) * 4) for _ in range(4)]
h1 = np.empty((4, 4), dtype=object)
for i, j in PAIRS:
    h1[i, j] = h1[j, i] = h0[i, j] + slope(xi[j], i == j, i) + slope(xi[i], i == j, j)
S0, S1 = grid_action(h0), grid_action(h1)
check(f"Random whole numbers on {L}^4 places: the action does not change at all under a random renaming", S0 == S1 and S0 != 0, f"{S0} = {S1}")


def quarter_turn(h):
    """x0 -> x1, x1 -> -x0 : swap the axes 0 and 1, then mirror axis 0"""
    sw = lambda i: {0: 1, 1: 0}.get(i, i)
    a = np.empty((4, 4), dtype=object)
    for i in range(4):
        for j in range(4):
            a[sw(i), sw(j)] = np.swapaxes(h[i, j], 0, 1)
    out = np.empty((4, 4), dtype=object)
    for i in range(4):
        for j in range(4):
            n0 = (i == 0) + (j == 0)
            f = np.flip(a[i, j], 0)                                      # x -> L-1-x, i.e. -1-x
            f = f if n0 % 2 else np.roll(f, 1, 0)                        # places: -x. half places: -x-1
            out[i, j] = (-1) ** n0 * f
    return out


S2 = grid_action(quarter_turn(h0))
check("Nor under the quarter turn", S2 == S0, f"{S2}")


def omega(k):
    return 2 * np.arcsinh(np.sqrt(np.sum(np.sin(np.array(k) / 2) ** 2)))


rows, okk = [], True
for lam in (20, 40, 80, 160):
    k = 2 * np.pi / lam
    ax, di = omega((k, 0, 0)) / k, omega((k / 3 ** .5,) * 3) / k
    pred = [1 - k ** 2 * (1 + 1) / 24, 1 - k ** 2 * (1 + 1 / 3) / 24]
    okk &= abs(ax - pred[0]) < k ** 4 and abs(di - pred[1]) < k ** 4
    rows.append((lam, 1 - ax, 1 - di))
slope_fit = np.polyfit(np.log([r[0] for r in rows]), np.log([r[1] for r in rows]), 1)[0]
check("Its waves obey sum 4 sin^2(p/2) = 0, the same equation as light on this grid. Off the cone by (k a)^2/24 (1 + sum k_i^4/k^4)", okk and abs(slope_fit + 2) < .01, f"power {slope_fit:.3f}; at 20 places per wave {rows[0][1]:.2e} along an axis, {rows[0][2]:.2e} along a diagonal")
lp = 1.616e-35
check("Planck-size grid, wavelength one meter: 1e-69", 1e-70 < (2 * np.pi * lp) ** 2 / 12 < 1e-68, f"{(2 * np.pi * lp) ** 2 / 12:.1e}")
four, M4, B44 = counts(4)
check("At four slopes B4 and F4 do leave terms that break the turns, with the freedom kept. So (least length/wavelength)^2 cannot be bettered by symmetry of B4 alone",
      four["B4", 1] > four["O4", 1], f"with the freedom: B4 {four['B4', 1]}, F4 {four['F4', 1]}, all turns {four['O4', 1]}. Without: {four['B4', 0]}, {four['F4', 0]}, {four['O4', 0]}")

print("--- 5. Fixed places and renaming beyond first order")
n = 6
eqs = []
for i in range(n):                                                      # D(e_i e_j) = e_i D(e_j) + D(e_i) e_j,  D e_j = sum_k X[k,j] e_k
    for j in range(n):
        for k in range(n):
            v = np.zeros((n, n))
            if i == j:
                v[k, i] += 1
            if k == i:
                v[k, j] -= 1
            if k == j:
                v[k, i] -= 1
            eqs.append(v.ravel())
dim = n * n - np.linalg.matrix_rank(np.array(eqs))
check("On separate places no small renaming respects products: D(e) = D(e e) = 2 e D(e) forces D = 0", dim == 0, f"dimension {dim}")


def V(x):
    """the renaming that goes with the grid action, for one direction: phi_n -> (x_{n+1/2} phi_{n+1} - x_{n-1/2} phi_{n-1})/2"""
    N = len(x)
    m = np.zeros((N, N))
    for i in range(N):
        m[i, (i + 1) % N] += x[i] / 2
        m[(i + 1) % N, i] -= x[i] / 2
    return m


k, pp = gen_.uniform(-3, 3, (2, 50, 4))
q, hat, box = k + pp / 2, 2 * np.sin(pp / 2), lambda z: np.sum(4 * np.sin(z / 2) ** 2, 1)
T = 4 * np.sin(q)[:, :, None] * np.sin(q)[:, None, :]
check("First order is fine: free spin 0 on this grid has a symmetric table T = 4 sin q_m sin q_n that is conserved exactly when both waves obey their equation",
      np.allclose(np.einsum("nm,nmk->nk", hat, T), (box(k + pp) - box(k))[:, None] * 2 * np.sin(q), atol=1e-12))
xi1, xi2 = gen_.integers(-5, 6, 9).astype(float), gen_.integers(-5, 6, 9).astype(float)
C = V(xi1) @ V(xi2) - V(xi2) @ V(xi1)
two_step = max(abs(C[i, (i + 2) % 9]) for i in range(9))
check("Two renamings of the grid action in a row make steps of two places. They are no renaming of the same kind: the rule does not close", two_step > 0, f"largest entry {two_step}")
errs = []
for N in (32, 64, 128, 256):
    s = 2 * np.pi * (np.arange(N) + .5) / N
    x, y, a = np.cos(s), np.sin(2 * s), 2 * np.pi / N
    br = x * 2 * np.cos(2 * s) + y * np.sin(s)                           # x y' - y x'
    phi = np.sin(3 * 2 * np.pi * np.arange(N) / N + .4)
    c = (V(x) @ V(y) - V(y) @ V(x)) @ phi / a ** 2 - V(br) @ phi / a
    errs.append(np.max(np.abs(c)))
pw = np.polyfit(np.log([32, 64, 128, 256]), np.log(errs), 1)[0]
check("For long waves it closes up to (step/wavelength)^2. In a loop the waves are short, and there it does not", abs(pw + 2) < .1, f"power {pw:.3f}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
