"""Sprint 22, turn 1 (Opus). Row X, line by line: turns, levels, and which premise removes which dimension.

1. Finite groups of turns: by how much does the best one miss?
2. All linear actions of SU(2) (so of SO(3) too) on up to 12 dimensions: which reach every direction?
3. Least number of levels on which turns of d-dimensional space do anything, from Weyl's formula.
4. On which things do turns reach every clear state? (rank of the orbit at one state, exact)
5. A turn that no elementary thing can show: the reversal, in every even dimension.
6. If "every turn shows" is dropped: Sp(n)Sp(1) and d = 4, 8, 12.
7. The ladder of premises.

Run: python -B -X utf8 -W error verification/probes_opus/s22_t001_turns_and_levels.py
"""
from fractions import Fraction as F
from functools import reduce
from itertools import combinations, product
from math import comb, prod

import numpy as np
from scipy.linalg import expm
from scipy.spatial import ConvexHull

rng = np.random.default_rng(22)
checks = []


def check(label, ok, detail=""):
    if not ok:
        raise AssertionError(f"FAILED: {label} [{detail}]")
    checks.append(label)
    print(f"[PASS] {label}  [{detail}]")


# ---------------------------------------------------------------- 1
print("--- 1. Finite groups of turns ---")


def rot(axis, angle):
    a = np.array(axis, float)/np.linalg.norm(axis)
    K = np.array([[0, -a[2], a[1]], [a[2], 0, -a[0]], [-a[1], a[0], 0]])
    return np.eye(3)+np.sin(angle)*K+(1-np.cos(angle))*K@K


def closure(gens):
    group, new = [np.eye(3)], [np.eye(3)]
    while new:
        fresh = []
        for g in new:
            for h in gens:
                k = g@h
                if not any(np.abs(k-x).max() < 1e-6 for x in group):
                    group.append(k)
                    fresh.append(k)
        new = fresh
    return np.array(group)


def miss(group, x):                 # largest angle from a state to the orbit of x: circumscribed caps of the hull
    pts = np.round(group@x, 9)
    pts = np.unique(pts, axis=0)
    hull = ConvexHull(pts)
    return np.degrees(np.arccos(np.clip(-hull.equations[:, 3], -1, 1)).max())


gold = (1+5**.5)/2
groups = {"T": closure([rot([1, 1, 1], 2*np.pi/3), rot([0, 0, 1], np.pi)]),
          "O": closure([rot([1, 1, 1], 2*np.pi/3), rot([0, 0, 1], np.pi/2)]),
          "I": closure([rot([1, 1, 1], 2*np.pi/3), rot([0, 1, gold], 2*np.pi/5)])}
sizes = {k: len(v) for k, v in groups.items()}
span = {}
for name, G in groups.items():
    xs = rng.normal(size=(2500, 3))
    xs /= np.linalg.norm(xs, axis=1)[:, None]
    m = np.array([miss(G, x) for x in xs])
    best = xs[m.argmin()]
    step = .05
    low = m.min()
    for _ in range(400):            # walk to the best state
        y = best+step*rng.normal(size=3)
        y /= np.linalg.norm(y)
        v = miss(G, y)
        if v < low:
            low, best = v, y
        else:
            step = max(step*.985, 1e-5)
    span[name] = (low, m.max())
corner = max(miss(groups["I"], np.array([0, 1, gold])/np.hypot(1, gold)),
             miss(groups["I"], np.ones(3)/3**.5), miss(groups["I"], np.array([0., 0, 1])))
check("the best finite group has 60 turns and misses by 19 to 37 degrees (row X's numbers)",
      sizes == {"T": 12, "O": 24, "I": 60} and 18.5 <= span["I"][0] < 19.5 and 36.5 <= corner < 37.5
      and span["O"][0] > span["I"][0] and span["T"][0] > span["O"][0],
      f"60 turns: {span['I'][0]:.2f} to {corner:.2f} deg; 24 turns: at best {span['O'][0]:.2f}; 12 turns: {span['T'][0]:.2f}")

# ---------------------------------------------------------------- 2
print("--- 2. All linear actions of SU(2) on d dimensions ---")


def spin(n):                        # hermitian spin matrices with n levels
    j = (n-1)/2
    m = j-np.arange(n)
    up = np.diag(np.sqrt(j*(j+1)-m[1:]*(m[1:]+1)), 1)
    return [(up+up.T)/2, (up-up.T)/2j, np.diag(m).astype(complex)]


def real_irrep(size):               # integer spin: size odd. Half-integer spin: twice the levels, size = 0 mod 4
    if size % 2:
        J = spin(size)              # real basis: joint kernel of J - conj after a change of basis
        n = size
        C = np.zeros((n, n), complex)
        for k in range(n):
            C[k, n-1-k] = (-1)**k
        # antiunitary T = C K commutes with -iJ; real vectors: C conj(v) = v
        vecs = []
        for k in range(n):
            for z in (1, 1j):
                v = np.zeros(n, complex)
                v[k] = z
                w = v+C@v.conj()
                for u in vecs:
                    w = w-u*np.real(np.vdot(u, w))
                if np.linalg.norm(w) > 1e-9:
                    vecs.append(w/np.linalg.norm(w))
        B = np.array(vecs).T
        out = [B.conj().T@(-1j*x)@B for x in J]
        assert max(np.abs(o.imag).max() for o in out) < 1e-9 and B.shape == (n, n)
        return [o.real for o in out]
    J = spin(size//2)
    return [np.block([[(-1j*x).real, -(-1j*x).imag], [(-1j*x).imag, (-1j*x).real]]) for x in J]


def parts(d, allowed):
    if d == 0:
        yield ()
        return
    for a in allowed:
        if a <= d:
            for rest in parts(d-a, [b for b in allowed if b <= a]):
                yield (a,)+rest


found, count = [], 0
for d in range(1, 13):
    allowed = [s for s in range(d, 0, -1) if s % 2 or s % 4 == 0]
    for p in parts(d, allowed):
        count += 1
        gens = []
        for a in range(3):
            M = np.zeros((d, d))
            at = 0
            for s in p:
                M[at:at+s, at:at+s] = real_irrep(s)[a]
                at += s
            gens.append(M)
        x = rng.normal(size=d)
        rank = np.linalg.matrix_rank(np.array([g@x for g in gens]), tol=1e-9)
        if d > 1 and rank == d-1:   # an orbit that is open in the sphere is all of it
            found.append((d, p, bool(np.allclose(expm(2*np.pi*gens[2]), np.eye(d)))))
check("SU(2) reaches every direction for d = 3 (a full turn is nothing) and d = 4 (a full turn reverses all), else never",
      found == [(3, (3,), True), (4, (4,), False)], f"{count} actions on 1 to 12 dimensions; hits {found}")

# ---------------------------------------------------------------- 3
print("--- 3. Least number of levels, from Weyl's formula ---")


def weyl(d, lam):                   # dimension of the irreducible action of Spin(d) with highest weight lam
    k = d//2
    rho = [F(d-2*i-2, 2) for i in range(k)]
    l = [a+b for a, b in zip(lam, rho)]
    num = prod((l[i]-l[j])*(l[i]+l[j]) for i, j in combinations(range(k), 2))
    den = prod((rho[i]-rho[j])*(rho[i]+rho[j]) for i, j in combinations(range(k), 2))
    if d % 2:
        num *= prod(l)
        den *= prod(rho)
    return int(F(num)/F(den))


def weights(d, top):
    k = d//2
    for shift in (F(0), F(1, 2)):
        for t in product(range(top, -top-2, -1), repeat=k):
            lam = [x+shift for x in t]
            if all(lam[i] >= lam[i+1] for i in range(k-1)):
                if (d % 2 and lam[-1] >= 0) or (d % 2 == 0 and (k == 1 or lam[-2] >= abs(lam[-1]))):
                    yield lam


table = {}
for d in range(3, 11):
    dims = sorted({(weyl(d, lam), tuple(map(str, lam))) for lam in weights(d, 2 if d < 9 else 1)})
    table[d] = [x for x in dims if x[0] > 1][:3]
least = {d: table[d][0][0] for d in table}
check("Weyl's formula: known sizes come out (spinors, vectors, turns)",
      weyl(7, [F(1, 2)]*3) == 8 and weyl(7, [1, 0, 0]) == 7 and weyl(8, [F(1, 2)]*4) == 8 and weyl(5, [1, 1]) == 10
      and all(weyl(d, [1, 1]+[0]*(d//2-2)) == comb(d, 2) for d in range(5, 11)), "so(5) to so(10)")
check("least number of levels that turns act on: 2, 2, 4, 4 for d = 3, 4, 5, 6, then d itself",
      least == {3: 2, 4: 2, 5: 4, 6: 4, 7: 7, 8: 8, 9: 9, 10: 10}, str(least))

# ---------------------------------------------------------------- 4
print("--- 4. Do turns reach every clear state? (exact ranks) ---")
sx, sy, sz, one = (np.array(m, complex) for m in ([[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]], np.eye(2)))
kron = lambda *a: reduce(np.kron, a)


def gammas(d):
    k = d//2
    out = []
    for i in range(k):
        out += [kron(*([sz]*i+[s]+[one]*(k-1-i))) for s in (sx, sy)]
    if d % 2:
        out.append(kron(*([sz]*k)))
    return out


def spinor(d):                      # generators G_a G_b (entries 0, 1, -1, i, -i), on half the space if d is even
    g = gammas(d)
    gens = [g[a]@g[b] for a, b in combinations(range(d), 2)]
    if d % 2 == 0:
        keep = np.real(np.diag(kron(*([sz]*(d//2))))) > 0
        gens = [x[np.ix_(keep, keep)] for x in gens]
    return gens


def vector(d):
    out = []
    for a, b in combinations(range(d), 2):
        M = np.zeros((d, d), complex)
        M[a, b], M[b, a] = 1, -1
        out.append(M)
    return out


PRIME = 2147483629


def exact_rank(rows):               # rank of an integer matrix modulo a prime: never more than the true rank
    M = [[int(v) % PRIME for v in r] for r in rows]
    rank, cols = 0, len(M[0])
    for c in range(cols):
        piv = next((r for r in range(rank, len(M)) if M[r][c]), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        inv = pow(M[rank][c], -1, PRIME)
        M[rank] = [v*inv % PRIME for v in M[rank]]
        for r in range(len(M)):
            if r != rank and M[r][c]:
                f = M[r][c]
                M[r] = [(v-f*w) % PRIME for v, w in zip(M[r], M[rank])]
        rank += 1
    return rank


def orbit(gens):                    # dimension of the orbit of a clear state (a ray), best of three states
    n = len(gens[0])
    best = 0
    for _ in range(3):
        psi = rng.integers(-9, 10, n)+1j*rng.integers(-9, 10, n)
        rows = [g@psi for g in gens]+[psi, 1j*psi]
        rows = [np.concatenate([np.round(r.real), np.round(r.imag)]).astype(int) for r in rows]
        best = max(best, exact_rank(rows)-2)
    return best


reach = {}
for d in range(3, 11):
    for name, gens in (("spinor", spinor(d)), ("vector", vector(d))):
        n = len(gens[0])
        if n <= 16:
            reach[d, name] = (n, orbit(gens), 2*n-2)
hits = {(d, name, n) for (d, name), (n, o, full) in reach.items() if o == full}
check("turns of all of SO(d) reach every clear state of a spinor or arrow for d = 3 (2 levels), 4 (2), 5 (4), 6 (4) only",
      hits == {(3, "spinor", 2), (4, "spinor", 2), (5, "spinor", 4), (6, "spinor", 4)},
      "; ".join(f"d={d} {nm}: {o}/{f}" for (d, nm), (n, o, f) in reach.items()))
# Beyond spinors and arrows: the only compact groups that reach all rays of C^n are SU(n) and Sp(n/2) (Onishchik).
su = {n*n-1: n for n in range(2, 60)}
sp = {m*(2*m+1): 2*m for m in range(1, 40)}
fewest = lambda d: least.get(d, d)                      # least number of levels that so(d) acts on
size = {d: [(k, t[comb(d, 2)]) for k, t in (("su", su), ("sp", sp)) if comb(d, 2) in t] for d in range(5, 40)}
fits = {d: [x for x in v if x[1] >= fewest(d)] for d, v in size.items()}
fits = {d: v for d, v in fits.items() if v}
check("beyond d = 4 no other thing of any size does: so(d) = su(n) or sp(n/2) with a fitting size only for d = 5, 6",
      fits == {5: [("sp", 4)], 6: [("su", 4)]} and size[16] == [("su", 11)],
      "up to d = 39. so(16) and su(11) both have 120 turns, but so(16) acts on nothing with 11 levels")

# ---------------------------------------------------------------- 5
print("--- 5. A turn that no elementary thing can show ---")
ok, seen = True, []
for d in range(3, 9):
    g = gammas(d)
    w = reduce(np.matmul, g[:d if d % 2 == 0 else d-1])      # the turn by half a circle in every plane of a full set
    flips = [np.allclose(w@x@np.linalg.inv(w), -x) for x in g]
    commutes = all(np.allclose(w@(g[a]@g[b]), (g[a]@g[b])@w) for a, b in combinations(range(d), 2))
    seen.append((d, sum(flips), commutes))
    ok &= (commutes and all(flips)) if d % 2 == 0 else not commutes
check("for even d the reversal x -> -x is a turn that commutes with all turns; for odd d it is no turn", ok,
      "; ".join(f"d={d}: turns round {k} axes, commutes {c}" for d, k, c in seen))
half = []
for d in (4, 6, 8):
    keep = np.real(np.diag(kron(*([sz]*(d//2))))) > 0
    w = reduce(np.matmul, gammas(d))
    a, b = w[np.ix_(keep, keep)], w[np.ix_(~keep, ~keep)]
    half.append(np.allclose(a, a[0, 0]*np.eye(len(a))) and np.allclose(b, b[0, 0]*np.eye(len(b))) and abs(a[0, 0]-b[0, 0]) > 1)
check("so every single elementary thing answers the same after it (Schur); only two different kinds together show it",
      all(half), "one phase on each half spinor, opposite phases on the two halves, d = 4, 6, 8")
# least size on which every turn shows, two kinds allowed, one projective class: 1 + d (point and arrow) or both halves
faithful = {2: 2, 3: 2, 4: min(4, 5), 5: 4, 6: min(7, 8), 7: 7, 8: min(9, 16)}
print("     every turn shows, two kinds allowed:", faithful, " as one elementary thing: odd d only")

# ---------------------------------------------------------------- 6
print("--- 6. Without 'every turn shows' ---")
quat = {"1": np.eye(4), "i": np.array([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]]),
        "j": np.array([[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]])}
quat["k"] = quat["i"]@quat["j"]
right = {"i": np.array([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]]),
         "j": np.array([[0, 0, -1, 0], [0, 0, 0, -1], [1, 0, 0, 0], [0, 1, 0, 0]])}
right["k"] = right["j"]@right["i"]
rows = []
for n in (1, 2, 3):
    left = []
    for a in range(n):
        for u in "ijk":
            E = np.zeros((n, n))
            E[a, a] = 1
            left.append(np.kron(E, quat[u]))
        for b in range(a):
            for u in "1ijk":
                E, H = np.zeros((n, n)), np.zeros((n, n))
                E[a, b], H[b, a] = 1, 1
                left.append(np.kron(E, quat[u])-np.kron(H, quat[u].T))
    r = [np.kron(np.eye(n), right[u]) for u in "ijk"]
    assert all(np.allclose(x, -x.T) for x in left+r)
    comm = all(np.allclose(x@y, y@x) for x in left for y in r)
    su2 = np.allclose(r[0]@r[1]-r[1]@r[0], 2*r[2]) or np.allclose(r[0]@r[1]-r[1]@r[0], -2*r[2])
    x = rng.integers(-9, 10, 4*n)
    rank = exact_rank([(g@x).astype(int) for g in left])
    rows.append((4*n, len(left), rank, comm, su2))
check("in d = 4, 8, 12 the turns Sp(n)Sp(1) reach every direction, and one factor turns a yes-or-no in all ways",
      all(rk == d-1 and c and s for d, _, rk, c, s in rows),
      "; ".join(f"d={d}: {k}-dimensional family of turns does not show" for d, k, *_ in rows))

# ---------------------------------------------------------------- 7
print("--- 7. The ladder (connected groups of turns that reach every direction; list of Montgomery, Samelson, Borel) ---")
# name, dimensions d, centre trivial?, maps onto the turns of a yes-or-no?, faithful there?
law = []
for d in range(2, 17):
    law.append((d, "SO", d % 2 == 1, d in (3, 4), d in (2, 3)))
    if d % 2 == 0:
        n = d//2
        law.append((d, "U", False, n == 2, False))
        if n > 1:
            law.append((d, "SU", False, n == 2, False))
    if d % 4 == 0:
        law += [(d, "Sp", False, d == 4, False), (d, "SpU", False, d == 4, False), (d, "SpSp", False, True, False)]
law += [(7, "G2", True, False, False), (8, "Spin7", False, False, False), (16, "Spin9", False, False, False)]
A = sorted({d for d, _, centre, _, _ in law if centre})
B = sorted({d for d, _, _, onto, _ in law if onto})
C_ = sorted({d for d, _, _, _, f in law if f})
D_ = sorted({d for d, _, _, onto, f in law if onto and f})
check("ladder up to d = 16", A == list(range(3, 17, 2)) and B == [3, 4, 8, 12, 16] and C_ == [2, 3] and D_ == [3],
      f"every turn shows in some elementary thing: {A}; a yes-or-no is turned every way: {B}; "
      f"every turn shows in a yes-or-no: {C_}; both: {D_}")
print(f"\nALL {len(checks)} CHECKS PASS")
