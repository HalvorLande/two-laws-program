"""Sprint 22, turn 1 (Opus). Facing some way: which clear states can hold a way, in which dimension?

1. Five dimensions, four levels: every clear state faces exactly one way, and the way does not settle the state.
2. A clear state that is settled by naming a way (and not by its opposite): d = 3 only.
3. A way that is kept by every law that prefers no direction: none in even d, for any system. Clear: d = 3 only.
4. The least number of levels that can hold a way: 2, 2, then d + 1. And how long it lasts.
5. In how many ways can two alike things steer each other, if only turns are respected?
6. A world of points without spin, d = 2, 4, 5, 6: like steers like, and a pointer as sharp as one likes.

Run: python -B -X utf8 -W error verification/probes_opus/s22_t001_ways_and_states.py
"""
from functools import reduce
from itertools import combinations

import numpy as np
from scipy.linalg import expm, null_space

rng = np.random.default_rng(221)
checks = []


def check(label, ok, detail=""):
    if not ok:
        raise AssertionError(f"FAILED: {label} [{detail}]")
    checks.append(label)
    print(f"[PASS] {label}  [{detail}]")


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


def clear(n):
    v = rng.normal(size=n)+1j*rng.normal(size=n)
    return v/np.linalg.norm(v)


def spinor(d):                      # generators -i J, one for each plane (a, b)
    g = gammas(d)
    keep = np.real(np.diag(kron(*([sz]*(d//2))))) > 0 if d % 2 == 0 else np.ones(len(g[0]), bool)
    return {(a, b): (g[a]@g[b]/2)[np.ix_(keep, keep)] for a, b in combinations(range(d), 2)}


def vector(d):
    out = {}
    for a, b in combinations(range(d), 2):
        M = np.zeros((d, d), complex)
        M[a, b], M[b, a] = -1, 1
        out[a, b] = M
    return out


def squares(d, sign):               # symmetric traceless (+1) or antisymmetric (-1) part of two arrows
    v = vector(d)
    basis = []
    for a, b in combinations(range(d), 2):
        E = np.zeros((d, d))
        E[a, b], E[b, a] = 1, sign
        basis.append(E.ravel()/2**.5)
    if sign > 0:
        for r in range(1, d):
            E = np.diag([1.]*r+[-r]+[0.]*(d-r-1))
            basis.append(E.ravel()/np.linalg.norm(E))
    B = np.array(basis).T
    return {k: B.T@(np.kron(x, np.eye(d))+np.kron(np.eye(d), x))@B for k, x in v.items()}


# ---------------------------------------------------------------- 1
print("--- 1. Five dimensions, four levels ---")


def fierz(d):
    g = gammas(d)
    n = len(g[0])
    swap = np.eye(n*n).reshape(n, n, n, n).transpose(1, 0, 2, 3).reshape(n*n, n*n)
    P = (np.eye(n*n)+swap)/2
    return np.abs(P@(sum(np.kron(x, x) for x in g)-np.eye(n*n))@P).max()


check("sum over axes of <G_a>^2 = 1 for every clear state: exactly so for (d, levels) = (3, 2) and (5, 4), not (7, 8), (9, 16)",
      fierz(3) == 0 and fierz(5) == 0 and fierz(7) > .5 and fierz(9) > .5, f"defects {[float(fierz(d)) for d in (3, 5, 7, 9)]}")
g5 = gammas(5)
gap, lo, hi = 0, 1, 0
for _ in range(2000):
    a, b = clear(4), clear(4)
    m, n = (np.array([np.vdot(v, x@v).real for x in g5]) for v in (a, b))
    Pn = (np.eye(4)+sum(c*x for c, x in zip(n, g5)))/2
    gap = max(gap, abs(np.vdot(a, Pn@a).real-(1+m@n)/2))
    r = abs(np.vdot(a, b))**2/((1+m@n)/2)
    lo, hi = min(lo, r), max(hi, r)
check("five dimensions: the odds for 'faces this way' are (1 + cos)/2 as in three; the odds for a STATE are not set by the angle",
      gap < 1e-12 and lo < .01 and .99 < hi <= 1+1e-12, f"state odds run from {lo:.4f} to {hi:.4f} times (1+cos)/2")
J5 = spinor(5)
faces = null_space(g5[4]-np.eye(4))             # all states that face axis 5
about = [faces.conj().T@J5[a, b]@faces for a, b in combinations(range(4), 2)]
gram = np.array([[np.trace(x.conj().T@y).real for y in about] for x in about])
check("the states that face one way form a whole yes-or-no, and the turns ABOUT that way turn it in all three ways",
      faces.shape[1] == 2 and np.linalg.matrix_rank(gram, tol=1e-9) == 3,
      "6 turns about the way, 3 of them show; so naming the way leaves log 2 open")

# ---------------------------------------------------------------- 2
print("--- 2. A clear state that a way settles ---")


def holds(gens, d):
    """Clear states kept (up to a phase) by all turns about axis d-1, and whether the reversed way gives another state."""
    about = [gens[a, b] for a, b in combinations(range(d-1), 2)]
    n = len(about[0])
    if d == 3:                      # one turn about the way: its eigenstates
        w, V = np.linalg.eigh(1j*about[0])
        lines = [V[:, i] for i in range(n)] if min(np.diff(w), default=1) > 1e-6 else []
    else:                           # the turns about the way are made of commutators, so a phase is impossible: joint kernel
        K = null_space(np.vstack(about), rcond=1e-9)
        lines = list(K.T)
    flip = expm(np.pi*gens[0, d-1])
    return len(lines), sum(abs(np.vdot(v, flip@v)) < 1-1e-9 for v in lines)


out = {}
for d in range(3, 8):
    for name, gens in (("spinor", spinor(d)), ("arrow", vector(d)), ("turns", squares(d, -1)), ("squares", squares(d, 1))):
        out[d, name] = holds(gens, d)
check("theorem L in examples: states settled by a way that differ from those of the opposite way exist for d = 3 only",
      all((v[1] > 0) == (d == 3) for (d, _), v in out.items()), str({f"{d} {n}": v for (d, n), v in out.items()}))
check("for d >= 4 at most one clear state is settled by a way (elementary thing), and then the opposite way has the same one",
      all(v[0] <= 1 and v[1] == 0 for (d, _), v in out.items() if d > 3), "spinor and turns: none; arrow and squares: one")
# spheres among the spaces of clear states: CP^(n-1) has a hole in every even dimension up to 2n-2, a sphere has two
check("the clear states of n levels form a sphere for n = 2 only (Betti numbers), and then it is the sphere of ways of d = 3",
      [n for n in range(2, 30) if len(range(0, 2*n-1, 2)) == 2] == [2], "CP^(n-1): 1, 0, 1, 0, ..., 1")

# ---------------------------------------------------------------- 3
print("--- 3. A way that every even-handed law keeps ---")


def add(*things):                   # several kinds side by side
    sizes = [len(next(iter(t.values()))) for t in things]
    out = {}
    for k in things[0]:
        M = np.zeros((sum(sizes),)*2, complex)
        at = 0
        for t, s in zip(things, sizes):
            M[at:at+s, at:at+s] = t[k]
            at += s
        out[k] = M
    return out


def mirror(d):                      # the other half spinor
    g = gammas(d)
    keep = np.real(np.diag(kron(*([sz]*(d//2))))) < 0
    return {(a, b): (g[a]@g[b]/2)[np.ix_(keep, keep)] for a, b in combinations(range(d), 2)}


def point(d):
    return {k: np.zeros((1, 1), complex) for k in combinations(range(d), 2)}


def twice(t):                       # the same kind twice, or two things together with a label
    return {k: np.kron(x, np.eye(2)) for k, x in t.items()}


def pair(s, t):
    a, b = (len(next(iter(q.values()))) for q in (s, t))
    return {k: np.kron(s[k], np.eye(b))+np.kron(np.eye(a), t[k]) for k in s}


def kept(rho, gens):
    """What every law that commutes with all turns keeps of rho for good: the projection of rho on the algebra
    of turns, which is the commutant of the allowed laws."""
    n = len(rho)
    rows = [np.kron(x, np.eye(n))-np.kron(np.eye(n), x.T) for x in gens.values()]
    C = null_space(np.vstack(rows), rcond=1e-9).T.reshape(-1, n, n)      # basis of the commutant
    rows = [np.kron(c, np.eye(n))-np.kron(np.eye(n), c.T) for c in C]
    D = null_space(np.vstack(rows), rcond=1e-9)
    return (D@(D.conj().T@rho.ravel())).reshape(n, n), len(C)


worst_even, least_odd, sizes = 0, 9, []
for d, thing in ((4, add(spinor(4), mirror(4), point(4))), (4, twice(add(point(4), vector(4)))), (4, pair(spinor(4), mirror(4))),
                 (6, add(spinor(6), mirror(6))), (6, add(point(6), vector(6))),
                 (3, add(spinor(3), point(3))), (5, add(spinor(5), point(5))), (5, twice(spinor(5)))):
    n = len(next(iter(thing.values())))
    back = np.eye(n)
    for a in range(0, d-1, 2):      # half a turn in d//2 planes: reverses everything if d is even
        back = back@expm(np.pi*thing[a, a+1])
    if d % 2:                       # odd d: bring the way (axis 0) to its opposite by half a turn in one plane
        back = expm(np.pi*thing[0, d-1])
    diff = 0
    for _ in range(3):
        v = clear(n)
        rho = np.outer(v, v.conj())
        A, c = kept(rho, thing)
        B, _ = kept(back@rho@back.conj().T, thing)
        diff = max(diff, np.abs(A-B).max())
    sizes.append((d, n, c))
    if d % 2 == 0:
        worst_even = max(worst_even, diff)
    else:
        least_odd = min(least_odd, diff)
check("even d: after the reversal, whatever is kept by all even-handed laws is the same, for any system; odd d: it can differ",
      worst_even < 1e-9 and least_odd > .05, f"(d, levels, size of the family of laws): {sizes}")

# ---------------------------------------------------------------- 4
print("--- 4. The least number of levels that hold a way, and how long ---")


def harmonics(d, l):                # number of elementary waves of degree l on the directions
    from math import comb
    return comb(l+d-1, d-1)-(comb(l+d-3, d-1) if l >= 2 else 0)


least = {2: 2, 3: 2}                # d = 2: two turning numbers; d = 3: one yes-or-no
for d in range(4, 9):               # clear and settled by the way: a sum of round waves, at least one even and one odd
    least[d] = min(harmonics(d, a)+harmonics(d, b) for a in range(0, 6, 2) for b in range(1, 6, 2))
check("a way (told from its opposite) can be held by one yes-or-no for d <= 3 only; from d = 4 on it takes d + 1 levels",
      least == {2: 2, 3: 2, 4: 5, 5: 6, 6: 7, 7: 8, 8: 9}, str(least))
d = 5
thing = add(point(d), vector(d))
v = np.zeros(6, complex)
v[0], v[5] = .5**.5, .5**.5
w = v*np.array([1, 1, 1, 1, 1, -1])
E = .37
H = np.diag([0]+[E]*5).astype(complex)
u = expm(-1j*H*np.pi/E)@v
check("and it does not last: the pointer of d + 1 levels turns to the opposite way after pi hbar / (difference in energy)",
      all(np.abs(H@x-x@H).max() < 1e-12 for x in thing.values()) and abs(abs(np.vdot(w, u))-1) < 1e-12,
      "an even-handed law; only an exact and unexplained equality of two energies stops it")
P = (np.eye(4)+g5[4])/4
G = [J5[k] for k in J5]
laws = null_space(np.vstack([np.kron(x, np.eye(4))-np.kron(np.eye(4), x.T) for x in G]), rcond=1e-9)
check("in odd d a way can last without being clear: the four levels of d = 5 have only the trivial law",
      laws.shape[1] == 1 and abs(np.trace(P@P).real-.5) < 1e-12, "state (1 + G_5)/4 is kept, but one yes-or-no stays open")

# ---------------------------------------------------------------- 5
print("--- 5. Two alike things, alone, if only turns are respected ---")


def pair_laws(gens):
    two = pair(gens, gens)
    n = len(next(iter(two.values())))
    A = np.zeros((n*n, n*n), complex)
    for x in two.values():
        ad = np.kron(x, np.eye(n))-np.kron(np.eye(n), x.T)
        A += ad.conj().T@ad
    w, V = np.linalg.eigh(A)
    laws = [V[:, i].reshape(n, n) for i in range(n*n) if w[i] < 1e-8]
    m = len(next(iter(gens.values())))
    # the drive: rho on the first thing -> generator tr_1[(rho x 1) h] on the second, up to multiples of 1
    rows = []
    for h in laws:
        T = h.reshape(m, m, m, m).transpose(2, 0, 1, 3).reshape(m*m, m*m).T   # rho_(ji) h_(i a, j b) -> (a b)
        P = np.eye(m*m)-np.outer(np.eye(m).ravel(), np.eye(m).ravel())/m
        rows.append((P@T@P).ravel())
    return len(laws), np.linalg.matrix_rank(np.array(rows), tol=1e-8)


res = {"d=3, 2 levels": pair_laws(spinor(3)), "d=4, 2 levels": pair_laws(spinor(4)), "d=5, 4 levels": pair_laws(spinor(5)),
       "d=6, 4 levels": pair_laws(spinor(6)), "d=4, arrow": pair_laws(vector(4)), "d=3, arrow": pair_laws(vector(3))}
check("one way to steer one's like exists for d = 3 (2 levels), 4 (2) and 6 (4); in five dimensions there are two",
      res["d=3, 2 levels"][1] == res["d=4, 2 levels"][1] == res["d=6, 4 levels"][1] == 1 and res["d=5, 4 levels"][1] == 2,
      str({k: f"{a} operators, {b} drives" for k, (a, b) in res.items()}))
check("ways to point and planes to turn in are equally many for d = 3 only: d(d-1)/2 = d",
      [d for d in range(2, 200) if d*(d-1)//2 == d] == [3], "so only there can 'what points' steer as 'what turns'")

# ---------------------------------------------------------------- 6
print("--- 6. Points without spin (a first look; workstream S2 takes this further) ---")
rows = []
for d in (2, 4, 5, 6):
    n = d+1                         # one point in a round well: at rest in the middle, or swinging along an axis
    gens = pair(add(point(d), vector(d)), add(point(d), vector(d)))
    S = np.eye(n*n).reshape(n, n, n, n).transpose(1, 0, 2, 3).reshape(n*n, n*n)
    quiet = max(np.abs(S@x-x@S).max() for x in gens.values())
    a, b = clear(n), clear(n)
    r, s = np.outer(a, a.conj()), np.outer(b, b.conj())
    t = 1e-3
    U = np.cos(t)*np.eye(n*n)-1j*np.sin(t)*S                     # exp(-i t S), since S S = 1
    after = (U@np.kron(r, s)@U.conj().T).reshape(n, n, n, n).trace(axis1=0, axis2=2)
    drive = (after-s)/t
    rows.append((d, quiet, np.abs(drive-(-1j)*(r@s-s@r)).max(), np.abs(r@s-s@r).max()))
check("two alike points steer each other little by little, without a third, and prefer no direction (d = 2, 4, 5, 6)",
      all(q < 1e-12 and e < 5e-3 and c > 1e-2 for _, q, e, c in rows), "drive = -i[rho, sigma] by exchange, with d + 1 levels each")


def sharpest(d, L):                 # largest <cos> of a round state made of waves up to degree L
    l = np.arange(L)
    b = np.sqrt((l+1)*(l+d-2)/((2*l+d-2)*(2*l+d))) if d > 2 else np.where(l == 0, .5**.5, .5)
    return np.linalg.eigvalsh(np.diag(b, 1)+np.diag(b, -1))[-1]


tab = {d: [1-sharpest(d, L) for L in (1, 4, 16, 64, 256)] for d in (2, 4, 5)}
slope = {d: np.log(v[-2]/v[-1])/np.log(4) for d, v in tab.items()}
check("two such points together face a way as sharply as one likes: 1 - <cos> falls like 1/L^2",
      all(1.8 < s < 2.05 for s in slope.values()), str({d: [float(f'{x:.2g}') for x in v] for d, v in tab.items()}))
print(f"\nALL {len(checks)} CHECKS PASS")
