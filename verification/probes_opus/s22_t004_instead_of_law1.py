"""Sprint 22, turn 4 (Opus). S3: what stands in for the strong use of Law 1?

1. An influence that is a sum over masses (step 1 of row cone) always hands over momentum. Forward only: a settled constant field.
2. So kinds that act on each other through any such carriers, in a chain, have one strength f.
3. Rows U and C: two alike things act by  a + b (swap)  on inner labels. Then a kept table is constant on the shell, also if
   only the singlet scatters. The spectator is no such law.
4. A constant table with directions that looks the same to all who move is zero.

Run: python -B -X utf8 -W error verification/probes_opus/s22_t004_instead_of_law1.py
"""
from itertools import combinations, product

import numpy as np
from scipy.special import k0

rng = np.random.default_rng(2241)
checks = []


def check(label, ok, detail=""):
    if not ok:
        raise AssertionError(f"FAILED: {label} [{detail}]")
    checks.append(label)
    print(f"[PASS] {label}  [{detail}]")


# ---------------------------------------------------------------- 1
print("--- 1. A sum over masses hands over momentum ---")
most, flattest = 0, 9
for _ in range(400):                # any strengths, either sign (row cone assumes no floor here), up to 6 masses
    n = rng.integers(1, 7)
    m = np.sort(rng.uniform(0, 3, n))
    if rng.random() < .3:
        m[0] = 0
    c = rng.normal(size=n)
    # amplitude sum c/(q^2 + m^2): numerator is a polynomial in q^2 of degree < n
    num = np.zeros(1)
    for i in range(n):
        num = np.polyadd(num, c[i]*np.poly(-np.delete(m, i)**2))
    zeros = [z.real for z in np.roots(num) if abs(z.imag) < 1e-9 and z.real > 0]
    most = max(most, len(zeros)-(n-1))
    b = np.linspace(.3, 6, 60)      # sideways profile (straight paths): K0(m b), and -log b if m = 0
    prof = sum(ci*(k0(mi*b) if mi > 0 else -np.log(b)) for ci, mi in zip(c, m))
    flattest = min(flattest, np.ptp(prof)/np.abs(c).max())
check("n masses, strengths of any sign: the amplitude vanishes at no more than n - 1 values of the momentum handed over",
      most <= 0, "so never on a whole range of angles, and never 'only straight ahead'")
check("seen sideways: what A does to B always depends on how far to the side A passes", flattest > 1e-4,
      f"400 random sums, least variation {flattest:.1e} of the largest strength. Constant would mean: only a field that is the same everywhere")
print("     On paper: the only even-handed weight that hands over nothing is delta^4(q). It is the same at all places and moments:")
print("     a settled field, against (E).")

# ---------------------------------------------------------------- 2
print("--- 2. Chains of carriers ---")


def strengths_left(kinds, meets):   # each meeting trades momentum: f_i - f_j = 0
    A = np.zeros((max(len(meets), 1), kinds))
    for r, (i, j) in enumerate(meets):
        A[r, i], A[r, j] = 1, -1
    return kinds-np.linalg.matrix_rank(A)


def parts(kinds, meets):
    root = list(range(kinds))
    for i, j in meets:
        a, b = root[i], root[j]
        root = [a if r == b else r for r in root]
    return len(set(root))


same = all(strengths_left(8, M) == parts(8, M) for M in
           [[tuple(rng.choice(8, 2, replace=False)) for _ in range(rng.integers(0, 12))] for _ in range(300)])
check("one free strength for each connected group of kinds, whatever the net of meetings", same, "300 random nets of 8 kinds")

# ---------------------------------------------------------------- 3
print("--- 3. Two alike things, inner labels ---")


def shell(m2, top):
    A = [(e, x, y, z) for e in range(1, top+1) for x, y, z in product(range(-top, top+1), repeat=3) if e*e-x*x-y*y-z*z == m2]
    groups = {}
    for i, j in combinations(range(len(A)), 2):
        groups.setdefault(tuple(np.add(A[i], A[j])), []).append((i, j))
    hits = [(g[0], h) for g in groups.values() for h in g[1:]]
    return np.array(A), hits


sig = [np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1])]
swap = np.eye(4)[[0, 2, 1, 3]]


def kept(T, m2=1, top=5):           # how many tables D(p) (hermitian 2 x 2 at each p) are kept by all collisions with amplitude T?
    P, hits = shell(m2, top)
    left = [T@np.kron(s, np.eye(2)) for s in sig], [T@np.kron(np.eye(2), s) for s in sig]
    right = [np.kron(s, np.eye(2))@T for s in sig], [np.kron(np.eye(2), s)@T for s in sig]
    vec = lambda M: np.concatenate([M.real.ravel(), M.imag.ravel()])
    L = [np.array([vec(M) for M in side]).T for side in left]
    R = [np.array([vec(M) for M in side]).T for side in right]
    n = 4*len(P)
    G = np.zeros((n, n))
    for (i, j), (k, l) in hits:
        row = np.zeros((32, n))
        for at, block in ((i, L[0]), (j, L[1]), (k, -R[0]), (l, -R[1])):
            row[:, 4*at:4*at+4] += block
        use = [i, j, k, l]
        cols = np.concatenate([np.arange(4*a, 4*a+4) for a in use])
        sub = row[:, cols]
        G[np.ix_(cols, cols)] += sub.T@sub
    w, V = np.linalg.eigh(G)
    K = V[:, w < 1e-9*w[-1]]
    trace_free = K.reshape(len(P), 4, -1)[:, 1:]          # does the trace-free part vary over the shell?
    vary = np.abs(trace_free-trace_free.mean(axis=0)).max()
    return K.shape[1], vary, len(P)


free = shell(1, 5)[0]
base = {}
for name, (a, b) in (("a + b swap", (1., .37+.2j)), ("no swap", (1., 0)), ("singlet only", (.5, -.5)), ("triplet only", (.5, .5))):
    base[name] = kept(a*np.eye(4)+b*swap)
check("for every amplitude a + b (swap), not zero, the kept tables are: 5 numbers (constant, energy, momentum) and 3 constant ones",
      all(v[0] == 8 and v[1] < 1e-8 for v in base.values()),
      f"{base['a + b swap'][2]} momenta; {({k: v[0] for k, v in base.items()})}. No matrix has to be invertible")
spect = kept(np.diag([1., 0, 0, 0]))
U = np.linalg.qr(rng.normal(size=(2, 2))+1j*rng.normal(size=(2, 2)))[0]
UU = np.kron(U, U)
odd = lambda T: np.linalg.norm(UU@T@UU.conj().T-T)
check("Gemini's spectator (only |00> scatters) keeps many more, but it prefers a description of the two alike things, against row U",
      spect[0] == 50 and odd(np.diag([1., 0, 0, 0])) > .1 and odd((np.eye(4)-swap)/2) < 1e-12,
      f"{spect[0]} = 45 + 5 kept tables, one for each momentum; the singlet passes row U and is covered by the check above")
count = {}
for n in (2, 3, 4):                 # all operators on a pair that look the same in every common description
    Us = [np.linalg.qr(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))[0] for _ in range(3)]
    A = np.vstack([np.kron(np.kron(u, u), np.eye(n*n))-np.kron(np.eye(n*n), np.kron(u, u).T) for u in Us])
    count[n] = n**4-np.linalg.matrix_rank(A, tol=1e-9)
check("and a + b (swap) is all that row U allows, for 2, 3 and 4 levels", all(v == 2 for v in count.values()), str(count))
for n in (2, 3, 4):                 # singlet-type channel for n levels: X x 1 - 1 x X keeps the antisymmetric part only if X is a number
    S = np.eye(n*n).reshape(n, n, n, n).transpose(1, 0, 2, 3).reshape(n*n, n*n)
    A = (np.eye(n*n)-S)/2
    rows = []
    for i, j in product(range(n), repeat=2):
        X = np.zeros((n, n))
        X[i, j] = 1
        rows.append(((np.kron(X, np.eye(n))-np.kron(np.eye(n), X))@A).ravel())
    count[n] = n*n-np.linalg.matrix_rank(np.array(rows))
check("the same for n levels when only the antisymmetric states scatter", all(v == 1 for v in count.values()), "so D(p1) = D(p2) up to a number")

print("--- 4. Constant tables ---")
print("     On paper (Astra, turn 2): on constant tables the moves act as a finite, length-preserving representation, so trivially.")
print("     So constant tables look the same to all who move, the half turn changes their sign, and they are zero.")
print(f"\nALL {len(checks)} CHECKS PASS")
