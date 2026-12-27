"""Sprint 22, turn 4 (Opus). S2: does the road from cuts to Einstein's equation care about the number of dimensions?

1. Row 7, last step: curvature along all light rays fixes the equation, in every number of dimensions from 2 + 1 on.
2. Row 7b: the extra term of Gauss and Bonnet starts at second order in the curvature and brings a length.
3. Row 5: light rays that leave a cut are focused in the same way for every d.
4. Two dimensions of space: no pull, no ripples. But the total p can still be read, by going round.
5. A single ripple has (d+1)(d-2)/2 inner states: none, 2, 5, 9 for d = 2, 3, 4, 5.

Run: python -B -X utf8 -W error verification/probes_opus/s22_t004_gravity_any_d.py
"""
from itertools import product

import numpy as np
from scipy.linalg import expm, logm

rng = np.random.default_rng(2240)
checks = []


def check(label, ok, detail=""):
    if not ok:
        raise AssertionError(f"FAILED: {label} [{detail}]")
    checks.append(label)
    print(f"[PASS] {label}  [{detail}]")


flat = lambda D: np.diag([-1.]+[1.]*(D-1))

# ---------------------------------------------------------------- 1
print("--- 1. From light rays to the equation ---")
left = {}
for D in range(2, 8):
    iu = np.triu_indices(D)
    rows = []
    for _ in range(4*len(iu[0])):
        n = rng.normal(size=D-1)
        k = np.concatenate([[1.], n/np.linalg.norm(n)])
        rows.append([(1 if i == j else 2)*k[i]*k[j] for i, j in zip(*iu)])
    s, V = np.linalg.svd(np.array(rows))[1:]
    null = V[(s > 1e-9*s[0]).sum():]
    ok = len(null) == 1
    if ok:
        S = np.zeros((D, D))
        S[iu] = null[0]
        S = S+S.T-np.diag(np.diag(S))
        ok = np.allclose(S/S[1, 1], flat(D))
    left[D-1] = ok
check("a symmetric table that vanishes along every light ray is a multiple of the metric, for d = 1 to 6", all(left.values()),
      "so eta R_kk = (2 pi/hbar) T_kk for all k gives G_mn + Lambda g_mn = 8 pi G T_mn whenever d >= 2 (for d = 1 G_mn is zero)")

# ---------------------------------------------------------------- 2
print("--- 2. Gauss and Bonnet ---")


def curvature(D):                   # random tensor with the symmetries of a curvature, all indices down
    A = rng.normal(size=(D,)*4)
    A = A-A.transpose(1, 0, 2, 3)
    A = A-A.transpose(0, 1, 3, 2)
    A = A+A.transpose(2, 3, 0, 1)
    return A-(A+A.transpose(0, 2, 3, 1)+A.transpose(0, 3, 1, 2))/3


def terms(R):                       # Einstein's side and the side of Gauss-Bonnet
    D = len(R)
    g = flat(D)
    up = np.einsum("abcd,ae,bf,cg,dh->efgh", R, g, g, g, g)
    Ric = np.einsum("abcd,ac->bd", R, g)
    RicU = g@Ric@g
    s = np.trace(g@Ric)
    L = s*s-4*np.sum(Ric*RicU)+np.sum(R*up)
    mixed = np.einsum("abcd,be,cf,dh->aefh", R, g, g, g)
    H = 2*(s*Ric-2*Ric@g@Ric-2*np.einsum("acbd,cd->ab", R, RicU)+np.einsum("acde,bcde->ab", mixed, R))-g*L/2
    return Ric-g*s/2, H


size = {D-1: max(np.abs(terms(R)[1]).max()/np.abs(R).max()**2 for R in [curvature(D) for _ in range(5)]) for D in (3, 4, 5, 6)}
check("the extra term is zero for d = 2 and 3, and not for d = 4 and 5", size[2] < 1e-12 and size[3] < 1e-12 and min(size[4], size[5]) > .1,
      str({k: float(f"{v:.1g}") for k, v in size.items()}))
R = curvature(6)
a, b = (np.abs(terms(x*R)[1]).max()/np.abs(terms(x*R)[0]).max() for x in (1, 1e-3))
check("it is of second order in the curvature, so rows cone and 7 (first order) do not see it, and its strength is a length squared",
      abs(b/a-1e-3) < 1e-9, "with that length at the bottom of the window it is (length/size)^2 small: (L) removes it in 7b as it removes R^3 in d = 3")

# ---------------------------------------------------------------- 3
print("--- 3. Focusing of the rays that leave a cut ---")
dev = {}
for d in (2, 3, 4, 5):              # area of a small bundle: J'' = -K J, K symmetric with trace R_kk, d - 1 directions across
    K = rng.normal(size=(d-1, d-1))
    K = (K+K.T)/2
    eps, lam, n = 1e-4, np.linspace(0, 1, 401), 401
    h = lam[1]
    J, P = np.eye(d-1), np.zeros((d-1, d-1))      # from the far end inward
    for _ in range(400):            # leapfrog
        P = P-h/2*eps*K@J
        J = J+h*P
        P = P-h/2*eps*K@J
    dev[d] = (np.linalg.det(J)-1)/(-eps*np.trace(K)/2)
check("loss of area = sum of (distance) x R_kk at first order, for d = 2, 3, 4, 5; the tide (trace-free part) drops out",
      all(abs(v-1) < 1e-3 for v in dev.values()), str({k: round(float(v), 5) for k, v in dev.items()}))

# ---------------------------------------------------------------- 4
print("--- 4. Two dimensions of space ---")
pull = {d: (d-2)/(d-1) for d in range(2, 6)}   # R_00 = 8 pi G rho (d-2)/(d-1) for matter at rest
Dn = {}
for d in range(2, 6):               # the same from the equation itself: R_mn = 8 pi G (T_mn - g_mn T/(d-1))
    T = np.zeros((d+1, d+1))
    T[0, 0] = 1.
    Ric = T-flat(d+1)*np.trace(flat(d+1)@T)/(d-1)
    Dn[d] = Ric[0, 0]
check("matter at rest pulls with the weight (d-2)/(d-1): nothing in two dimensions", all(abs(Dn[d]-pull[d]) < 1e-14 for d in pull) and Dn[2] == 0,
      str({d: round(v, 3) for d, v in pull.items()}))
free = {}
for D in (3, 4):                    # curvature with zero Ricci part: how many independent numbers?
    idx = list(product(range(D), repeat=4))
    basis = np.array([curvature(D).ravel() for _ in range(60)])
    rank_all = np.linalg.matrix_rank(basis, tol=1e-9)
    ric = np.array([np.einsum("abcd,ac->bd", x.reshape((D,)*4), flat(D)).ravel() for x in basis])
    free[D-1] = rank_all-np.linalg.matrix_rank(ric, tol=1e-9)
check("outside matter nothing is left of the curvature for d = 2 (10 numbers for d = 3), so no ripple and no bent cone at any place",
      free == {2: 0, 3: 10}, str({k: int(v) for k, v in free.items()}))
gen = [np.array(m, float) for m in ([[0, 0, 0], [0, 0, 1], [0, -1, 0]], [[0, 0, 1], [0, 0, 0], [1, 0, 0]], [[0, -1, 0], [-1, 0, 0], [0, 0, 0]])]


def round_trip(p):                  # turn of a frame carried once round a body with total p (8 pi G = 1)
    return expm(sum(c*g for c, g in zip(p, gen)))


def read(H):
    X = np.real(logm(H))
    return np.array([X[1, 2], X[0, 2], -X[0, 1]])


def body(m, v):
    g = 1/np.sqrt(1-v@v)
    return np.concatenate([[m*g], m*g*v])


rows = []
for s in (1e-1, 1e-2, 1e-3):
    p, q = body(s, np.array([.3, -.2])), body(1.7*s, np.array([-.5, .1]))
    tot = read(round_trip(p)@round_trip(q))
    rows.append(np.abs(tot-p-q).max()/np.abs(p+q).max())
boosted = expm(.6*np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0.]]))
p = body(.05, np.array([.3, -.2]))
covariant = np.abs(read(boosted@round_trip(p)@np.linalg.inv(boosted))-boosted@p).max()
check("still the total energy and momentum can be read outside, by carrying a frame round the body; it adds up at first order",
      covariant < 1e-10 and rows[2] < 1e-3 and abs(np.log10(rows[1]/rows[2])-1) < .05,
      f"error of adding: {[float(f'{x:.1e}') for x in rows]} for 8 pi G m = 0.1, 0.01, 0.001")
print("     On paper: rows H, D, J, G, 5, 6, 7 need d >= 2 only. In d = 2 rows cone and 7b say nothing about ripples: there are none.")

# ---------------------------------------------------------------- 5
print("--- 5. The one elementary thing that gravity itself brings ---")
levels = {}
for d in range(2, 8):               # states of a massless ripple: symmetric trace-free tables on d - 1 directions
    n = d-1
    B = []
    for i in range(n):
        for j in range(i, n):
            E = np.zeros((n, n))
            E[i, j] = E[j, i] = 1
            B.append((E-np.eye(n)*np.trace(E)/n).ravel())
    levels[d] = int(np.linalg.matrix_rank(np.array(B), tol=1e-9))
check("a ripple of space has 0, 2, 5, 9, 14, 20 inner states for d = 2 to 7: a single yes-or-no for d = 3 only",
      levels == {d: (d+1)*(d-2)//2 for d in range(2, 8)} and [d for d in levels if levels[d] == 2] == [3],
      "light has d - 1. So from d = 3 on a world with gravity is never a world without spin")
print(f"\nALL {len(checks)} CHECKS PASS")
