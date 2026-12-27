"""Sprint 19, Turn 7 (Opus). Where matter can answer, the room drops out.

1. The absorbing skin: worst case over ALL boundary flux in 1, 2 and 3 directions.
2. Rounding the skin to whole levels, with charges -1, 0, 1 only.
3. No motion: held energy with free charges against pinned charges, by room size.
4. The bookkeeping of the adaptive reset, on exact states of a ring.
"""
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
from s19_t007_flux_basis import ring, states, hamiltonian, lowest

done = []


def check(label, ok, note=""):
    print("PASS" if ok else "FAIL", label, note, flush=True)
    done.append(bool(ok))


def cube(d, m):
    idx = np.arange(m ** d).reshape((m,) * d)
    a, b = [], []
    for ax in range(d):
        a.append(np.take(idx, range(m - 1), ax).ravel())
        b.append(np.take(idx, range(1, m), ax).ravel())
    skin = np.concatenate([np.take(idx, s, ax).ravel() for ax in range(d) for s in (0, m - 1)])
    return np.concatenate(a), np.concatenate(b), skin


def screened(d, m, h):
    """phi = G B g solves (-Laplace + 1/h^2) phi = inflow, no other flux through the wall."""
    a, b, skin = cube(d, m)
    V = m ** d
    A = np.eye(V) / h ** 2
    np.add.at(A, (a, a), 1)
    np.add.at(A, (b, b), 1)
    np.add.at(A, (a, b), -1)
    np.add.at(A, (b, a), -1)
    B = np.zeros((V, len(skin)))
    B[skin, np.arange(len(skin))] = 1
    return a, b, skin, B, np.linalg.solve(A, B)


# 1. exact worst cases: largest eigenvalue, and largest row norm
print("1. The skin")
scale = {1: lambda h: h, 2: lambda h: h ** 1.5, 3: lambda h: h ** 2 / np.sqrt(1 + np.log(h))}
for d, hs in ((1, (2, 4, 8, 16, 32)), (2, (1, 2, 4, 8)), (3, (1, 2, 4))):
    cost, left = [], []
    for h in hs:
        a, b, skin, B, GB = screened(d, int(4 * h), h)
        cost.append(np.linalg.eigvalsh(B.T @ GB)[-1] / h)
        left.append(np.sqrt((GB ** 2).sum(1)).max() / h ** 2 * scale[d](h))
    print(f"   {d}D: energy/(h sum g^2) {np.round(cost, 3)}  charge * scale {np.round(left, 3)}")
    grow = np.diff(cost)
    check(f"{d}D: energy <= 2.1 h sum g^2, charge falls as stated, and doubling h adds less each time",
          max(cost) < 2.1 and max(left) < 1.35 and np.all(np.diff(grow) < 0))

# 2. rounding: a linear program picks floor or ceiling, charge in {-1,0,1}
print("2. Whole levels")
rng = np.random.default_rng(7)
for d, m, h in ((2, 16, 4.), (3, 8, 2.)):
    a, b, skin, B, GB = screened(d, m, h)
    ok, worst = True, 0
    for trial in range(4):
        g = rng.normal(size=len(skin))
        if trial == 0:
            g = np.zeros(len(skin))
            g[0] = 1
        if trial == 1:
            g = np.ones(len(skin))
        g *= .9 / np.abs(GB @ g / h ** 2).max()
        g = np.trunc(g) if np.abs(np.trunc(g)).max() > 0 else np.sign(g) * (np.abs(g) > .5)
        phi = GB @ g
        w = phi[a] - phi[b]
        lo = np.floor(w)
        V = m ** d
        D = sp.csr_matrix((np.r_[np.ones(len(a)), -np.ones(len(a))],
                           (np.r_[a, b], np.r_[np.arange(len(a)), np.arange(len(a))])),
                          shape=(V, len(a)))
        inflow = B @ g
        r = linprog(2 * lo + 1, A_ub=sp.vstack([D, -D]), b_ub=np.r_[1 + inflow, 1 - inflow],
                    bounds=np.c_[lo, lo + 1], method="highs-ds")
        F = np.rint(r.x)
        q = D @ F - inflow
        ok &= r.success and np.abs(r.x - F).max() < 1e-7 and np.abs(q).max() <= 1
        ok &= (F ** 2).sum() <= (w ** 2).sum() + len(w) / 4 + 1e-9
        worst = max(worst, np.abs(g).max())
    check(f"{d}D cube of side {m}: whole-number flow exists, |charge| <= 1, cost <= skin + 1/4 per link", ok,
          f"(largest flux in {worst:.0f})")


# 3. no motion at all: least sum E^2 with E_l >= n
def least(shape, n, pinned=None):
    d, V = len(shape), int(np.prod(shape))
    x = np.arange(V).reshape(shape)
    one = sp.eye(V, format="csr")
    B = sp.hstack([one - one[np.roll(x, 1, axis=j).ravel(), :] for j in range(d)], format="csr")
    T, nl = max(n + 2, 0 if pinned is None else shape[0] // 2 + 4), d * V
    A = sp.hstack([B, -B] * T, format="csr")
    c = np.repeat(2 * np.arange(T) + 1, 2 * nl).astype(float)
    lo, hi = np.zeros(len(c)), np.ones(len(c))
    lo[[2 * nl * k for k in range(n)]] = 1
    if n:
        hi[[2 * nl * k + nl for k in range(T)]] = 0
    kw = dict(A_ub=sp.vstack([A, -A]), b_ub=np.ones(2 * V)) if pinned is None else dict(A_eq=A, b_eq=pinned)
    r = linprog(c, bounds=np.c_[lo, hi], method="highs", **kw)
    assert r.success
    return round(r.fun)


print("3. No motion: sum E^2 above the lowest, link held at n")
free = {}
for d, Ls in ((2, (4, 8, 12, 16)), (3, (4, 6))):
    free[d] = [[least((L,) * d, n) for n in (1, 2, 3, 4)] for L in Ls]
    print(f"   {d}D free charges, L = {Ls}: {free[d]}")
    check(f"{d}D: free charges, the same number for every room", all(r == free[d][0] for r in free[d]))
pin = []
for L in (4, 8, 12, 16):
    side = (np.indices((L, L))[0] - 1) % L
    q = np.where(side >= L // 2, 1, -1).ravel()
    base = least((L, L), 0, q)
    pin.append([least((L, L), n, q) - base for n in (1, 2, 3, 4)])
print("   2D pinned half-room charges, L = 4, 8, 12, 16:", pin)
check("2D: pinned charges, the free stretch grows with the room",
      [sum(v == 0 for v in r) for r in pin] == sorted(sum(v == 0 for v in r) for r in pin)
      and pin[-1][2] == 0 and pin[0][1] > 0)

# 4. adaptive reset on a ring. Link 0 joins places 0 and 1.
print("4. Bookkeeping of the reset")
N, g2, mass, hop = 7, 1., .4, .7
V, links, faces = ring(N)
E, div = states(V, links, 40)
H = hamiltonian(E, div, faces, g2, mass, hop, 0.).tocsr()
E0, ground = lowest(H)
q = E @ div.T
diag = H.diagonal()
# region of scale R: links within R of link 0, places between them. Boundary links are kept.
scales = (1, 2)
scale_of = np.full(len(E), -1)
for j, R in reversed(list(enumerate(scales))):
    good = (np.abs(E[:, (-R - 1) % N]) <= R) & (np.abs(E[:, R + 1]) <= R)
    scale_of[good] = j
new = E.copy()
label = np.zeros(len(E), np.int64)
touch = np.full(len(E), N)
for j, R in enumerate(scales):
    i = scale_of == j
    ramp = lambda g, s: np.sign(g) * np.maximum(np.abs(g) - s, 0)
    for s in range(1, R + 2):
        new[i, (-R - 1 + s) % N] = ramp(E[i, (-R - 1) % N], s)
        new[i, R + 1 - s] = ramp(E[i, R + 1], s)
    seen = [k % N for k in range(-R - 1, R + 2)]
    label[i] = 1 + j + 10 * ((E[np.ix_(i, seen)] + 7) @ (15 ** np.arange(len(seen))))
    touch[i] = len(seen)
i = scale_of == -1
new[i] = 0
label[i] = -1 - np.arange(i.sum())
newq = new @ div.T
check("the reset keeps the outer flux, puts link 0 at rest, uses charges -1, 0, 1", np.abs(newq).max() <= 1
      and np.all(new[:, 0] == 0) and np.all((new ** 2).sum(1) <= (E ** 2).sum(1)))
newdiag = g2 / 2 * (new ** 2).sum(1) + mass * (newq ** 2).sum(1)
C = H.tocoo()
off = C.row != C.col
row, col, val = C.row[off], C.col[off], C.data[off]
same = label[row] == label[col]
rows = []
for n in (0, 1, 2, 3):
    keep = np.flatnonzero(E[:, 0] >= n) if n else np.arange(len(E))
    e, v = lowest(H[keep][:, keep])
    psi = np.zeros(len(E))
    psi[keep] = v
    p = psi ** 2
    after = p @ newdiag + (psi[row] * val * psi[col])[same].sum()
    allowed = e - p @ (diag - newdiag) + 2 * hop * (p @ touch)
    rows.append((n, e - E0, after - E0, allowed - E0, p @ (E[:, 0] ** 2)))
    print("   held at %d: excess %.4f | after the reset %.4f <= bound %.4f | <E^2> %.3f" % rows[-1])
check("after the reset: above the ground energy, below the bound of the proof",
      all(r[2] > -1e-9 and r[2] <= r[3] + 1e-9 for r in rows))
c1 = max(g2 / 2 * r[4] - 2 * r[1] for r in rows)
check("(g2/2)<E^2> <= 2 excess + a constant", c1 < 1, f"(constant here {c1:.3f})")
print(f"{sum(done)}/{len(done)} checks passed")
raise SystemExit(0 if all(done) else 1)
