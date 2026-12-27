"""Sprint 22, turn 1 (Opus). Row flow (and step 5 of row cone): totals of another kind, such as summed inner spins.

The rows exclude them because "things that can be compared can trade speed whatever their inner states are", by the
strong use of Law 1. Is that needed?
1. The inner spin of a moving thing as a table with directions: it passes the shift, the half turn and the boost.
2. One collision is enough. If the amplitude is not zero at one pair of angles, it misses no inner state at all.
3. Collisions of A and B, and of A with its own kind: which totals are kept? Energy-momentum only.
4. In Newton's world the summed inner spin survives. How the defect grows with speed.
5. The exceptions: straight ahead, and at the same speed.

Run: python -B -X utf8 -W error verification/probes_opus/s22_t001_flow_totals.py
"""
from itertools import combinations

import numpy as np
from scipy.linalg import expm

rng = np.random.default_rng(224)
checks = []


def check(label, ok, detail=""):
    if not ok:
        raise AssertionError(f"FAILED: {label} [{detail}]")
    checks.append(label)
    print(f"[PASS] {label}  [{detail}]")


sig = [np.array(m, complex) for m in ([[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]])]
eta = np.diag([1., -1, -1, -1])
I2 = np.eye(2)
planes = list(combinations(range(4), 2))
g0 = np.kron(sig[2], I2)
gam = [g0]+[np.kron(1j*sig[1], s) for s in sig]
g5 = 1j*gam[0]@gam[1]@gam[2]@gam[3]
assert all(np.allclose(gam[a]@gam[b]+gam[b]@gam[a], 2*eta[a, b]*np.eye(4)) for a in range(4) for b in range(4))


def boost_to(p, m):                 # standard boost taking (m, 0) to p
    e, v = p[0], p[1:]
    B = np.eye(4)
    B[0, 0], B[0, 1:], B[1:, 0] = e/m, v/m, v/m
    B[1:, 1:] += np.outer(v, v)/(m*(e+m))
    return B


def u(p, m):                        # two columns: inner spin up and down along axis 3, in the thing's own frame
    slash = p[0]*gam[0]-sum(a*g for a, g in zip(p[1:], gam[1:]))
    return (slash+m*np.eye(4))@np.vstack([I2, 0*I2])/np.sqrt(p[0]+m)


def spin_table(p, m, a, b, S=None):
    """z^{mu nu}(p): a x (inner spin tensor) + b x (its dual), matrices on the inner states."""
    S = S or [s/2 for s in sig]
    n = len(S[0])
    full = np.zeros((4, 4, n, n), complex)
    for i in range(3):
        j, k = (i+1) % 3+1, (i+2) % 3+1
        full[j, k], full[k, j] = a*S[i], -a*S[i]
        full[0, i+1], full[i+1, 0] = b*S[i], -b*S[i]
    B = boost_to(p, m)
    return np.einsum("ma,nb,abxy->mnxy", B, B, full)


def arrow(p, m, f, g, S=None):      # f p^mu + g x (inner spin as an arrow)
    S = S or [s/2 for s in sig]
    n = len(S[0])
    rest = np.zeros((4, n, n), complex)
    for i in range(3):
        rest[i+1] = g*S[i]
    return np.einsum("ma,axy->mxy", boost_to(p, m), rest)+f*p[:, None, None]*np.eye(n)


# ---------------------------------------------------------------- 1
print("--- 1. What the inner spin passes ---")


def random_move():
    w = np.zeros((4, 4))
    for a, b in planes:
        c = rng.normal()*.6
        w[a, b], w[b, a] = c, (c if a == 0 else -c)
    return expm(w), w


def on_dirac(w):                    # the same move on four-component states
    low = w@np.linalg.inv(eta)      # w^{mu nu}
    X = sum((eta@low@eta)[a, b]*(gam[a]@gam[b]-gam[b]@gam[a])/8 for a in range(4) for b in range(4))
    return expm(X)


worst = 0
for _ in range(20):
    L, w = random_move()
    D = on_dirac(w)
    for a in range(4):              # conventions: D^-1 gamma^a D = L^a_b gamma^b
        assert np.allclose(np.linalg.inv(D)@gam[a]@D, sum(L[a, b]*gam[b] for b in range(4)))
    p3, m = rng.normal(size=3), 1.3
    p = np.concatenate([[np.sqrt(m*m+p3@p3)], p3])
    q = L@p
    ub = u(q, m).conj().T@g0/(2*m)
    Wig = ub@D@u(p, m)              # turn of the inner states that goes with the move
    assert np.allclose(Wig@Wig.conj().T, I2)
    a, b = .7, -1.2
    z, zq = spin_table(p, m, a, b), spin_table(q, m, a, b)
    left = np.einsum("yx,mnyz,zw->mnxw", Wig.conj(), zq, Wig)
    worst = max(worst, np.abs(left-np.einsum("ma,nb,abxy->mnxy", L, L, z)).max())
check("a total of inner spins is a table with directions that looks the same to all who move", worst < 1e-10, f"defect {worst:.0e}")
B1 = expm(.8*np.array([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]))
turn = np.diag([1., -1, 1, -1])     # half a turn about axis 2, which lies in the cut (cut: axes 2 and 3)
e01 = np.zeros((4, 4))
e01[0, 1], e01[1, 0] = 1, -1
check("its part along the boost (01) is left alone by that boost, changes sign in a half turn, and shifts do not touch it",
      np.allclose(B1@e01@B1.T, e01) and np.allclose(turn@e01@turn.T, -e01),
      "so lines 2, 4, 5, 6 of the proof of flow let it pass, as s4/5 section 3 says; only collisions (or the state itself) stop it")

# ---------------------------------------------------------------- 2
print("--- 2. One collision is enough ---")


def closure_size(gens):             # dimension of the Lie algebra that these matrices generate (over the reals, times i)
    basis = []

    def push(x):
        v = np.concatenate([x.real.ravel(), x.imag.ravel()])
        for b in basis:
            v = v-b*(b@v)
        if np.linalg.norm(v) > 1e-7:
            basis.append(v/np.linalg.norm(v))
            return True
        return False
    todo = [1j*g/np.linalg.norm(g) for g in gens if np.linalg.norm(g) > 1e-12]
    live = []
    for g in todo:
        if push(g):
            live.append(g)
    i = 0
    while i < len(live):
        for j in range(len(live)):
            c = live[i]@live[j]-live[j]@live[i]
            if np.linalg.norm(c) > 1e-9 and push(c/np.linalg.norm(c)):
                live.append(c/np.linalg.norm(c))
        i += 1
    return len(basis)


def spin(n):
    j = (n-1)/2
    m = j-np.arange(n)
    up = np.diag(np.sqrt(j*(j+1)-m[1:]*(m[1:]+1)), 1)
    return [(up+up.T)/2+0j, (up-up.T)/2j, np.diag(m).astype(complex)]


def onshell(m, v):
    return np.concatenate([[np.sqrt(m*m+v@v)], v])


sizes = {}
for n1, n2 in ((2, 2), (2, 3), (3, 3), (4, 2)):
    S1, S2 = spin(n1), spin(n2)
    for label, kind in (("table", spin_table), ("arrow", arrow)):
        got = set()
        for _ in range(4):
            p1, p2 = onshell(1., rng.normal(size=3)), onshell(1.7, rng.normal(size=3))
            c1, c2 = rng.normal(size=2), rng.normal(size=2)
            if label == "arrow":
                c1[0] = c2[0] = 0
            t1, t2 = kind(p1, 1., *c1, S1), kind(p2, 1.7, *c2, S2)
            idx = planes if label == "table" else [(a,) for a in range(4)]
            got.add(closure_size([np.kron(t1[i], np.eye(n2))+np.kron(np.eye(n1), t2[i]) for i in idx]))
        sizes[label, n1, n2] = got
check("the components of such a total, for two things with different speeds, generate ALL separate turns of both inner states",
      all(v == {6} for v in sizes.values()), "size 6 = 3 + 3, for 2x2, 2x3, 3x3 and 4x2 levels, tables and arrows")
print("     On paper: if M z(before) = z(after) M for all components, the states that M sends to zero are kept by all z.")
print("     The z generate everything, so M = 0 or M misses nothing. 'Whatever their inner states' is a result, not a premise.")


def cm(mA, mB, k, th, ph=0.):
    e = np.array([0, 0, 1.])
    d = np.array([np.sin(th)*np.cos(ph), np.sin(th)*np.sin(ph), np.cos(th)])
    return onshell(mA, k*e), onshell(mB, -k*e), onshell(mA, k*d), onshell(mB, -k*d)


def amp(kind, p1, p2, p3, p4, mA, mB, same=False):
    """2 -> 2 amplitude as a matrix from the inner states of (1, 2) to those of (3, 4)."""
    def line(G, a, ma, b, mb):
        return u(b, mb).conj().T@g0@G@u(a, ma)
    V = {"scalar": [(np.eye(4), np.eye(4), 1)], "pseudo": [(g5, g5, 1)],
         "vector": [(gam[a], gam[a], eta[a, a]) for a in range(4)],
         "axial": [(gam[a]@g5, gam[a]@g5, eta[a, a]) for a in range(4)]}[kind]
    prop = lambda q: 1/(q@eta@q-.3**2)
    M = sum(s*np.kron(line(X, p1, mA, p3, mA), line(Y, p2, mB, p4, mB)) for X, Y, s in V)*prop(p1-p3)
    if same:                        # identical things: the crossed way too, with a minus sign
        N = sum(s*np.kron(line(X, p1, mA, p4, mA), line(Y, p2, mB, p3, mB)) for X, Y, s in V)*prop(p1-p4)
        ex = np.eye(4)[[0, 2, 1, 3]]
        M = M-ex@N
    return M


p1, p2, p3, p4 = cm(1., 1.7, .8, 1.1, .4)
sv = {k: np.linalg.svd(amp(k, p1, p2, p3, p4, 1., 1.7), compute_uv=False) for k in ("scalar", "vector", "axial")}
print("     sizes of real amplitudes on the four inner states:", {k: [round(float(x/v[0]), 3) for x in v] for k, v in sv.items()})

# ---------------------------------------------------------------- 3
print("--- 3. Which totals are kept in real collisions? ---")


def kept(kind_of_total, process, forces, energies=(.3, .8, 2.), angles=(.5, 1.1, 2.3)):
    """Solve M z(before) = z(after) M for the free numbers in z. Returns how many solutions there are."""
    same = process == "AA"
    mA, mB = 1., (1. if same else 1.7)
    unknown = 2 if same else 4
    rows = []
    for k in energies:
        for th in angles:
            p1, p2, p3, p4 = cm(mA, mB, k, th, .4)
            M = sum(c*amp(f, p1, p2, p3, p4, mA, mB, same) for f, c in forces)
            cols = []
            for i in range(unknown):
                c = np.eye(unknown)[i]
                a, b = (c, c) if same else (c[:2], c[2:])
                t = [kind_of_total(p, m, *x) for p, m, x in ((p1, mA, a), (p2, mB, b), (p3, mA, a), (p4, mB, b))]
                idx = planes if t[0].ndim == 4 else [(j,) for j in range(4)]
                D = [np.kron(t[0][j], I2)+np.kron(I2, t[1][j]) for j in idx]
                E = [np.kron(t[2][j], I2)+np.kron(I2, t[3][j]) for j in idx]
                cols.append(np.concatenate([(M@x-y@M).ravel() for x, y in zip(D, E)]))
            rows.append(np.array(cols).T)
    A = np.vstack(rows)
    A = np.vstack([A.real, A.imag])
    s = np.linalg.svd(A, compute_uv=False)
    return unknown-int((s > 1e-9*max(s[0], 1e-6)).sum())


res = {}
for proc in ("AB", "AA"):
    for name, F in (("scalar", [("scalar", 1)]), ("vector", [("vector", 1)]), ("pseudo", [("pseudo", 1)]),
                    ("mixed", [("scalar", .4), ("vector", 1), ("axial", .7)])):
        res[proc, name] = (kept(spin_table, proc, F), kept(arrow, proc, F))
check("tables: nothing is kept. Arrows: one number, the same f for both. For every force, A with B and A with its own kind",
      all(v == (0, 1) for v in res.values()), str({f"{a} {b}": v for (a, b), v in res.items()}))
one = {name: kept(spin_table, "AB", [(name, 1)], (.8,), (1.1,)) for name in ("scalar", "vector", "axial")}
check("a single energy and a single angle is enough to exclude the tables", all(v == 0 for v in one.values()), str(one))

# ---------------------------------------------------------------- 4
print("--- 4. Newton's world ---")
speeds = np.array([.4, .2, .1, .05, .025])
defect = []
for v in speeds:
    p1, p2, p3, p4 = cm(1., 1.7, v, 1.1, .4)
    M = amp("scalar", p1, p2, p3, p4, 1., 1.7)
    t = [spin_table(p, m, 1, 0) for p, m in ((p1, 1.), (p2, 1.7), (p3, 1.), (p4, 1.7))]
    D = [np.kron(t[0][j], I2)+np.kron(I2, t[1][j]) for j in planes[3:]]
    E = [np.kron(t[2][j], I2)+np.kron(I2, t[3][j]) for j in planes[3:]]
    defect.append(max(np.abs(M@x-y@M).max() for x, y in zip(D, E))/np.abs(M).max())
pw = np.log(np.array(defect[:-1])/np.array(defect[1:]))/np.log(2)
check("at low speed the summed inner spin is kept in collisions that ignore spin; the defect grows like (v/c)^2",
      abs(pw[-1]-2) < .02 and defect[-1] < 1e-3, f"defect {[float(f'{x:.1e}') for x in defect]}, powers {np.round(pw, 3).tolist()}")

# ---------------------------------------------------------------- 5
print("--- 5. Exceptions ---")
ahead = kept(spin_table, "AB", [("scalar", 1)], (.3, .8, 2.), (0.,))
S = spin(2)
p = onshell(1., np.array([.3, -.2, .9]))
t = spin_table(p, 1., .7, -.4)
together = closure_size([np.kron(t[i], I2)+np.kron(I2, t[i]) for i in planes])
check("straight ahead a scalar force keeps all tables, and two things with the same speed have only their common turns",
      ahead == 4 and together == 3, "so a collision that hands over momentum is needed, and 0i with H supplies one for every kind")
print(f"\nALL {len(checks)} CHECKS PASS")
