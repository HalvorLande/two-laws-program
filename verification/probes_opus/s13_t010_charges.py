"""Sprint 13, turn 10 (Opus). G2b: what rows 9 and 13 keep in a finite room, without Guido and Longo and without reach for cones.

Charges are carried by fields here (even and odd questions). That is an input.
Part 1  J turns every charge round, exactly.                      Input: neutral empty state, full support on both sides.
Part 2  Equal energies up to the error of the half turn.          Input: the law under the flow. A bit of charge in the energy breaks it.
Part 3  Mirror-positive rooms: J is the mirror exactly.           Input: a mirror form of the energy. No limit.
Part 4  Exchange and full turn: the error is 0 or 2.              Input: a half turn that swaps the sides.
Part 5  Charges as maps of the side's questions: only d = 1 exists in a finite room.

Run:  python -B -X utf8 -W error s13_t010_charges.py [seed]
"""
import sys

import mpmath as mp
import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []
pi = np.pi


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


cg = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)


def mirror(X):
    """state X (side x rest), full rank. J Y = V Y^+ V with X = |X^+| V"""
    u, s, vh = np.linalg.svd(X)
    V = u @ vh
    return (lambda Y: V @ Y.conj().T @ V), s, u, vh


print("--- 1. Every charge has a partner")
w1 = w2 = 0.
for _ in range(100):
    dims = rng.integers(1, 4, size=4)
    qs = np.repeat([-1, 0, 1, 3], dims)                                  # charges of the side. No symmetry between q and -q
    n = len(qs)
    X = np.where(np.equal.outer(qs, qs), cg(n, n), 0)                    # rest carries -q
    X /= np.linalg.norm(X)
    J, s, u, vh = mirror(X)
    A = cg(n, n)
    half = lambda Y: (u * s) @ u.conj().T @ Y @ (vh.conj().T / s) @ vh   # Dl^(1/2)
    w1 = max(w1, np.linalg.norm(J(half(A @ X)) - A.conj().T @ X) / np.linalg.norm(A) / (s[0] / s[-1]))
    Q = lambda Y: qs[:, None] * Y - Y * qs[None, :]
    Y = cg(n, n)
    w2 = max(w2, np.linalg.norm(J(Q(J(Y))) + Q(Y)) / np.linalg.norm(Y))
check("J Q J = -Q exactly, in 100 random neutral rooms whose sides have no symmetry between q and -q", w1 < 1e-9 and w2 < 1e-9, f"{w2:.0e}")
print("     So each charge q comes with -q, equally often. No cones, no boosts, no limit.")

print("--- 2. Equal energy")


def dirac(N, m, r):
    """ring of N cells, two components. r (1 - cos k) treats particle and hole differently and leaves the empty state alone"""
    k, n = 2 * pi * (np.arange(N) + .5) / N, np.arange(N)
    i = np.subtract.outer(n, n)
    ph = np.exp(1j * np.outer(n, k)) / N
    line = lambda f: np.where(i >= 0, 1, -1) * (ph @ f)[i % N]
    a, b = np.sin(k), m + 1 - np.cos(k)
    e = np.hypot(a, b)
    s1, s3 = np.array([[0, 1], [1, 0]]), np.diag([1, -1])
    h = np.kron(s1, line(a)) + np.kron(s3, line(b)) + np.kron(np.eye(2), line(r * (1 - np.cos(k))))
    return h, (np.eye(2 * N) - np.kron(s1, line(a / e)) - np.kron(s3, line(b / e))) / 2


def energies(N, xi, r, mu=0., damp=4.):
    h, E = dirac(N, 1 / xi, r)
    h = h - mu / xi * np.eye(2 * N)                                      # H - mu Q: same empty state, still H >= 0 for |mu| < 1
    A = np.r_[0:N // 2, N:N + N // 2]
    lam, U = np.linalg.eigh(E[np.ix_(A, A)])
    lam = np.clip(lam, 1e-16, 1 - 1e-16)
    kk = np.log((1 - lam) / lam)
    x = np.arange(N // 2) + .5
    u = np.concatenate([np.exp(-(np.log(x / xi) - .5) ** 2 / .5) / np.sqrt(x), 0 * x])
    g = U.conj().T @ u * np.exp(-kk ** 2 / (2 * damp ** 2))
    F = np.eye(2 * N) - E

    def wide(c):
        v = np.zeros(2 * N, complex)
        v[A] = U @ c
        return v
    v, f, c = F @ wide(g), E @ wide(np.exp(kk / 2) * g), F @ wide(np.exp(-kk / 2) * g)
    nn = np.vdot(v, v).real
    p, pt = np.vdot(v, h @ v).real / nn, -np.vdot(f, h @ f).real / nn
    X = np.vdot(c, h @ F @ wide(np.exp(kk / 2) * g)) / nn
    return p * xi, pt * xi, abs(X + pt) * xi, abs(X + p) * xi            # in units of the mass


tab = [(xi, *energies(16 * xi, xi, 1.)) for xi in (8, 16, 32, 64)]
for xi, p, pt, l, s in tab:
    print(f"     1/mass = {xi:2d} steps: energy {p:.4f}, of the mirror state {pt:.4f}. Leak {l:.4f}, law off by {s:.4f}")
check("|E(psi) - E(J psi)| <= leak + error of the half turn, for a grid on which particle and hole differ", all(abs(p - pt) <= l + s + 1e-12 for _, p, pt, l, s in tab))
gaps = [abs(p - pt) for _, p, pt, _, _ in tab]
check("The difference falls with the step", gaps[0] > gaps[1] > gaps[2] > gaps[3] and gaps[3] < .3 * gaps[0], ", ".join(f"{g:.3f}" for g in gaps))
z, y = energies(1024, 64, 0.), energies(1024, 64, 0., mu=.3)
check("Mix charge into the energy, H - mu Q. Empty state, J, H >= 0 and leak are as before. The energies differ by 2 mu", abs(y[2] - z[2]) < 1e-9 and abs(y[1] - y[0] - .6) < 1e-9 and abs(z[1] - z[0]) < 1e-9, f"leak {y[2]:.1e}, difference {y[1] - y[0]:.3f}")
check("Only the law under the flow sees it. So that law is what makes the masses equal", y[3] > .59, f"law off by {y[3]:.3f}, before {z[3]:.4f}")

print("--- 3. Rooms where the mirror is exact")


def fock(n):
    a, zz, out = np.array([[0, 1], [0, 0.]]), np.diag([1, -1.]), []
    for j in range(n):
        o = np.eye(1)
        for i in range(n):
            o = np.kron(o, zz if i < j else a if i == j else np.eye(2))
        out.append(o)
    return out


def room(n, wrap, V, t2=0., even=True):
    """ring of n places with random hops, random repulsion and random fields. Mirror x -> n-1-x with particle <-> hole"""
    c, h, D = fock(n), n // 2, 2 ** n
    t, v, f = rng.uniform(.5, 1.5, n), V * rng.uniform(.5, 1.5, n), rng.uniform(-.4, .4, n)
    if even:
        for j in range(h):
            t[n - 2 - j], v[n - 2 - j], f[n - 1 - j] = t[j], v[j], -f[j]
    nq = [q.T @ q - .5 * np.eye(D) for q in c]
    H = sum(f[j] * nq[j] + v[j] * nq[j] @ nq[(j + 1) % n] for j in range(n))
    for j in range(n):
        for d, w in ((1, -t[j]), (2, t2)):
            o = w * (wrap if j + d >= n else 1) * c[j].T @ c[(j + d) % n]
            H = H + o + o.T
    e, vec = np.linalg.eigh(H)
    H = H - e[0] * np.eye(D)
    J, s, *_ = mirror(vec[:, 0].reshape(2 ** h, 2 ** h))
    M = np.array([J(x.reshape(2 ** h, 2 ** h)).ravel() for x in np.eye(D)]).T
    Q = sum(nq)
    off = np.linalg.norm(M @ H @ M.T - H, 2) / np.linalg.norm(H, 2)
    ladder = [np.linalg.eigvalsh(H[np.ix_(i, i)]) for i in ([k for k in range(D) if round(Q[k, k]) == q] for q in (1, -1))]
    return s[-1], off, np.linalg.norm(M @ Q @ M.T + Q), np.max(abs(ladder[0] - ladder[1])), e[1] - e[0]


good = [room(n, w, V) for n, w in ((4, -1), (6, 1), (8, -1)) for V in (0., 1., 3.)]
check("Hops and repulsion that are their own mirror image: J H J = H exactly, with interactions, 4 to 8 places", max(r[1] for r in good) < 1e-10 and max(r[3] for r in good) < 1e-9 and min(r[0] for r in good) > 1e-6, f"largest error {max(r[1] for r in good):.0e}, all levels of charge 1 and -1 agree to {max(r[3] for r in good):.0e}")
poor = [room(8, -1, 1., even=False), room(8, -1, 1., t2=.3)]
check("Without a mirror image, or with hops by two: J does not keep the energy. The charges still pair", min(r[1] for r in poor) > .02 and max(r[2] for r in poor) < 1e-9 and min(r[3] for r in poor) > .02, "; ".join(f"off by {r[1]:.2f}, levels by {r[3]:.2f}" for r in poor))

print("--- 4. Exchange and the full turn")


def half_turn(n, sg):
    """R c_i+ R^-1 = c_(i+n)+, then c_(i+n)+ -> sg c_i+. So R^2 = sg on one particle"""
    c, D = fock(2 * n), 4 ** n
    img = [c[i + n].T for i in range(n)] + [sg * c[i].T for i in range(n)]
    R = np.zeros((D, D))
    for b in range(D):
        v = np.zeros(D)
        v[0] = 1
        for i in reversed(range(2 * n)):
            if b >> (2 * n - 1 - i) & 1:
                v = img[i] @ v
        R[:, b] = v
    return R


worst, dist = 0., {1: [], -1: []}
for n in (1, 2, 3):
    D = 4 ** n
    G = np.array([(-1.) ** bin(b).count("1") for b in range(D)])
    for sg in (1, -1) if n > 1 else (-1,):                               # n = 1, +1: R W = W leaves no full support
        R = half_turn(n, sg)
        for _ in range(5):
            X = cg(D) * (G > 0)
            X = X + R @ X                                                # even, R X = X (R^2 = 1 on even states)
            J, s, *_ = mirror(X.reshape(2 ** n, 2 ** n))
            Jv = lambda v: J(v.reshape(2 ** n, 2 ** n)).ravel()
            v = cg(D)
            worst = max(worst, np.linalg.norm(R @ Jv(R.T @ Jv(v)) - G * v) / np.linalg.norm(v))       # J' J = (-1)^F, J' = mirror of the other side
            o = cg(D) * (G < 0)
            o /= np.linalg.norm(o)
            dist[sg].append(np.linalg.norm(Jv(R @ Jv(o)) - R.T @ o))
check("For any room with a half turn R that swaps the sides: J of one side times J of the other = +1 on even and -1 on odd states. Exactly", worst < 1e-8, f"25 random rooms, {worst:.0e}")
check("So 'J turns the half turn round' is wrong by 0 if a full turn gives -1 on odd states, and by 2 if it gives +1. Nothing between", max(dist[-1]) < 1e-8 and max(abs(q - 2) for q in dist[1]) < 1e-8)
print("     An error below 2 on one single odd state settles the sign.")


def ring_mirror(N, sg):
    """hopping ring, half-filled: J c+(g) W = c(w g) W. w in many digits"""
    mp.mp.dps = 90
    ks = [2 * mp.pi * (n + (0 if sg == 1 else mp.mpf(1) / 2)) / N for n in range(N)]
    row = [sum(mp.cos(q * d) for q in ks if mp.cos(q) > 0) / N for d in range(N)]
    h = N // 2
    E = mp.matrix(N, N)
    for i in range(N):
        for j in range(N):
            E[i, j] = row[i - j] if i >= j else sg * row[i - j + N]
    lam, U = mp.eigsy(E[:h, :h])
    w = E[:, :h] * (U * mp.diag([1 / mp.sqrt(l * (1 - l)) for l in lam]) * U.T) * (mp.eye(N) - E)[:h, :]
    f = lambda M: np.array([[float(M[i, j]) for j in range(M.cols)] for i in range(M.rows)])
    T = np.roll(np.eye(N), 1, axis=0)
    T[0, -1] *= sg
    return f(w), T, np.eye(N) - f(E)


pw = np.linalg.matrix_power
out = []
for N, sg in ((16, -1), (48, -1), (10, 1), (42, 1)):
    w, T, F = ring_mirror(N, sg)
    nrm = lambda M: np.linalg.norm(M @ F, 2)
    out.append((sg, nrm(w @ T @ T - pw(T.T, 2) @ w), nrm(w @ T - T.T @ w), nrm(w @ pw(T, N // 2) - pw(T.T, N // 2) @ w), np.linalg.norm(w.T @ w - F)))
check("Ring: J turns a step of two places round exactly, at any size. A step of one place carries an inner sign and is off by 2", all(o[1] < 1e-9 and abs(o[2] - 2) < 1e-9 and o[4] < 1e-9 for o in out))
check("Ring with -1 on the way round: J turns the half turn round exactly. Ring with +1: off by exactly 2, and the inner sign is why", all(o[3] < 1e-9 if o[0] == -1 else abs(o[3] - 2) < 1e-9 for o in out))

print("--- 5. A hidden label as a map of questions")
for d in (2, 3):
    for size in (6, 60):
        ps = [cg(size, size) for _ in range(d)]
        lhs = sum(np.trace(np.eye(size) - q.conj().T @ q) for q in ps) + np.trace(sum(q @ q.conj().T for q in ps) - np.eye(size))
        assert abs(lhs / size - (d - 1)) < 1e-8
check("d maps with psi_i^+ psi_j = delta_ij and sum psi_i psi_i^+ = 1: over all ways alike the errors add up to d - 1, at any size", True, "identity, checked for random matrices")
out = []
for d, top in ((2, 6), (3, 4), (3, 6)):
    dim = [d ** k for k in range(top + 1)]
    off = np.concatenate([[0], np.cumsum(dim)])
    D = off[-1]
    ps = []
    for i in range(d):
        q = np.zeros((D, D))
        for k in range(top):
            for b in range(dim[k]):
                q[off[k + 1] + i * dim[k] + b, off[k] + b] = 1
        ps.append(q)
    e1 = np.diag(sum(np.eye(D) - q.T @ q for q in ps))                   # both diagonal
    e2 = np.diag(np.eye(D) - sum(q @ q.T for q in ps))
    alike = (abs(e1).sum() + abs(e2).sum()) / D
    x = np.repeat(np.sin(pi * (np.arange(top + 1) + 1) / (top + 2)) ** 4, dim) / np.repeat(dim, dim)
    low = x @ (abs(e1) + abs(e2)) / x.sum()
    out.append((d, top, alike, low))
check("A state that keeps away from the ends of such a tower sees a small error. All ways alike sees at least d - 1", all(o[2] >= o[0] - 1 - 1e-12 for o in out) and out[2][3] < out[1][3] < .2, "; ".join(f"d = {o[0]}, height {o[1]}: {o[2]:.2f} and {o[3]:.3f}" for o in out))
M_ = [m for m in range(1, 60) if mp.factorial(m) < mp.mpf(10) ** 26]
L_ = [m for m in range(1, 200) if mp.mpf(int(np.lcm.reduce(np.arange(1, m + 1, dtype=object)))) < mp.mpf(10) ** 26]
check("Row 9, 'every small motion is M! smaller ones': with steps no finer than 1e-26 this covers M kinds up to a few dozen", M_[-1] == 25 and L_[-1] > 26, f"M! to {M_[-1]}, least common multiple to {L_[-1]}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
