"""Sprint 18, turn 4 (Opus). F3b: exchange, turning and 'one to a state' in a finite room, without sector theory.

R = half a turn, exact on the room, R W = W, takes a side to the other side. G = +-1 counts odd things. Odd things on the two sides anticommute.
Exact in every such room:     G = R J R^-1 J     (Sprint 13, lemma C, in this form)
So                            |(R^2 - G) phi| = |(R - J R^-1 J) phi|.
If phi is of one kind (R^2 = eta, G = sig, both +-1) the right side is 0 or 2. An error below 2 is enough: then eta = sig with NO error.
What is needed from outside: b_th = turning by angle th (generator Lz, acting on questions), with
   e1 = |b_pi(C) W - R C R^-1 W|  (the lattice turns packets almost evenly), the same for the image, and
   e2 = |(J b_-pi(JCJ) J - b_pi(C)) W|   (J reverses the sense of turning).            Then |(R^2 - G) phi| <= 2 e1 + e2.
Two packets: with C' = R C R^-1 on the far side,  R (C C' W) = eta sig (C C' W).

Part 1  A small room with forces, all exact.   Part 2  Free Dirac field in 2+1 on a lattice: e1, e2, and the wrong lift.
Part 3  Three dimensions against two.           Part 4  Exchange by hopping, exact, in a finite 2+1 room with fractional exchange.
Part 5  One to a state: a bound with forces, for composite odd things.

Run:  python -B -X utf8 -W error s18_t004_exchange.py [seed]
"""
import sys
from functools import reduce

import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh, expm_multiply

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
pi = np.pi
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. Room with forces: 8 odd modes, 4 on each side, D = 256. Mode j + 4 is mode j after half a turn")
Z, A0, I2 = np.diag([1., -1.]), np.array([[0, 1.], [0, 0]]), np.eye(2)
c = [reduce(np.kron, [Z] * j + [A0] + [I2] * (7 - j)) for j in range(8)]
N_ = [x.T @ x for x in c]
Gam = reduce(np.kron, [Z] * 8)


def second(u):
    """the unitary on the room for the one-body unitary u, u -> c+(f) goes to c+(u f), empty register kept"""
    w, v = np.linalg.eig(u)
    v, _ = np.linalg.qr(v)
    w = np.diag(v.conj().T @ u @ v)
    d = [sum(v[i, j].conj() * c[i] for i in range(8)) for j in range(8)]
    out = np.eye(256, dtype=complex)
    for j in range(8):
        out = out @ (np.eye(256) + (w[j] - 1) * d[j].conj().T @ d[j])
    return out


def jmap(W):
    """J for the side of the first 4 modes: J (A W) = Dl^(1/2) A+ W"""
    u, s, vh = np.linalg.svd(W.reshape(16, 16))
    P = u @ vh
    return (lambda v: (P @ v.reshape(16, 16).conj().T @ P).ravel()), s.min()


dev, two = [], []
for lift, name in ((1j, "R^2 = -1 on odd things"), (1., "R^2 = +1 on odd things")):
    s = np.diag([1, 1, -1, -1]).astype(complex)                           # spin part, two modes of each kind
    r = np.block([[np.zeros((4, 4)), lift * s], [lift * s, np.zeros((4, 4))]])
    U = second(r)
    h = rng.normal(size=(8, 8)) + 1j * rng.normal(size=(8, 8))
    h = h + h.conj().T
    h = (h + r @ h @ r.conj().T) / 2
    v = rng.uniform(0, 1.5, (8, 8))
    H = sum(h[i, j] * c[i].T @ c[j] for i in range(8) for j in range(8)) + sum(v[i, j] * (N_[i] @ N_[j]) for i in range(8) for j in range(i))
    H = (H + U @ H @ U.conj().T) / 2 + 4 * np.linalg.matrix_power(sum(N_) - 4 * np.eye(256), 2)   # half filled: only then can both sides have full support
    E, V = np.linalg.eigh(H)
    W = V[:, 0]
    ph = np.vdot(W, U @ W)
    U = U / ph                                                            # so that R W = W
    ga = np.vdot(W, Gam @ W).real
    J, smin = jmap(W)
    x = rng.normal(size=256) + 1j * rng.normal(size=256)
    dev.append(np.linalg.norm(U @ J(U.conj().T @ J(x)) - ga * Gam @ x) / np.linalg.norm(x))
    f = np.array([1, .3, 0, 0, 0, 0, 0, 0])
    C = sum(f[i] * c[i].T for i in range(8)) @ (np.eye(256) - .4 * N_[2])
    Cp = U @ C @ U.conj().T
    phi = C @ W
    eta = np.vdot(phi, U @ U @ phi) / np.vdot(phi, phi)
    pair = C @ Cp @ W
    two.append((eta, np.linalg.norm(U @ pair + eta * pair) / np.linalg.norm(pair), np.linalg.norm(U @ phi - J(U.conj().T @ J(phi))) / np.linalg.norm(phi), E[1] - E[0], smin, name))
    print(f"     {name}: eta = {eta.real:+.4f}{eta.imag:+.4f}i, |(R - J R^-1 J) phi|/|phi| = {two[-1][2]:.4f}, two packets: |R pair - eta sig pair| = {two[-1][1]:.0e}")
check("G = R J R^-1 J in a room with forces, for either lift of the half turn", max(dev) < 1e-6 and min(t[4] for t in two) > 1e-6, f"{max(dev):.0e}, smallest Schmidt weight {min(t[4] for t in two):.0e}")
check("The defect is 0 for spin one half and 2 for a turn that squares to +1: nothing between", two[0][2] < 1e-6 and abs(two[1][2] - 2) < 1e-6)
check("Half a turn of two packets about their middle gives eta x sig, exactly. It is +1 exactly when turning and exchange agree", max(t[1] for t in two) < 1e-9)

print("--- 2. Free Dirac field in 2+1 (two components, mass 0.5) on a lattice")
sx, sy, sz = np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1. + 0j, -1])


def dirac(Lx, m):
    k = 2 * pi * (np.arange(Lx) + .5) / Lx
    kx, ky = np.meshgrid(k, k, indexing="ij")
    d = np.array([np.sin(kx), np.sin(ky), m + 2 - np.cos(kx) - np.cos(ky)])
    d /= np.sqrt(np.sum(d ** 2, 0))
    return d


L = 12
d = dirac(L, .5)
x = np.arange(L) - L // 2
F = np.exp(1j * np.outer(x + .5, 2 * pi * (np.arange(L) + .5) / L)) / np.sqrt(L)
F2 = np.kron(F, F)                                                        # place (x, y), wave (kx, ky)
Eoc = .5 * (np.eye(2 * L * L) - sum(np.kron(F2 @ np.diag(d[i].ravel()) @ F2.conj().T, s) for i, s in enumerate((sx, sy, sz))))
pos = np.repeat(np.stack(np.meshgrid(x + .5, x + .5, indexing="ij"), -1).reshape(-1, 2), 2, axis=0)
Aa, Bb = np.where(pos[:, 0] > 0)[0], np.where(pos[:, 0] < 0)[0]
lam, v = np.linalg.eigh(Eoc[np.ix_(Aa, Aa)])
ok = (lam > 1e-9) & (lam < 1 - 1e-9)
Vm = -(Eoc[np.ix_(Bb, Aa)] @ v[:, ok]) / np.sqrt(lam[ok] * (1 - lam[ok]))  # one-body mirror: side -> other side
site = {(a, b, s): 2 * ((i * L) + j) + s for i, a in enumerate(x + .5) for j, b in enumerate(x + .5) for s in (0, 1)}
Refl = np.zeros((2 * L * L,) * 2, complex)
for (a, b, s), i in site.items():
    Refl[site[(-a, b, 1 - s)], i] = 1                                     # sx times x -> -x
geo = (Refl[np.ix_(Bb, Aa)] @ v[:, ok])
ph = np.vdot(geo.ravel(), Vm.ravel()) / ok.sum()
check("J of a half-plane is geometric on the lattice: x -> -x with sx, times i. No free choice is left", np.linalg.norm(Vm - ph * geo, 2) < 1e-4 and abs(ph.real) < 1e-6 and abs(abs(ph) - 1) < 1e-6, f"phase {ph.real:+.3f}{ph.imag:+.3f}i, {ok.sum()} of {len(Aa)} modes, off by {np.linalg.norm(Vm - ph * geo, 2):.0e}")


def turning(L, w, r0, c0=0.):
    """packet of width w at (r0, 0). Turning generator X sin(py) - Y sin(px) + sz/2 + c0, places from the middle"""
    x = np.arange(L) - L // 2 + .5
    S = sp.diags([np.ones(L - 1), -np.ones(L - 1)], [1, -1]) / 2j
    Xd, I = sp.diags(x), sp.identity(L)
    l = sp.kron(sp.kron(Xd, S) - sp.kron(S, Xd), sp.identity(2)) + sp.kron(sp.identity(L * L), sp.csr_matrix(sz / 2 + c0 * np.eye(2)))
    X, Y = np.meshgrid(x, x, indexing="ij")
    g = np.exp(-((X - r0) ** 2 + Y ** 2) / (2 * w * w))
    f = np.stack([g, .4 * g], -1).ravel().astype(complex)
    f /= np.linalg.norm(f)
    l = l.tocsc()
    half = lambda th, f: expm_multiply(1j * th * l, f)
    R = lambda f: (f.reshape(L, L, 2)[::-1, ::-1] * np.array([1j, -1j])).ravel()
    Rm = lambda f: (f.reshape(L, L, 2)[::-1])[:, :, ::-1].ravel()          # the mirror of J, up to a phase
    e1 = np.linalg.norm(half(pi, f) - R(f))
    return e1, l, f, half, R, Rm


# J b_th J: c+(f) -> image c(Mf), turned by -pi as c(e^(-i pi l) M f), back: the one-body map is  -M^-1 e^(-i pi l) M ... with M = i Rm, M^2 = -1 on the pair of sides
rows = []
for L, w, r0 in ((24, 1.5, 5), (48, 3., 10), (64, 4., 40 / 3), (96, 6., 20)):
    e1, l, f, half, R, Rm = turning(L, w, r0)
    back = Rm(half(-pi, Rm(f)))                                           # equals b_(+pi) since the mirror turns l into -l
    e2 = np.linalg.norm(back - half(pi, f))
    rows.append((w, e1, e2))
    print(f"     width {w}, {r0} places out: lattice turn off by e1 = {e1:.3f}, J reverses turning up to e2 = {e2:.0e}. Bound on |(R^2 - G) phi| {2 * e1 + e2:.3f}")
sl = np.log(rows[3][1] / rows[1][1]) / np.log(2)
check("e2 is zero and e1 falls as (spacing/width)^2. Below 2 in total, so eta = sig = -1 with no error left", max(r[2] for r in rows) < 1e-9 and 2 * rows[-1][1] < 1 and -2.4 < sl < -1.6, f"power {sl:.2f} from width 3 to 6")
e1, l, f, half, R, Rm = turning(24, 1.5, 5, c0=.5)
bad = np.linalg.norm(Rm(half(-pi, Rm(f))) - half(pi, f))
check("Adding 1/2 x charge to the turning gives whole spin, and J objects: e2 = 2. So J fixes what a lattice alone leaves free", abs(bad - 2) < 1e-6, f"e2 = {bad:.4f}")

print("--- 3. Why three dimensions leave only +1 and -1")
s3 = []
for j2 in range(0, 5):
    j = j2 / 2
    mz = np.arange(j, -j - 1, -1)
    Jp = np.diag(np.sqrt(j * (j + 1) - mz[1:] * (mz[1:] + 1)), 1) if j2 else np.zeros((1, 1))
    Jx, Jy = (Jp + Jp.T) / 2, (Jp - Jp.T) / 2j
    ex = lambda G: (lambda w, u: (u * np.exp(1j * pi * w)) @ u.conj().T)(*np.linalg.eigh(G))
    Rx, Ry = ex(Jx), ex(Jy)
    s3.append(np.linalg.norm(Rx @ Ry @ np.linalg.inv(Rx) - np.linalg.inv(Ry)))
check("Two half turns about crossed axes: Rx Ry Rx^-1 = Ry^-1, so Ry^2 and its inverse are the same number on one kind: eta = 1/eta = +-1", max(s3) < 1e-12)
print("     A lattice with these two half turns is enough. In two dimensions there is no crossed axis, and eta may be any phase.")

print("--- 4. Exchange by hopping (Levin and Wen), charge + flux in a finite Z_n gauge room, exact")


def hop(legs):
    """string for charge q and flux p along a leg from the corner at the origin. Z on links for the charge, X on crossed links for the flux"""
    out = {}
    for way in legs:
        X, Zs = {}, {}
        for i in range(4):
            if way == "E":
                Zs[("h", i, 0)], X[("v", i + 1, 0)] = 1, 1
            if way == "N":
                Zs[("v", 0, i)], X[("h", 0, i + 1)] = 1, -1
            if way == "W":
                Zs[("h", -i - 1, 0)], X[("v", -i, 0)] = -1, -1
        out[way] = (X, Zs)
    return out


def swap(a, b, q, p):
    """A B = w^k B A for A = X^(p x) Z^(q z)"""
    f = lambda X, Zs: sum(X[l] * Zs[l] for l in X if l in Zs)
    return q * p * (f(b[0], a[1]) - f(a[0], b[1]))


S = hop("ENW")
tab = {}
for n_, q, p in ((2, 1, 0), (2, 0, 1), (2, 1, 1), (3, 1, 1), (3, 1, 2), (5, 1, 1)):
    k = -swap(S["E"], S["N"], q, p) + swap(S["E"], S["W"], q, p) - swap(S["N"], S["W"], q, p)   # A B^-1 C = theta C B^-1 A
    tab[n_, q, p] = k % n_
print("     exchange phase/2 pi: " + ", ".join(f"n = {a}, charge {q}, flux {p}: {v}/{a}" for (a, q, p), v in tab.items()))
check("Charge alone and flux alone: +1. Both, n = 2: -1. Both, n = 3 or 5: a phase that is neither. In a room with finitely many levels", tab[2, 1, 0] == tab[2, 0, 1] == 0 and tab[2, 1, 1] == 1 and tab[3, 1, 1] in (1, 2) and (tab[3, 1, 1] + tab[3, 1, 2]) % 3 == 0 and tab[5, 1, 1] in (1, 4))

print("--- 5. One to a state. Chain of N places with forces, half filled. C_x = c+_x (n_(x+1) - 1/2): odd, made of three. B_x = c+_x c+_(x+1): even")


BITS = sum((np.arange(2 ** 16) >> j) & 1 for j in range(16))


def ring(N, V=3.):
    lv = {}
    n0 = N // 2
    for k in range(n0, n0 + 5):
        lv[k] = (np.where(BITS[:2 ** N] == k)[0], None)
    st = lv[n0][0]
    H, dg = sp.csr_matrix((len(st),) * 2), np.zeros(len(st))
    for x in range(N):
        y = (x + 1) % N
        p, q = st >> x & 1, st >> y & 1
        dg += V * (p - .5) * (q - .5)
        i = np.where(p != q)[0]
        s = 1 if y == x + 1 or n0 % 2 == 1 else -1                       # the bond that closes the ring
        H = H + sp.csr_matrix((np.full(len(i), -.5 * s), (np.searchsorted(st, st[i] ^ (1 << x) ^ (1 << y)), i)), shape=H.shape)
    H = H + sp.diags(dg)
    w, u = eigsh(H, k=2, which="SA", v0=np.ones(len(st)))
    return lv, u[:, np.argmin(w)], n0


def act(lv, k, v, amp, N, kind):
    """sum over x of amp[x] C_x (or B_x) on v with k particles"""
    st, _ = lv[k]
    up = 1 if kind == "C" else 2
    tgt = lv[k + up][0]
    out = np.zeros(len(tgt), complex)
    par = lambda b, x: 1 - 2 * (BITS[b & ((1 << x) - 1)] & 1)
    for x in range(N):
        y = (x + 1) % N
        fr = (st >> x & 1) == 0
        if kind == "C":
            b = st[fr]
            a = v[fr] * par(b, x) * ((b >> y & 1) - .5)
            new = b | (1 << x)
        else:
            fr &= (st >> y & 1) == 0
            b = st[fr]
            b1 = b | (1 << y)
            a = v[fr] * par(b, y) * par(b1, x)
            new = b1 | (1 << x)
        np.add.at(out, np.searchsorted(tgt, new), amp[x] * a)
    return out


sizes, rows = (8, 10, 12, 14, 16), []
for N in sizes:
    lv, W, n0 = ring(N)
    odds = {}
    for kind in "CB":
        t = []
        for q in range(N):                                                # every wave that fits the ring
            f = np.exp(2j * pi * (q + (.5 if kind == "C" and n0 % 2 == 0 else 0)) * np.arange(N) / N) / np.sqrt(N)
            one = act(lv, n0, W, f, N, kind)
            z = np.vdot(one, one).real
            t.append((z, np.linalg.norm(act(lv, n0 + (1 if kind == "C" else 2), one, f, N, kind)) ** 2 / z ** 2 if z > 1e-9 else 0.))
        odds[kind] = np.array(t)
    e = np.eye(N)                                                         # the bound: only neighbours are left of C(f)^2
    D2 = [act(lv, n0 + 1, act(lv, n0, W, e[(x + 1) % N], N, "C"), e[x], N, "C") + act(lv, n0 + 1, act(lv, n0, W, e[x], N, "C"), e[(x + 1) % N], N, "C") for x in range(N)]
    chi = np.array([[abs(np.vdot(a, b)) for b in D2] for a in D2]).sum(1).max()
    bd = chi / N / odds["C"][:, 0] ** 2
    ev = odds["B"][np.argmax(odds["B"][:, 0]), 1]
    rows.append((np.max(odds["C"][:, 1] / bd), odds["C"][:, 1].max(), bd.max(), ev))
    print(f"     N = {N}: two in one wave, against (one in it)^2: odd, worst wave {rows[-1][1]:.4f} (bound {rows[-1][2]:.4f}), even, strongest wave {ev:.4f}")
rows = np.array(rows)
check("Odd things: for every wave on every ring the odds of two in one wave stay below the bound", rows[:, 0].max() < 1, f"at most {rows[:, 0].max():.2f} of it")
NB = np.array(sizes) * rows[:, 2]
check("The bound falls as 1/(places the wave covers): N x bound does not grow, for a thing made of three and with forces", NB.max() < .9 and NB[-1] == NB.min(), "N x bound = " + ", ".join(f"{v:.2f}" for v in NB))
check("Even things are under no such bound: from N = 10 up they stay of order one", rows[1:, 3].min() > .5)
print("     (N = 8 says nothing about even things: two pairs more fill a half-filled ring of 8 completely.)")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
