"""Sprint 19, turn 4 (Opus). C3 in any dimension: how much can the room raise the level of a link?

Graph with links l, levels E_l (whole, endless ladder), Gauss div E = q with |q_x| <= Q (charges that stand still counted in). H = sum g2/2 E^2 + faces + hops + anything on places.

THEOREM. Let D = projection of the unit flow on link l to closed flows, delta - D = grad u, S = least sum_x |u_x - const|, |frac| the part after the point.
 For a link held at level n or more, and every t >= 0:
     E_n - E >= (g2/2) [ 2t (n - Q S) - t^2 D_l - sum_links {t D}(1 - {t D}) ].
 Neither the strength of the faces nor of the hops comes in, and no place has to be neutral.
PROOF. For a closed whole flow f, W = product of U^(-f) commutes with faces, hops and all that sits at places. It only shifts levels: the energy changes by (g2/2)(sum f^2 - 2 f.<E>), exactly.
 t D is a mean of closed whole flows, each between floor and ceiling on every link (the matrix of a graph is totally unimodular). And D.<E> = <E_l> - sum u <q> >= n - Q S.  QED

S = L/4 on a torus of even side L in any dimension: the best charges are +1 on one half and -1 on the other, and that is a problem on a line.

Part 1 The exact shift, small rooms with faces and matter.   Part 2 The theorem there.   Part 3 S grows as the side of the room. It is reached by charges that stand still.

Run:  python -B -X utf8 -W error s19_t004_closed_shifts.py
"""
import itertools

import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


class Room:
    """Lx x Ly places on a torus (ladders if Ly = 2), levels -top..top, matter with one or no thing at each place, charge n - (odd place)"""

    def __init__(s, Lx, Ly, top, matter):
        s.V, s.top = Lx * Ly, top
        at = lambda x, y: (x % Lx) * Ly + y % Ly
        s.links = [(at(x, y), at(x + 1, y)) for x in range(Lx) for y in range(Ly)] + [(at(x, y), at(x, y + 1)) for x in range(Lx) for y in range(Ly)]
        n = len(s.links)
        ix, iy = (lambda x, y: at(x, y)), (lambda x, y: s.V + at(x, y))
        s.div = np.zeros((s.V, n), int)
        for l, (a, b) in enumerate(s.links):
            s.div[a, l] += 1; s.div[b, l] -= 1
        s.faces = np.zeros((s.V, n), int)
        for x in range(Lx):
            for y in range(Ly):
                f = s.faces[at(x, y)]
                f[ix(x, y)] += 1; f[iy(x + 1, y)] += 1; f[ix(x, y + 1)] -= 1; f[iy(x, y)] -= 1
        odd = np.array([(x + y) % 2 for x in range(Lx) for y in range(Ly)])
        occ = np.array([[int(i in c) for i in range(s.V)] for c in itertools.combinations(range(s.V), s.V // 2)]) if matter else odd[None, :]
        s.odd = odd
        tree, seen = [], {0}                                                       # a spanning tree fixes the other levels
        while len(seen) < s.V:
            for l, (a, b) in enumerate(s.links):
                if (a in seen) != (b in seen):
                    tree.append(l); seen |= {a, b}
        free = [l for l in range(n) if l not in tree]
        E0 = np.array(list(itertools.product(range(-top, top + 1), repeat=len(free))))
        inv = np.linalg.pinv(s.div[:, tree].astype(float))
        E, N = [], []
        for o in occ:
            e = np.zeros((len(E0), n), int)
            e[:, free] = E0
            e[:, tree] = np.rint(((o - odd)[None, :] - E0 @ s.div[:, free].T) @ inv.T).astype(int)
            e = e[abs(e).max(1) <= top]
            E.append(e); N.append(np.repeat(o[None, :], len(e), 0))
        s.E, s.N = np.concatenate(E), np.concatenate(N)
        s.d = len(s.E)
        s.pow = (2 * top + 1) ** np.arange(n, dtype=np.int64)
        s.base = int(s.pow[-1]) * (2 * top + 1)
        key = s.key(s.E, s.N)
        s.order = np.argsort(key); s.sorted = key[s.order]

    def key(s, E, N):
        return (E + s.top) @ s.pow + s.base * (N @ (1 << np.arange(s.V, dtype=np.int64)))

    def move(s, E, N, src, amp):
        ok = abs(E).max(1) <= s.top
        k = s.key(E[ok], N[ok])
        j = np.clip(np.searchsorted(s.sorted, k), 0, s.d - 1)
        hit = s.sorted[j] == k
        return sp.csr_matrix((np.broadcast_to(amp, len(E))[ok][hit], (s.order[j[hit]], src[ok][hit])), (s.d, s.d))

    def H(s, g2, face, t, mass=.3):
        src = np.arange(s.d)
        X = sp.csr_matrix((s.d, s.d))
        for f in s.faces:
            X = X - face * s.move(s.E + f, s.N, src, 1.)
        if t and s.N.std(0).any():
            for l, (a, b) in enumerate(s.links):                                   # c+_a U_l c_b raises E_l by one
                i = np.nonzero((s.N[:, b] == 1) & (s.N[:, a] == 0))[0]
                E, N = s.E[i].copy(), s.N[i].copy()
                E[:, l] += 1; N[:, a], N[:, b] = 1, 0
                lo, hi = min(a, b), max(a, b)
                X = X + t * s.move(E, N, i, (-1.) ** s.N[i][:, lo + 1:hi].sum(1))
        return (X + X.T + sp.diags(g2 / 2 * (s.E ** 2.).sum(1) + mass * (s.N * (1 - 2 * s.odd)).sum(1))).tocsr()


def low(H):
    if H.shape[0] < 400:
        e, v = np.linalg.eigh(H.toarray()); return e[0], v[:, 0]
    e, v = eigsh(H, k=1, which="SA", v0=np.random.default_rng(1).normal(size=H.shape[0]), tol=1e-10)
    return e[0], v[:, 0]


def dipole(div, l):
    """D, u and S for link l of any graph"""
    d = np.zeros(div.shape[1]); d[l] = 1
    u = np.linalg.pinv((div @ div.T).astype(float)) @ (div @ d)
    return d - div.T @ u, u, abs(u - np.median(u)).sum()


def floor(n, g2, Q, D, S, l):
    t = np.linspace(0, 3 * n, 601)
    fr = np.mod(t[:, None] * D[None, :] + 1e-12, 1)
    return (g2 / 2 * (2 * t * (n - Q * S) - t * t * D[l] - (fr * (1 - fr)).sum(1))).max()


print("--- 1. Closed shifts are exact")
rng, R = np.random.default_rng(4), Room(2, 2, 4, True)
H = R.H(.7, .9, .6)
inner = np.nonzero(abs(R.E).max(1) <= 1)[0]
worst = 0.
for _ in range(12):
    psi = np.zeros(R.d); psi[inner] = rng.normal(size=len(inner)); psi /= np.linalg.norm(psi)
    f = rng.integers(-1, 2, len(R.faces)) @ R.faces
    if abs(f).max() > 2:
        continue
    j = R.order[np.searchsorted(R.sorted, R.key(R.E[inner] - f, R.N[inner]))]
    new = np.zeros(R.d); new[j] = psi[inner]
    e = (psi ** 2) @ R.E
    worst = max(worst, abs(new @ (H @ new) - psi @ (H @ psi) - .35 * ((f ** 2).sum() - 2 * f @ e)))
check("Shifting along a closed flow changes the cost of the levels and nothing else: faces, hops and signs do not notice", worst < 1e-11, f"{R.d} states, misfit {worst:.0e}")

print("--- 2. The theorem in small rooms")
txt, ok, start = [], True, []
for (Lx, Ly, top, matter), g2, face in (((2, 2, 4, False), 1., 1.), ((2, 2, 4, False), .25, 4.), ((2, 2, 3, True), 1., 1.), ((2, 2, 3, True), .5, 2.), ((3, 2, 2, False), 1., 1.)):
    R = Room(Lx, Ly, top, matter)
    H = R.H(g2, face, .8 if matter else 0.)
    e, _ = low(H)
    D, u, S = dipole(R.div, 0)
    Q = 1 if matter else 0
    line = []
    for n in range(1, top + 1):
        s = R.E[:, 0] >= n
        En, f = low(H[s][:, s])[0] - e, floor(n, g2, Q, D, S, 0)
        ok &= En >= f - 1e-8
        line.append(f"{En:.2f}/{f:.2f}")
    txt.append(f"{Lx}x{Ly}{' matter' if matter else ''} g2 {g2} faces {face}, QS {Q * S:.2f}: " + " ".join(line))
check("E_n - E is above the floor at every level", ok, "price/floor by level")
for x in txt:
    print("     " + x)

print("--- 3. How S grows")


def big(L, d):
    """S and the rest term on a torus of side L in d dimensions, by Fourier"""
    k = np.meshgrid(*[2 * np.pi * np.fft.fftfreq(L)] * d, indexing="ij")
    lap = sum(2 - 2 * np.cos(q) for q in k)
    lap[(0,) * d] = 1
    src = np.zeros((L,) * d); src[(0,) * d] = 1; src[(1,) + (0,) * (d - 1)] = -1
    u = np.fft.ifftn(np.fft.fftn(src) / lap).real
    D = [-(u - np.roll(u, -1, a)) for a in range(d)]
    D[0][(0,) * d] += 1
    far = sum(np.minimum(abs(x), 1).sum() for x in D)
    return abs(u - np.median(u)).sum(), D[0][(0,) * d], far


for d, sizes in ((2, (8, 16, 32, 64, 128)), (3, (8, 16, 32, 64))):
    r = np.array([big(L, d) for L in sizes])
    power = np.polyfit(np.log(sizes[1:]), np.log(r[1:, 0]), 1)[0]
    step = np.diff(r[:, 2])
    check(f"{d} dimensions: S grows as the side of the room, not as its volume. The rest term grows as a logarithm", abs(power - 1) < .06 and abs(step[-1] / step[-2] - 1) < .1 and np.allclose(r[:, 0], np.array(sizes) / 4),
          f"S/L = " + ", ".join(f"{a / L:.3f}" for a, L in zip(r[:, 0], sizes)) + f"; power {power:.2f}; D_l = {r[-1, 1]:.3f}; sum |D| = " + ", ".join(f"{x:.1f}" for x in r[:, 2]))
ok, got = True, []
for L in (4, 6, 8):                                                                 # charges that stand still, sign of u: level field of least cost, no faces
    at = lambda x, y: (x % L) * L + y % L
    links = [(at(x, y), at(x + 1, y)) for x in range(L) for y in range(L)] + [(at(x, y), at(x, y + 1)) for x in range(L) for y in range(L)]
    div = np.zeros((L * L, len(links)))
    for l, (a, b) in enumerate(links):
        div[a, l] += 1; div[b, l] -= 1
    D, u, S = dipole(div, 0)
    order = np.argsort(u)
    q = np.zeros(L * L); q[order[:L * L // 2]], q[order[L * L // 2:]] = -1, 1
    E = np.linalg.pinv(div) @ q                                                      # the field of least cost, before rounding
    ok &= abs(abs(E[0]) - S) < 1e-9
    got.append(f"L = {L}: {abs(E[0]):.2f}")
check("Charges +1 and -1 that stand still reach Q S on the link. So without the power to become neutral the side of the room does come in", ok, ", ".join(got))

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
