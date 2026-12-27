"""Sprint 16, turn 7 (Opus). P2-B: two nested cuts, two clocks, in a finite room.

Cuts A|XB (earlier, clock 1) and X|B (later, clock 2). K1 = -log sigma_XB, K2 = -log sigma_B, both read on a ladder of step w.
Algebras: A2 = {K2 + H2}' on B x clock2.  A1 = {K1 + y H2 + H1}' on (X x B x clock2) x clock1.
Map: Theta(y) = the question y dressed AGAIN, now with clock 1 ("y, when clock 1 reads zero").

Part 1  Theta puts A2 inside A1. Exact, for clocks with ends. Only the product rule leaks, and only at the ends of clock 1.
Part 2  The warm state of A1 becomes the warm state of A2. So relative entropy falls from cut 1 to cut 2, for any finite coherent change.
Part 3  The price: how sharply clock 1 reads zero. A state that does not move pays nothing.
Part 4  No unitary shifts one cut onto the other, and this chain's pair of cuts is not an affine pair.

Run:  python -B -X utf8 -W error s16_t007_nested_clocks.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def cg(*s):
    return rng.normal(size=s) + 1j * rng.normal(size=s)


def norm(a):
    return np.linalg.norm(a, 2)


def fun(a, f):
    e, V = np.linalg.eigh(a)
    return (V * f(e)) @ V.conj().T


def comm(a, b):
    return a @ b - b @ a


def fro(a):
    """never smaller than the operator norm, and quick: used where the answer should be zero"""
    return np.sqrt(np.sum(np.abs(a) ** 2))


def nuc(a):
    return np.linalg.svd(a, compute_uv=False).sum()


# ---- a chain of 6 sites, warmth 3. Region XB = last three sites, X = one site, B = two sites
n, beta, dX, dB = 6, 3., 2, 4
low, Z, one = np.array([[0, 1.], [0, 0]]), np.diag([1., -1]), np.eye(2)


def site(j, m):
    o = np.eye(1)
    for k in range(m):
        o = np.kron(o, Z if k < j else (low if k == j else one))
    return o


e, U = np.linalg.eigh(-.5 * (np.eye(n, k=1) + np.eye(n, k=-1)))
C = (U / (1 + np.exp(beta * e))) @ U.T


def K_region(idx):
    m = len(idx)
    q, V = np.linalg.eigh(C[np.ix_(idx, idx)])
    h = np.log((1 - q) / q)
    H = (V * h) @ V.T
    c = [site(j, m) for j in range(m)]
    return sum(H[a, b] * c[a].T @ c[b] for a in range(m) for b in range(m)) + np.sum(np.log1p(np.exp(-h))) * np.eye(2 ** m)


def ladder(K, w):
    q, V = np.linalg.eigh(K)
    return np.rint((q - q[0]) / w).astype(int), V


def trX(r):
    return np.einsum("abac->bc", r.reshape(dX, dB, dX, dB))


w = .5
Kxb = K_region([3, 4, 5])
l1, V1 = ladder(Kxb, w)
K1 = (V1 * l1) @ V1.conj().T                                             # integers on the ladder
s1 = fun(w * K1, lambda q: np.exp(-q))
s1 /= np.trace(s1).real                                                  # reference of XB, exactly warm for the rounded K1
sB = trX(s1)
Kb = -fun(sB, np.log)
l2, V2 = ladder(Kb, w)
K2 = (V2 * l2) @ V2.conj().T
lift = lambda b: np.kron(np.eye(dX), b)


def hat(m, l, V, N):
    """dress m with a clock of N levels: a step of energy l_j - l_i is taken from the clock"""
    a = V.conj().T @ m @ V
    out = np.zeros((len(l) * N,) * 2, complex)
    for g in np.unique(l[:, None] - l[None, :]):
        part = V @ np.where(l[:, None] - l[None, :] == g, a, 0) @ V.conj().T      # part raises the energy by g
        out += np.kron(part, np.eye(N, k=g))                              # clock goes down by g
    return out


print("--- 1. The dressed algebra of the later cut inside that of the earlier cut")
N2, y = 5, 1
H2 = np.diag(np.arange(N2).astype(float))
big = np.kron(K1, np.eye(N2)) + y * np.kron(np.eye(dX * dB), H2)         # what clock 1 weighs: matter in XB, and clock 2 itself
lb = np.rint(np.add.outer(l1, y * np.arange(N2)).ravel()).astype(int)
Vb = np.kron(V1, np.eye(N2))
span = lb.max() - lb.min()
N1 = 2 * span + 6
J2 = np.kron(K2, np.eye(N2)) + np.kron(np.eye(dB), H2)


def in_A2():
    """a random question of the later cut: dressed words of B times functions of clock 2"""
    g = cg(dB * N2, dB * N2)
    q, V = np.linalg.eigh(J2)
    lab = np.rint(q).astype(int)
    a = V.conj().T @ g @ V
    a = V @ np.where(lab[:, None] == lab[None, :], a, 0) @ V.conj().T
    return a / norm(a)


a, b = in_A2(), in_A2()
La, Lb = lift(a), lift(b)
Ta, Tb, Tab = (hat(m, lb, Vb, N1) for m in (La, Lb, La @ Lb))


def outside(t):
    """[t, big + H1], block by block in clock 1"""
    d = len(big)
    q = t.reshape(d, N1, d, N1).transpose(1, 3, 0, 2)
    k = np.arange(N1)
    return fro(q @ big - big @ q + (k[None, :] - k[:, None])[:, :, None, None] * q)


check("Dressed by clock 2 only: outside the larger algebra (T4's no-go)", norm(comm(La, big)) > .3, f"|[a, K1 + yH2]| = {norm(comm(La, big)):.2f} steps, |a| = 1")
check("Dressed again by clock 1: INSIDE it, exactly, clocks with ends", max(outside(Ta), outside(Tb)) < 1e-9, f"N1 = {N1}, N2 = {N2}, dimension {len(Ta)}, {outside(Ta):.0e}")
lev = np.tile(np.arange(N1), dX * dB * N2)
mid = (lev >= span) & (lev < N1 - span)
D = Ta @ Tb - Tab
ends = np.sqrt((np.abs(D) ** 2).sum(0).max())
check("Star kept. Products kept exactly while clock 1 is a full step range from its ends, and only there can they fail",
      fro(Ta.conj().T - hat(La.conj().T, lb, Vb, N1)) < 1e-11 and fro(D[:, mid]) < 1e-11 and ends > 1e-3, f"inside {fro(D[:, mid]):.0e}, at the ends at least {ends:.2f}")
move = norm(comm(K1, lift(K2))) * w * w
check("Row 7 is NOT emptied: the two generators do not commute, so the flow of cut 1 moves cut 2",
      move > .1 and norm(comm(np.kron(lift(K2), np.eye(N2)), big)) > .1, f"|[K1, K2]| = {move:.2f}")

print("--- 2. Relative entropy falls from the earlier cut to the later one")
N1s = 7
g1, g2 = rng.dirichlet(np.ones(N1s)), rng.dirichlet(np.ones(N2))
om1 = np.kron(np.kron(s1, np.diag(g2)), np.diag(g1))
om2 = np.kron(sB, np.diag(g2))


def back(r):
    """the state r of (XB, clock 2, clock 1) seen through Theta: a state of B x clock 2"""
    d = dX * dB * N2
    t = r.reshape(d, N1s, d, N1s)
    out = np.zeros((d, d), complex)
    for g in np.unique(lb[:, None] - lb[None, :]):
        if abs(g) >= N1s:
            continue
        S = np.eye(N1s, k=g)
        q = np.einsum("iajb,ba->ij", t, S)                                # tr over clock 1 against the shift
        q = Vb.conj().T @ q @ Vb
        out += Vb @ np.where(lb[None, :] - lb[:, None] == g, q, 0) @ Vb.conj().T
    return np.einsum("abac->bc", out.reshape(dX, dB * N2, dX, dB * N2))


def pinch(r, J):
    q, V = np.linalg.eigh(J)
    lab = np.rint(q).astype(int)
    a = V.conj().T @ r @ V
    return V @ np.where(lab[:, None] == lab[None, :], a, 0) @ V.conj().T


def S(r):
    q = np.linalg.eigvalsh((r + r.conj().T) / 2)
    q = q[q > 1e-15]
    return -q @ np.log(q)


J1s = np.kron(big, np.eye(N1s)) + np.kron(np.eye(len(big)), np.diag(np.arange(N1s).astype(float)))
L1, L2 = -fun(om1, np.log), -fun(om2, np.log)
z = in_A2()
r = cg(len(om1), 3)
r = r @ r.conj().T
r /= np.trace(r).real
lhs = np.trace(r @ hat(lift(z), lb, Vb, N1s))
check("The pull-back of states is right (two computations agree)", abs(lhs - np.trace(back(r) @ z)) < 1e-12)
check("The warm state of the larger algebra, seen through Theta, IS the warm state of the smaller one, whatever the clocks' odds", norm(back(om1) - om2) < 1e-13, f"{norm(back(om1) - om2):.0e}")
rows = []
for k in range(24):
    v = cg(len(om1), 1 + k % 4)
    if k % 3 == 0:                                                       # both clocks clear, matter coherent: a product
        p1, p2 = np.sqrt(g1) + 0j, np.sqrt(g2) + 0j
        m = cg(dX * dB, 2)
        v = np.kron(np.kron(m, p2[:, None]), p1[:, None])
    q = v @ v.conj().T
    q /= np.trace(q).real
    t = [.05, .3, .9][k % 3 if k % 2 else 2]
    q = (1 - t) * om1 + t * q
    r1, r2 = pinch(q, J1s), pinch(back(q), J2)
    d1 = np.trace(r1 @ L1).real - S(r1)
    d2 = np.trace(r2 @ L2).real - S(r2)
    kk = lambda M, r_: np.trace(M @ r_).real
    logs = kk(np.kron(np.eye(dX * dB * N2), np.diag(-np.log(g1))), r1)
    k1 = kk(np.kron(np.kron(-fun(s1, np.log), np.eye(N2)), np.eye(N1s)), r1)
    k2 = kk(np.kron(-fun(sB, np.log), np.eye(N2)), r2)
    rows.append((d1, d2, (S(r2) - S(r1)) - (k2 - k1 - logs)))
R = np.array(rows)
check("For every state: relative entropy at the later cut <= at the earlier cut. Finite, coherent, entangled changes; clocks with ends", (R[:, 0] - R[:, 1]).min() > -1e-10, f"24 states, smallest drop {(R[:, 0] - R[:, 1]).min():.3f}, largest {(R[:, 0] - R[:, 1]).max():.3f}")
check("Same thing in entropies: S(A2) - S(A1) >= <K2> - <K1> - <-log g1(H1)>. The odds of clock 2 drop out, clock 1 is counted once", R[:, 2].min() > -1e-10 and np.abs(R[:, 2] - (R[:, 0] - R[:, 1])).max() < 1e-9)
p2 = rng.dirichlet(np.ones(N2))
q = np.kron(np.kron(s1, np.diag(p2)), np.diag(g1))                       # only clock 2 is off its reference
r1, r2 = pinch(q, J1s), pinch(back(q), J2)
d1, d2 = np.trace(r1 @ L1).real - S(r1), np.trace(r2 @ L2).real - S(r2)
own = p2 @ np.log(p2 / g2)
check("If only clock 2 is off its reference, both cuts count exactly its own share, S(p2|g2): the free energy of the clock that locates the later cut", max(abs(d1 - own), abs(d2 - own)) < 1e-10, f"{d1:.4f}, {d2:.4f}, {own:.4f}")

print("--- 3. The price: how sharply clock 1 reads zero")
v = cg(dX * dB * N2, 2)
rho = v @ v.conj().T
rho /= np.trace(rho).real
G = (Vb * lb) @ Vb.conj().T
dd = nuc(comm(G, comm(G, rho)))
lst, ok = [], True
gaps = lb[:, None] - lb[None, :]
for s in (10., 20., 40., 80.):
    k = np.arange(-int(8 * s), int(8 * s) + 1)
    p = np.exp(-k ** 2 / (4 * s * s))
    p /= np.linalg.norm(p)
    over = np.array([p[abs(g):] @ p[:len(p) - abs(g)] for g in range(span + 1)])
    seen = Vb @ ((Vb.conj().T @ rho @ Vb) * over[np.abs(gaps)]) @ Vb.conj().T
    err, cap = nuc(seen - rho), dd / (8 * s * s)                          # E t^2 = 1/(4 s^2), half of it
    ok &= err <= cap * (1 + 1e-6)
    lst.append((s, err, cap))
E = np.array(lst)
check("A clear clock 1 with energy spread s steps reads zero to 1/(2s). All questions of the later cut are then off by at most |[K1,[K1,rho]]|_1/(8 s^2)", ok and abs(np.polyfit(np.log(E[:, 0]), np.log(E[:, 1]), 1)[0] + 2) < .15, "; ".join(f"s = {s:.0f}: {x:.1e} <= {c:.1e}" for s, x, c in lst))
still = pinch(rho, G)
over = np.array([1.] + [0.] * span)
seen = Vb @ ((Vb.conj().T @ still @ Vb) * over[np.abs(gaps)]) @ Vb.conj().T
check("A state that the flow of cut 1 leaves alone pays nothing, even with a clock that reads nothing", nuc(seen - still) < 1e-12)

print("--- 4. No shift of the cut by a unitary, and no affine pair, in this chain")
p = np.sort(np.linalg.eigvalsh(fun(Kxb, lambda q: np.exp(-q))))[::-1]
q = np.sort(np.kron(np.linalg.eigvalsh(fun(K_region([4, 5]), lambda q: np.exp(-q))), np.ones(dX) / dX))[::-1]
best = p @ np.log(p / q)
tries = []
for _ in range(200):
    u = np.linalg.qr(cg(8, 8))[0]
    r_ = u @ np.diag(p) @ u.conj().T
    tries.append(p @ np.log(p) - np.log(q) @ np.diag(r_).real)
check("sigma_XB cannot be turned into sigma_B x (nothing known about X): the best unitary leaves a fixed relative entropy", best > .05 and min(tries) >= best - 1e-12, f"best {best:.3f} nats, 200 random turns >= {min(tries):.2f}")
P = (Kxb - lift(K_region([4, 5]))) / (2 * np.pi)
cc = comm(Kxb, P)
ev, W = np.linalg.eigh(P)
real_states = [W[:, 0], W[:, -1]] + [(lambda t: t / np.linalg.norm(t))(rng.normal(size=8)) for _ in range(50)]
mean = max(abs(t @ cc @ t) for t in real_states)
gap = [2 * np.pi * (t @ P @ t) for t in (W[:, 0], W[:, -1])]
check("K1 and K2 are real here, so <[K1,P]> = 0 in every real state, while 2 pi <P> runs over a range. [K1,P] = 2 pi i (P - c) fails for every c by at least half that range",
      np.isrealobj(Kxb) and mean < 1e-12 and (gap[1] - gap[0]) / 2 > 1, f"2 pi P from {gap[0]:.2f} to {gap[1]:.2f}, commutator mean {mean:.0e}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
