"""Sprint 16, turn 4 (Opus). P2-B (two clocks, moving cut), P2-A (a force), P2-C (where sigma comes from).

Part 1  Two wings, two clocks: the clocks drop out of O. Rows 5 and 6 together, with curved edges and coherent changes.
Part 2  No-go: one clock cannot dress two nested cuts so that the smaller algebra lies in the larger one, unless nothing moves.
Part 3  A force g V: the bridge survives if the edge does not tell energies closer than the clock's step.
Part 4  Yes/no facts about the clock's energy give a trace. The clock's MOMENT gives the warm state.

Run:  python -B -X utf8 -W error s16_t004_two_clocks_force_moment.py [seed]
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


NAR = 2 / (3 * np.sqrt(3))


def f_sds(x, S0):
    mu = np.asarray(x, float) / S0
    r = 2 / np.sqrt(3) * np.cos(np.arccos(np.clip(-mu / NAR, -1, 1)) / 3)
    return S0 * np.where(mu < 1e-4, -mu * (1 + mu * (.5 + mu * (5 / 8 + mu))), r * r - 1)


def d_sds(x, S0):
    r = 2 / np.sqrt(3) * np.cos(np.arccos(-np.asarray(x, float) / S0 / NAR) / 3)
    return -2 * r / (3 * r * r - 1), 2 * (1 + 3 * r * r) / (S0 * (3 * r * r - 1) ** 3)      # f', -f''


n = 6                                                                    # chain, A = 2, X = 2, B = 2 sites
low, Z, one = np.array([[0, 1.], [0, 0]]), np.diag([1., -1]), np.eye(2)


def site(j, m):
    o = np.eye(1)
    for k in range(m):
        o = np.kron(o, Z if k < j else (low if k == j else one))
    return o


def cov(beta):
    e, U = np.linalg.eigh(-.5 * (np.eye(n, k=1) + np.eye(n, k=-1)))
    return (U / (1 + np.exp(beta * e))) @ U.T


def K_region(C, idx):
    """-log(reduced state), on the region's own space"""
    m = len(idx)
    e, V = np.linalg.eigh(C[np.ix_(idx, idx)])
    h = np.log((1 - e) / e)
    H = (V * h) @ V.T
    c = [site(j, m) for j in range(m)]
    return sum(H[a, b] * c[a].T @ c[b] for a in range(m) for b in range(m)) + np.sum(np.log1p(np.exp(-h))) * np.eye(2 ** m)


AX, XB, A, B = [0, 1, 2, 3], [2, 3, 4, 5], [0, 1], [4, 5]
I4 = np.eye(4)


def lift(K, reg):
    return np.kron(K, I4) if reg == "AX" else np.kron(I4, K) if reg == "XB" else np.kron(K, np.eye(16)) if reg == "A" else np.kron(np.eye(16), K)


def reduce(r, reg):
    t = r.reshape(4, 4, 4, 4, 4, 4)
    return {"AX": lambda: np.einsum("abcdec->abde", t).reshape(16, 16), "XB": lambda: np.einsum("abcade->bcde", t).reshape(16, 16),
            "A": lambda: np.einsum("abcdbc->ad", t), "B": lambda: np.einsum("abcabd->cd", t)}[reg]()


print("--- 1. Two wings, two clocks")
C1 = cov(3.)
KR = {"AX": K_region(C1, AX), "XB": K_region(C1, XB), "A": K_region(C1, A), "B": K_region(C1, B)}
sig = fun(K_region(C1, list(range(n))), lambda e: np.exp(-e))
sign = {"AX": 1, "XB": 1, "A": -1, "B": -1}
O = sum(sign[r] * lift(KR[r], r) for r in KR)
mu = np.trace(sig @ O).real
NL, NR = 3, 4
gL, gR = rng.dirichlet(np.ones(NL)), rng.dirichlet(np.ones(NR))


def on_all(K, g, reg):
    """K of (matter in the region) x (its clock), as an operator on C_L x matter x C_R"""
    if reg in ("AX", "A"):
        joint = -np.log(np.kron(gL, np.ones(64)))                        # clock part
        return np.kron(np.kron(np.eye(NL), lift(K, reg)) + np.diag(joint), np.eye(NR))
    return np.kron(np.eye(NL), np.kron(lift(K, reg), np.eye(NR)) + np.diag(-np.log(np.kron(np.ones(64), gR))))


Oall = sum(sign[r] * on_all(KR[r], None, r) for r in KR)
check("Reference = matter x clock on each wing: the clocks drop out of O exactly. No extra floor from the clocks", norm(Oall - np.kron(np.kron(np.eye(NL), O), np.eye(NR))) < 1e-11 and np.linalg.eigvalsh(O).min() > 0, f"mu = {mu:.3f}, whatever the clocks do")
C2 = cov(.7)
O12 = lift(K_region(C1, AX), "AX") - lift(K_region(C1, A), "A") + lift(K_region(C2, XB), "XB") - lift(K_region(C2, B), "B")
check("The two wings may even use references that do not fit together (Lin, Kim, Hsieh): still O > 0", np.linalg.eigvalsh(O12).min() > 0, f"warmth 3 on the left, 0.7 on the right, lowest value {np.linalg.eigvalsh(O12).min():.3f}")
comm = norm(lift(KR["XB"], "XB") @ lift(KR["B"], "B") - lift(KR["B"], "B") @ lift(KR["XB"], "XB"))
rows, ok = [], True
for S0 in (1e3, 1e4, 1e5, 1e6):
    c0, s = .1 * S0 if S0 < 2e3 else 300., 20.
    c = c0 + np.arange(-160, 161) * .5
    g = np.exp(-(c - c0) ** 2 / (2 * s * s))
    g /= g.sum()
    b = -g @ d_sds(c, S0)[0]
    bend = d_sds(c.max() + 40, S0)[1]
    q = cg(64, 64)
    rho = q @ q.conj().T
    rho = .6 * rho / np.trace(rho).real + .4 * sig                        # large, coherent, entangled between A, X and B
    lhs, cap = 0, 0
    for r in KR:
        e, V = np.linalg.eigh(KR[r])
        x = (e - e[0]) / b                                               # matter energies in this region, in the edge's units
        dp = np.einsum("ij,jk,ki->i", V.conj().T, reduce(rho - sig, r), V).real
        area = np.array([g @ (f_sds(xx + c, S0) - f_sds(c, S0)) for xx in x])
        lhs += sign[r] * dp @ area
        cap += .5 * bend * np.abs(dp) @ x ** 2
    gain = np.trace((rho - sig) @ O).real
    ok &= abs(lhs + gain) <= cap and gain >= -mu
    rows.append((S0, abs(lhs + gain), cap))
RW = np.array(rows)
pw = np.polyfit(np.log(RW[1:, 0]), np.log(RW[1:, 1]), 1)[0]
check("Rows 5 and 6 together: -(second difference of eta A) = change of <O> + e, |e| <= (1/2) sup|f''| sum <x^2>. And change of <O> >= -mu", ok and abs(pw + 1) < .1, f"large coherent change; e = " + ", ".join(f"{v:.1e}" for v in RW[:, 1]) + f", power {pw:.2f} of S0")
check("The generators of the two nested cuts do not commute in this chain (row 7 needs that)", comm > .1, f"|[K(XB), K(B)]| = {comm:.2f}")

print("--- 2. One clock, two nested cuts")


def ladder(K, w):
    e, V = np.linalg.eigh(K)
    return np.rint((e - e[0]) / w).astype(int), V


def outside(add, w, N):
    """dress a question about B for the cut X|B. How far is it from the algebra of the cut A|XB?"""
    KB = np.kron(I4, KR["B"])
    K1 = np.kron(K_region(C1, [2, 3]), I4) + KB if add else KR["XB"]
    l1, V1 = ladder(K1, w)
    l2, V2 = ladder(KR["B"], w)
    G1 = (V1 * l1) @ V1.conj().T
    a = V2.conj().T @ b0 @ V2
    top = l2.max()
    out, inside = np.zeros((16 * N, 16 * N), complex), np.zeros(N, bool)
    inside[top:N - top] = True
    for i in range(4):
        for j in range(4):
            S = np.eye(N, k=-(l2[j] - l2[i]))
            out += np.kron(np.kron(I4, np.outer(V2[:, i], V2[:, j].conj()) * a[i, j]), S)
    X1 = np.kron(G1, np.eye(N)) + np.kron(np.eye(16), np.diag(np.arange(N)))
    d = (out @ X1 - X1 @ out)[:, np.kron(np.ones(16, bool), inside)]
    return w * norm(d), norm(np.kron(I4, b0) @ (K1 - KB) - (K1 - KB) @ np.kron(I4, b0))


b0 = cg(4, 4)
b0 = b0 + b0.conj().T
b0 /= norm(b0)


def by_phase(add, w):
    """the same distance on a ladder without ends: hat b = b turned by the clock's phase, so 16 x 16 matrices are enough"""
    KB = np.kron(I4, KR["B"])
    l1, V1 = ladder(np.kron(K_region(C1, [2, 3]), I4) + KB if add else KR["XB"], w)
    l2, V2 = ladder(KR["B"], w)
    d = (V1 * l1) @ V1.conj().T - np.kron(I4, (V2 * l2) @ V2.conj().T)
    best = 0
    for t in np.linspace(0, 2 * np.pi, 721):
        u = (V2 * np.exp(1j * t * l2)) @ V2.conj().T
        bt = np.kron(I4, u @ b0 @ u.conj().T)
        best = max(best, norm(bt @ d - d @ bt))
    return w * best


direct = [(outside(add, .4, 40)[0], by_phase(add, .4)) for add in (False, True)]
check("Two ways to compute the distance agree (clock with ends, 40 levels; clock without ends)", all(.9 * q - 1e-9 <= p <= q * 1.0001 + 1e-9 for p, q in direct), ", ".join(f"{p:.3f} / {q:.3f}" for p, q in direct))
grid = ((.4, 0), (.2, 0), (.1, 0), (.05, 0))
gap0 = [outside(add, .4, 40)[1] for add in (False, True)]
real, toy = [[(by_phase(add, w), gap0[k]) for w, _ in grid] for k, add in enumerate((False, True))]
gap = real[0][1]
check("Real cuts: a question about B dressed for the cut X|B does NOT lie in the algebra of the cut A|XB. The distance is max over the clock's phase of |[b(t), K(XB) - K(B)]|, so at least |[b, K(XB) - K(B)]| - 2w. Finer clocks do not help",
      all(r[0] >= gap - 2 * w for r, (w, _) in zip(real, grid)) and real[-1][0] > gap - .1 > .5, "distance " + ", ".join(f"{r[0]:.3f}" for r in real) + f", at least {gap:.3f}")
check("If K(XB) = K(X) + K(B) it does lie there, up to 2w. But then K(XB) - K(B) commutes with all of B: shifting the cut moves nothing, and row 7 is empty",
      all(r[0] <= 2 * w for r, (w, _) in zip(toy, grid)) and toy[0][1] < 1e-12, "distance " + ", ".join(f"{t[0]:.3f} <= {2 * w:.1f}" for t, (w, _) in zip(toy, grid)))

print("--- 3. A force between matter and clock")
E, N = np.array([0, 1, 1, 3]), 10
X0 = (E[:, None] + np.arange(N)[None, :]).ravel()
dim = len(X0)
V = cg(dim, dim)
V = V + V.conj().T
V /= norm(V)


def clusters(g):
    e, U = np.linalg.eigh(np.diag(X0.astype(float)) + g * V)
    lab = np.rint(e).astype(int)
    return e, [U[:, lab == k] @ U[:, lab == k].conj().T for k in range(X0.max() + 1)], lab


def path(g, steps=60):
    """follow the groups of levels as the force is turned on"""
    U = np.eye(dim, dtype=complex)
    P = clusters(0)[1]
    for s in np.linspace(0, g, steps + 1)[1:]:
        Q = clusters(s)[1]
        M = sum(q @ p for q, p in zip(Q, P))
        u, _, vh = np.linalg.svd(M)
        U, P = u @ vh @ U, Q
    return U, P


a, b_ = .8, cg(4, 4)
b_ /= norm(b_)


def hat(m):
    o = np.zeros((dim, dim), complex)
    for i in range(4):
        for j in range(4):
            o += np.kron(np.outer(np.eye(4)[i], np.eye(4)[j]) * m[i, j], np.eye(N, k=-(E[j] - E[i])))
    return o


HC = np.diag(np.tile(np.arange(N), 4).astype(float))
P0 = clusters(0)[1]
okF, lst = True, []
for g in (.01, .03, .1, .2):
    U, P = path(g)
    counts = all(np.linalg.matrix_rank(p) == np.sum(X0 == k) for k, p in enumerate(P))
    bound = np.pi / 4 * np.log(1 / (1 - 2 * g))
    d = norm(U - np.eye(dim))
    ha = U @ hat(b_) @ U.conj().T
    inA = max(norm(p @ ha - ha @ p) for p in P)
    s_ = U @ np.diag(np.exp(1j * 2.3 * a * np.diag(HC))) @ U.conj().T
    warm = np.exp(-1j * 2.3 * a * E)
    fl = norm(s_ @ ha @ s_.conj().T - U @ hat(warm[:, None] * b_ * warm.conj()[None, :]) @ U.conj().T)
    okF &= counts and d <= bound * 1.001 and inA < 1e-10 and fl < 1e-10 and norm(ha - hat(b_)) <= 2 * d
    lst.append(f"g = {g}: {d:.4f} <= {bound:.4f}")
check("The edge counts energy in groups one clock step wide. Then a force only TURNS the algebra: A_g = U A_0 U+, |U - 1| <= (pi/4) log 1/(1 - 2g|V|/step)", okF, "; ".join(lst))
e, P, lab = clusters(1e-6)
exact = [np.outer(v_, v_.conj()) for v_ in np.linalg.eigh(np.diag(X0.astype(float)) + 1e-6 * V)[1].T]
proj = sum(p @ hat(b_) @ p for p in exact)
grp = sum(p @ hat(b_) @ p for p in P)
check("Astra's jump is there if the edge tells ALL energies apart, at any force. It is gone at finite resolution", norm(proj - hat(b_)) > .3 and norm(grp - hat(b_)) < 1e-4, f"g = 1e-6: {norm(proj - hat(b_)):.2f} against {norm(grp - hat(b_)):.0e}")
gs = np.array([1e-2, 1e-4, 1e-6])
t = 1.
best = [min(t * w_ + 2 * np.pi / 4 * np.log(1 / (1 - 2 * gg / w_)) for w_ in np.geomspace(2.5 * gg, 3, 4000)) for gg in gs]
check("Matter off the grid as well: rounding b w plus turning. Best step w ~ sqrt(g|V|/b), total ~ sqrt(b g|V|) per unit time", abs(np.polyfit(np.log(gs), np.log(best), 1)[0] - .5) < .02, ", ".join(f"b g|V| = {q:.0e}: {v:.1e}" for q, v in zip(gs, best)))

print("--- 4. Where sigma comes from")
w, N = .5, 24
m = 3
x = np.arange(N + m)
W = np.exp(-w * x)
lev, clk = np.repeat(np.arange(4), N), np.tile(np.arange(N), 4)
tot = E[lev] + clk
tau = W[tot] / W[tot].sum()                                              # tau as seen on matter x clock
tw = tot[:, None] == tot[None, :]


def hatN(q):
    return q[np.ix_(lev, lev)] * tw


qa, qb = hatN(cg(4, 4)), hatN(cg(4, 4))
worst = 0
for k in range(40):
    if k % 2:
        keep = rng.random(N) < .5                                        # yes/no fact about the clock's energy
        Pp = np.diag(keep[clk].astype(complex))
    else:                                                                # any yes/no question in A_D
        g = cg(4 * N, 4 * N) * tw
        e_, V_ = np.linalg.eigh(g + g.conj().T)
        Pp = (V_ * (e_ > 0)) @ V_.conj().T
    # tau is e^(-w X) times counting, and X commutes with everything here
    r = Pp @ np.diag(tau)
    a1, b1 = Pp @ qa @ Pp, Pp @ qb @ Pp
    worst = max(worst, abs(np.trace(r @ a1 @ b1) - np.trace(r @ b1 @ a1)) / abs(np.trace(r @ a1 @ a1.conj().T)))
check("Any yes/no fact IN the algebra, 'the clock has at least this energy' included, leaves a trace. NO warm flow comes from it", worst < 1e-10, f"40 facts, {worst:.0e}")
F = np.exp(2j * np.pi * np.outer(np.arange(N), np.arange(N)) / N) / np.sqrt(N)   # columns: the clock's moments
warm = np.exp(-w * E) / np.exp(-w * E).sum()
kin = np.diag(tau).astype(complex)
states, okm = [], True
for tm in range(N):
    R = np.kron(np.eye(4), F[:, tm].conj()[None, :])
    cond = R @ kin @ R.conj().T
    pm = np.trace(cond).real
    cond /= pm
    okm &= np.allclose(cond, np.diag(warm), atol=1e-13) and abs(pm - 1 / N) < 1e-13
    states.append(np.kron(cond, np.outer(F[:, tm], F[:, tm].conj())) * tw)
check("Read the clock's MOMENT (sharp) in tau: the matter is EXACTLY warm, whatever the moment. All moments equally likely", okm, f"{N} moments")
check("For the room all these states are one and the same: THAT there is a moment matters, not which one", max(norm(s_ - states[0]) for s_ in states) < 1e-13)
s0 = np.real(np.diag(states[0]))
h = np.exp(1j * 1.9 * np.log(s0 / W[tot]))                               # density with respect to tau, to the power it
al = cg(4, 4)
u = np.exp(-1j * 1.9 * w * E)
check("Its flow is the warm flow, exactly, on every dressed question", norm(h[:, None] * hatN(al) * h.conj()[None, :] - hatN(u[:, None] * al * u.conj()[None, :])) < 1e-12)
dX = tot @ s0 - tot @ tau
check("The price: reading the moment does not commute with the total energy. It is not an act inside the room, and the area pays", dX > 1, f"mean total energy up by {w * dX:.2f}, eta A down by the same")
S0, c0 = 1e6, 6000.
lst, okr = [], True
for s in (5., 10., 20., 40.):
    c = c0 + np.arange(-8 * int(s), 8 * int(s) + 1) * 1.
    g = np.exp(-(c - c0) ** 2 / (2 * s * s))
    g /= g.sum()
    lw = lambda y: np.log(np.sum(g * np.exp(f_sds(y + c, S0) - f_sds(c0, S0))))
    rate = lw(0.) - lw(1.)
    d = 1
    slope = np.sqrt(np.sum(g * ((2 * (c - c0) * d + d * d) / (2 * s * s)) ** 2))
    dt = 1 / (2 * s)
    okr &= abs(slope - 2 * dt) < .02 * 2 * dt + dt ** 2 and abs(rate - 1 - (c0 - s * s) / S0) < 3 * s * s / S0 * .5 + 1e-4
    lst.append(f"dt = {dt:.3f}: off by {slope:.3f}")
check("Moment known to dt: the rate of the flow is right to 2 dt/beta. Curved room: the matter is warm as the horizon at energy c0 - s^2", okr, "; ".join(lst))
year = 2 * np.pi * 1.6e26 / 2.998e8
print(f"     beta of our room = 2 pi R/c = {year:.1e} s. A clock good to one second: rate right to {2 / year:.0e}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
