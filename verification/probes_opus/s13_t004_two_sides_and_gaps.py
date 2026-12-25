"""Sprint 13, turn 4 (Opus). G1b: must the two sides be settled together (row 6), and does sharing across a gap spoil the count (D, J)?

The line is A | X | B. The cut moves over X. K_side = -log of the empty state on that side, for ANY empty state sigma.
O = K_XB + K_AX - K_A - K_B is minus the change of (K_right - K_left) when the cut moves right over X.

Part 1  O >= 0 for every sigma and every state. No purity needed: strong subadditivity pays the difference.
Part 2  In a finite room purity could not even hold together with 'no odds are zero'.
Part 3  A room with a far clock and an edge. The leak at one cut is of order one. The slope still has the right sign.
Part 4  The flow of K in a state on complete sectors of the clock.
Part 5  Sharing across a gap for a free massless field on a grid: slabs, edges, far patches, one dimension.

Run:  python -B -X utf8 -W error s13_t004_two_sides_and_gaps.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def ptrace(r, dims, keep):
    n = len(dims)
    r = r.reshape(dims + dims)
    for i in sorted(set(range(n)) - set(keep), reverse=True):
        r = np.trace(r, axis1=i, axis2=i + r.ndim // 2)
    d = int(np.prod([dims[i] for i in keep]))
    return r.reshape(d, d)


def ent(r):
    v = np.linalg.eigvalsh(r)
    v = v[v > 1e-15]
    return float(-np.sum(v * np.log(v)))


def mlog(r):
    v, u = np.linalg.eigh(r)
    return -(u * np.log(v)) @ u.conj().T


def rand_state(d, rank=None, power=1.):
    g_ = rng.normal(size=(d, rank or d)) + 1j * rng.normal(size=(d, rank or d))
    r = g_ @ g_.conj().T
    r /= np.trace(r).real
    if power != 1:
        v, u = np.linalg.eigh(r)
        v = np.maximum(v, 1e-300) ** power
        r = (u * (v / v.sum())) @ u.conj().T
    return r


def big_o(sig, dA, dX, dB):
    dims, i = (dA, dX, dB), np.eye
    KXB, KAX = mlog(ptrace(sig, dims, [1, 2])), mlog(ptrace(sig, dims, [0, 1]))
    KA, KB = mlog(ptrace(sig, dims, [0])), mlog(ptrace(sig, dims, [2]))
    return np.kron(i(dA), KXB) + np.kron(KAX, i(dB)) - np.kron(KA, i(dX * dB)) - np.kron(i(dA * dX), KB)


print("--- 1. Row 6 without 'settled together'")
low, worst_id = np.inf, 0
for dims in ((2, 2, 2), (2, 3, 2), (3, 2, 3), (4, 2, 2)):
    for power in (.3, 1., 3., 6.):
        for _ in range(12):
            sig = rand_state(int(np.prod(dims)), power=power)
            o = big_o(sig, *dims)
            low = min(low, np.linalg.eigvalsh(o)[0])
            rho = rand_state(len(sig), rank=2)
            red = lambda r, k: ptrace(r, dims, k)
            srel = lambda k: float(np.trace(red(rho, k) @ mlog(red(sig, k))).real) - ent(red(rho, k))
            a = srel([1, 2]) - srel([2]) + srel([0, 1]) - srel([0])
            b = ent(red(rho, [1, 2])) + ent(red(rho, [0, 1])) - ent(red(rho, [0])) - ent(red(rho, [2]))
            worst_id = max(worst_id, abs(np.trace(rho @ o).real - a - b))
            assert a > -1e-9 and b > -1e-9
check("O >= 0 as an operator for 192 empty states sigma, mixed or nearly pure", low > -1e-9, f"least eigenvalue {low:.1e}")
check("Because <O> = [what the smaller sides can tell less] + [S(XB) + S(AX) - S(A) - S(B)], and both brackets are never negative", worst_id < 1e-9, f"{worst_id:.0e}")
dims4 = (2, 2, 2, 3)                                                     # A X B C : a clock that may be entangled with all
leaks, slopes = [], []
for _ in range(60):
    sig, rho = rand_state(24), rand_state(24, rank=1)
    s3, r3 = ptrace(sig, dims4, [0, 1, 2]), ptrace(rho, dims4, [0, 1, 2])
    dS = lambda r, cut: ent(ptrace(r, dims4, [1, 2] if cut == 0 else [2])) - ent(ptrace(r, dims4, [0] if cut == 0 else [0, 1]))
    leaks.append(dS(rho, 0) - dS(sig, 0))
    slopes.append(dS(rho, 0) - dS(rho, 1))
check("Gemini's leak at ONE cut is there. Its CHANGE as the cut moves has one sign, and it is the good one", max(np.abs(leaks)) > .05 and min(slopes) > -1e-12, f"leak {min(leaks):+.2f} to {max(leaks):+.2f}, change {min(slopes):.2f} to {max(slopes):.2f}")

off, gap_ = 0, []
for _ in range(20):
    v = rng.normal(size=48) + 1j * rng.normal(size=48)                   # A X B E pure, E = clock, edge and all the rest
    v /= np.linalg.norm(v)
    full, d4 = np.outer(v, v.conj()), (2, 2, 2, 6)
    s = lambda k: ent(ptrace(full, d4, k))
    sig = ptrace(full, d4, [0, 1, 2])
    o = big_o(sig, 2, 2, 2)
    e0 = np.trace(sig @ o).real
    cmi = s([1, 2]) + s([2, 3]) - s([2]) - s([1, 2, 3])
    off = max(off, abs(e0 - cmi))
    gap_.append((np.linalg.eigvalsh(o)[0] - e0, e0))
check("THE CATCH: row 5 speaks of changes, and <O> in the empty state itself is I(X : rest | B), what the strip shares with clock and edge. It is zero if all is settled together, else not", off < 1e-10 and min(e for _, e in gap_) > .1, f"{off:.0e}")
check("So a state may lie below the empty state, by that much and no more", max(g for g, _ in gap_) < -1e-3 and all(g >= -e - 1e-10 for g, e in gap_), f"deepest {min(g for g, _ in gap_):.2f} with allowance {gap_[int(np.argmin([g for g, _ in gap_]))][1]:.2f}")

print("--- 2. Purity in a finite room")
bad = []
for dA, dX, dB in ((4, 2, 4), (8, 2, 4), (4, 2, 8), (6, 3, 6)):
    v = rng.normal(size=dA * dX * dB) + 1j * rng.normal(size=dA * dX * dB)
    v /= np.linalg.norm(v)
    rk = lambda m: int(np.linalg.matrix_rank(m, tol=1e-10))
    full = [rk(v.reshape(dA, -1)) == min(dA, dX * dB) == dX * dB, rk(v.reshape(dA * dX, dB)) == dA * dX]
    bad.append(not all(full))
check("If the whole is settled and the cut can move, some side always has questions with odds zero (needs dim A >= X B and B >= A X, so X = 1). There K is infinite", all(bad))

print("--- 3. A far clock and an edge")
sz, sx, i2 = np.diag([1., -1]), np.array([[0, 1.], [1, 0]]), np.eye(2)


def site(op, k, n):
    out = np.eye(1)
    for j in range(n):
        out = np.kron(out, op if j == k else i2)
    return out


n = 5
H = sum(-site(sz, k, n) @ site(sz, k + 1, n) for k in range(n - 1)) + sum(-.9 * site(sx, k, n) - .3 * site(sz, k, n) for k in range(n))
eM, uM = np.linalg.eigh(H)
eC = np.arange(6.)
dimsM = (4, 2, 4)
out = []
for S0 in (np.inf, 200., 50.):
    x = (eM - eM[0])[:, None] + eC[None, :]
    lw = -x - (0 if np.isinf(S0) else x ** 2 / (2 * S0))                 # ways of the edge, bent as in turn 1
    p = np.exp(lw); p /= p.sum()
    sigMC = sum(np.kron(uM @ np.diag(p[:, c]) @ uM.T, np.diag((np.arange(6) == c).astype(float))) for c in range(6))
    sM = ptrace(sigMC, (32, 6), [0])
    o1 = np.linalg.eigvalsh(big_o(sM, *dimsM))
    o2 = np.linalg.eigvalsh(big_o(sigMC, 4, 2, 24))                      # the clock counted with the right side
    A = rng.normal(size=(32, 32)); ev, uu = np.linalg.eigh(A + A.T)
    U = (uu * np.exp(.05j * ev)) @ uu.conj().T
    r = U @ sM @ U.conj().T
    f = lambda q: ent(ptrace(q, dimsM, [1, 2])) - ent(ptrace(q, dimsM, [0]))
    out.append((S0, o1[0], o2[0], f(r) - f(sM)))
check("Clock left out, or counted with the far right: O >= 0 in both cases, flat edge or bent", all(a > -1e-9 and b > -1e-9 for _, a, b, _ in out), "; ".join(f"S0 = {s:g}: {a:.3f}, {b:.3f}" for s, a, b, _ in out))
check("A push on the matter alone changes S(right) - S(left) by an amount that does not fall with the room", min(abs(q[3]) for q in out) > 1e-4 and abs(out[0][3]) > 1e-3, ", ".join(f"{q[3]:+.4f}" for q in out))

cold = []
for b_ in (1., 2., 4., 8.):
    q = np.exp(-b_ * (eM - eM[0])); q /= q.sum()
    sM = uM @ np.diag(q) @ uM.T
    o = big_o(sM, *dimsM)
    cold.append((b_, np.trace(sM @ o), eM[1] - eM[0]))
cr = -np.diff(np.log([c[1] for c in cold])) / np.diff([c[0] for c in cold])
check("The allowance I(X : rest | B) is the warmth of the room inside the strip. It dies out as the room gets cold against the gap of the matter", np.all(np.diff([c[1] for c in cold]) < 0) and cold[-1][1] < 1e-3, "; ".join(f"beta {b_:g}: {v:.1e}" for b_, v, _ in cold) + f". Last rate {cr[-1]:.2f}, gap {cold[0][2]:.2f}")

print("--- 4. The flow of K, on complete sectors of the clock")
m, nc, beta = 3, 9, np.log(2)
th = np.exp(-beta * np.arange(m)); th /= th.sum()


def carried(a):
    o = np.zeros((m * nc, m * nc), complex)
    for i in range(m):
        for j in range(m):
            for c in range(nc):
                if 0 <= c + j - i < nc:
                    o[i * nc + c + j - i, j * nc + c] += a[i, j]
    return o


tot = np.add.outer(np.arange(m), np.arange(nc)).ravel()
lev = np.repeat(np.arange(m), nc)
sup = (tot >= m - 1) & (tot <= nc - 1)
w = rng.uniform(.2, 1, m + nc)                                           # any odds for the sectors
rho = np.where(sup, th[lev] * w[tot], 0); rho /= rho.sum()
a = rng.normal(size=(m, m)) + 1j * rng.normal(size=(m, m))
ca, P = carried(a), np.diag(sup.astype(float))
ph = np.where(sup, np.exp(-1j * .7 * np.log(np.where(sup, rho, 1))), 0)
flow = (ph[:, None] * ca) * ph.conj()[None, :]
want = P @ carried(np.exp(1j * .7 * beta * np.subtract.outer(np.arange(m), np.arange(m))) * a) @ P
check("There the flow of K moves the carried questions exactly as the warm flow of the matter does, whatever the odds of the sectors", np.allclose(flow, want, atol=1e-12) and np.allclose(ca @ P, P @ ca))
q0 = np.exp(-beta * tot); q0 /= q0.sum()
ph0 = np.exp(-1j * .7 * np.log(q0))
check("In the state with all D ways alike the flow of K does nothing to them", np.allclose((ph0[:, None] * ca) * ph0.conj()[None, :], ca))
unif = np.exp(-beta * np.arange(nc)); unif /= unif.sum()
frac = [1 - np.sum((np.outer(th, np.exp(-beta * np.arange(k)) / np.sum(np.exp(-beta * np.arange(k))))).ravel()[(lambda t: (t >= m - 1) & (t <= k - 1))(np.add.outer(np.arange(m), np.arange(k)).ravel())]) for k in (9, 30, 200)]
check("Odds of the empty state outside complete sectors: they do not go away with more clock levels (Astra, turn 2)", min(frac) > .3 and abs(frac[1] - frac[2]) < 1e-6, ", ".join(f"{f:.3f}" for f in frac))

print("--- 5. Across a gap")


def corr(K):
    v, u = np.linalg.eigh(K)
    return (u / (2 * np.sqrt(v))) @ u.T, (u * (np.sqrt(v) / 2)) @ u.T


def S_of(X, Pm, idx):
    idx = np.asarray(idx)
    x, p_ = X[np.ix_(idx, idx)], Pm[np.ix_(idx, idx)]
    v, u = np.linalg.eigh(x)
    r = (u * np.sqrt(np.maximum(v, 0))) @ u.T
    nu = np.sqrt(np.maximum(np.linalg.eigvalsh(r @ p_ @ r), .25))
    hi, lo = nu + .5, nu - .5
    return float(np.sum(hi * np.log(hi) - np.where(lo > 1e-14, lo * np.log(np.where(lo > 1e-14, lo, 1)), 0)))


def chain(n_, mu2):
    return np.diag(np.full(n_, 2. + mu2)) - np.eye(n_, k=1) - np.eye(n_, k=-1)


gl, wl = np.polynomial.legendre.leggauss(14)
u_ = (gl + 1) / 2
ks, wk = np.pi * u_ ** 3, 3 * np.pi * u_ ** 2 * wl / 2                    # crowded near k = 0
gaps = (1, 2, 3, 4, 6, 8, 11)


def slab(m2, gaps, nn):
    s_cut, I = 0., np.zeros(len(gaps))
    for i in range(14):
        for j in range(i + 1):
            wgt = wk[i] * wk[j] * (1 if i == j else 2) / np.pi ** 2
            X, Pm = corr(chain(nn, m2 + 4 * np.sin(ks[i] / 2) ** 2 + 4 * np.sin(ks[j] / 2) ** 2))
            s_cut += wgt * S_of(X, Pm, range(nn // 2))
            for t, d in enumerate(gaps):
                a0 = (nn - d) // 2
                I[t] += wgt * (S_of(X, Pm, range(a0)) + S_of(X, Pm, range(a0 + d, nn)) - S_of(X, Pm, range(a0, a0 + d)))
    return s_cut, I


s_cut, I = slab(0., gaps, 240)
s_70, I70 = slab(0., gaps, 70)
eff = np.array(gaps) + 1.                                                # distance between the nearest places
fit = np.polyfit(eff[3:], 1 / np.sqrt(I[3:]), 1)                         # I = k / (d - d0)^2
kap = 1 / fit[0] ** 2
fit70 = 1 / np.polyfit(eff[3:], 1 / np.sqrt(I70[3:]), 1)[0] ** 2
resid = np.max(np.abs(np.polyval(fit, eff[3:]) * np.sqrt(I[3:]) - 1))
print("     distance (steps)" + "".join(f"{int(e):10d}" for e in eff))
print("     shared per area " + "".join(f"{v:10.2e}" for v in I))
print("     over the cut    " + "".join(f"{v / s_cut:10.2e}" for v in I))
check("Massless field in 3 dimensions: two half rooms share about k A/d^2 across a gap d, against s A for the cut", resid < .005 and .0050 < kap < .0056, f"s = {s_cut:.4f} per step^2, k = {kap:.4f} from k/(d - {-fit[1] / fit[0]:.2f})^2, fit good to {resid:.0e}. In a box of 70 steps k comes out as {fit70:.4f}, so 0.0053 may still rise a little")
ms, Im = slab(1., (2, 4, 6), 70)
rate = -np.diff(np.log(Im)) / 2
check("With a mass it falls exponentially, about like e^(-2 m d)", np.all(np.diff(np.log(Im)) < -2) and abs(rate[-1] / (2 * np.arccosh(1.5)) - 1) < .35, f"rate {rate[-1]:.2f} per step, 2 m(grid) = {2 * np.arccosh(1.5):.2f}")
pl = 1.616e-35
check("Planck steps, one meter: part of the price below 1e-70. But the number itself, k A/d^2, is the same in every room, however large", 1e-73 < kap / s_cut * pl ** 2 < 1e-69, f"{kap / s_cut * pl ** 2:.0e}; {kap:.4f} for A = d^2")


def wedge(side):
    """S(A) + S(B) - S(A or B) - S(A and B) for two half rooms that cross at a right angle, per step of the edge"""
    tot = 0.
    K1 = chain(side, 0.)
    idx = np.arange(side * side).reshape(side, side)
    h_ = side // 2
    for k, wt in zip(ks[::1], wk):
        K2 = np.kron(K1, np.eye(side)) + np.kron(np.eye(side), K1) + 4 * np.sin(k / 2) ** 2 * np.eye(side ** 2)
        X, Pm = corr(K2)
        A_, B_ = idx[:h_].ravel(), idx[:, :h_].ravel()
        both, any_ = idx[:h_, :h_].ravel(), np.union1d(A_, B_)
        tot += wt / np.pi * (S_of(X, Pm, A_) + S_of(X, Pm, B_) - S_of(X, Pm, any_) - S_of(X, Pm, both))
    return tot


w8, w12 = wedge(8), wedge(12)
check("But where a cut has an EDGE, D fails already by a term that goes with its length: relative size (step/length), not (step/length)^2", w12 > 1e-3 and abs(w12 / w8 - 1) < .1, f"{w8:.5f}, {w12:.5f} per step of edge")
M_ = 96
kk = 2 * np.pi * np.arange(M_) / M_
om = np.sqrt(sum(4 * np.sin(x / 2) ** 2 for x in np.ix_(kk, kk, kk)))
inv = np.where(om > 0, 1 / np.where(om > 0, om, 1), 0)
Xr, Pr = np.fft.ifftn(inv).real / 2, np.fft.ifftn(om).real / 2
rr = np.array([3, 4, 6, 8, 11])
far = []
for r in rr:
    X = np.array([[Xr[0, 0, 0], Xr[r, 0, 0]], [Xr[r, 0, 0], Xr[0, 0, 0]]])
    Pm = np.array([[Pr[0, 0, 0], Pr[r, 0, 0]], [Pr[r, 0, 0], Pr[0, 0, 0]]])
    far.append(S_of(X, Pm, [0]) + S_of(X, Pm, [1]) - S_of(X, Pm, [0, 1]))
pf = np.polyfit(np.log(rr), np.log(far), 1)[0]
check("Two small patches share like 1/r^4. The sum over all patches of a plane, or of a room, converges", abs(pf + 4) < .5, f"power {pf:.2f}")
Is, Ss = [], []
for l in (8, 16, 32):
    X, Pm = corr(chain(12 * l, 0.))
    a0 = 5 * l - l // 2
    A_, B_ = range(a0, a0 + l), range(a0 + 2 * l, a0 + 3 * l)
    Is.append(S_of(X, Pm, A_) + S_of(X, Pm, B_) - S_of(X, Pm, list(A_) + list(B_)))
    Ss.append(S_of(X, Pm, A_))
check("In ONE dimension of space the shared amount does not fall with the grid at all, and the price grows only like a logarithm. There D is not even nearly true", np.ptp(Is) / Is[-1] < .1 and Ss[-1] / Ss[0] < 1.6, "shared " + ", ".join(f"{v:.3f}" for v in Is) + "; price " + ", ".join(f"{v:.2f}" for v in Ss))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
