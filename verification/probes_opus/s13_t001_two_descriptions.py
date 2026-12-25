"""Sprint 13, turn 1 (Opus). G1a: from 'all D ways alike' (row G) to 'the matter is warm' (row 5), in finite rooms.

Room = matter x clock. Edge = W(i,c) ways when the matter is in level i and the clock in level c. In the empty state all
D = sum W ways are alike. x = beta * energy throughout, so 'K of the matter' has the unit one.
The room's own questions are those that leave the total energy alone: blocks of fixed x_i + x_c.

Part 1  The whole Hilbert space, D = 210, W = 2^(s-x) in whole numbers. Every identity, for LARGE changes, with coherence.
Part 2  The exact error of the step from room to matter, and who can make it large.
Part 3  A room whose edge bends (Schwarzschild-de Sitter). Worst case by linear programming. Fall with log D, not with D.
Part 4  Whole numbers of ways, clock spacing, a force between matter and clock.
Part 5  What does NOT carry over: products of questions, and so the flow of K. And the repair: a clock with energy to spare.
Part 6  Second order.

Run:  python -B -X utf8 -W error s13_t001_two_descriptions.py [seed]
"""
import sys

import numpy as np
from scipy.optimize import linprog

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def ent(r):
    v = np.linalg.eigvalsh(r) if np.ndim(r) == 2 else np.asarray(r)
    v = v[v > 1e-15]
    return float(-np.sum(v * np.log(v)))


def logm(r):
    v, u = np.linalg.eigh(r)
    return (u * np.log(v)) @ u.conj().T


def rel(r, s):
    return float(np.real(-ent(r) - np.trace(r @ logm(s))))


print("--- 1. The whole space, one by one")
ln2, nM, nC, s = np.log(2), 3, 4, 6
lev = [(i, c) for i in range(nM) for c in range(nC)]                     # energies i and c, beta = ln 2
W = np.array([2 ** (s - i - c) for i, c in lev])
D = int(W.sum())
room_of = np.repeat(np.arange(len(lev)), W)                              # each of the D ways: which (i,c)
edge_of = np.concatenate([np.arange(w) for w in W])                      # and which way of the edge
tot = np.array([i + c for i, c in lev])
EM, EC = np.array([i for i, c in lev]), np.array([c for i, c in lev])


def reduce_room(R):
    """trace over the edge. Edge spaces of different total energy are different spaces"""
    out = np.zeros((len(lev),) * 2, dtype=complex)
    for a in range(D):
        for b in range(D):
            if edge_of[a] == edge_of[b] and tot[room_of[a]] == tot[room_of[b]]:
                out[room_of[a], room_of[b]] += R[a, b]
    return out


def lift(r):
    """room state r, edge evenly spread over its W ways"""
    R = np.zeros((D, D), dtype=complex)
    for a in range(D):
        for b in range(D):
            i, j = room_of[a], room_of[b]
            if tot[i] == tot[j] and edge_of[a] == edge_of[b]:
                R[a, b] = r[i, j] / W[i]
    return R


r0 = reduce_room(np.eye(D) / D)
thM, thC = np.exp(-ln2 * np.arange(nM)), np.exp(-ln2 * np.arange(nC))
thM, thC = thM / thM.sum(), thC / thC.sum()
check(f"All D = {D} ways alike. Seen from the room this IS warm matter times warm clock, exactly", np.allclose(r0, np.diag([thM[i] * thC[c] for i, c in lev]), atol=1e-14))
K0 = -logm(r0).real
check("As operators: K(room) = log D - log W. So K = log D - eta A, with no small change in it", np.allclose(K0, np.diag(np.log(D) - np.log(W)), atol=1e-12))


def random_state(mix=1.0):
    """room state, with coherence inside each block of fixed total energy"""
    r = np.zeros((len(lev),) * 2, dtype=complex)
    for x in set(tot):
        idx = np.nonzero(tot == x)[0]
        g = rng.normal(size=(len(idx),) * 2) + 1j * rng.normal(size=(len(idx),) * 2)
        r[np.ix_(idx, idx)] = g @ g.conj().T * rng.uniform(.2, 2)
    r /= np.trace(r).real
    return (1 - mix) * r0 + mix * r


def matter(r):
    """the matter as the clock finds it: <a> = <a carried to the clock's time>. This adds up the blocks"""
    out = np.zeros((nM, nM), dtype=complex)
    for a, (i, c) in enumerate(lev):
        for b, (j, e) in enumerate(lev):
            if i + c == j + e:
                out[i, j] += r[a, b]
    return out


def clock(r):
    out = np.zeros(nC)
    for a, (i, c) in enumerate(lev):
        out[c] += r[a, a].real
    return out


areaop, sig0 = np.log(W), np.diag(thM)
area = lambda r: float(np.sum(np.diag(r).real * areaop))
A0, S0r, S0m = area(r0), ent(r0), ent(sig0)
e1 = e2 = e3 = e4 = 0
for _ in range(40):
    r = random_state()
    dA, dHM, dHC = area(r) - A0, float(np.sum(np.diag(r).real * EM) - thM @ np.arange(nM)), float(clock(r) @ np.arange(nC) - thC @ np.arange(nC))
    full = lift(r)
    e1 = max(e1, abs(ent(full) - (ent(r) + area(r))), abs(ent(r) + area(r) - np.log(D) + rel(r, r0)))
    e2 = max(e2, abs(dA + ln2 * (dHM + dHC)))
    m = matter(r)
    e3 = max(e3, abs(dA + ent(m) - S0m + ln2 * dHC + rel(m, sig0)))
    e4 = max(e4, abs(np.trace(m @ np.diag(np.arange(nM))).real - thM @ np.arange(nM) - dHM))
check("Row G for 40 large random changes: entropy of all D ways = area + S(room) = log D - S(room || empty)", e1 < 1e-10, f"{e1:.1e}")
check("eq:K for the same: area change = - change of <K of matter> - change of <K of clock>. Exact, for large changes", e2 < 1e-12, f"{e2:.1e}")
check("EXACT ERROR: change of area + change of S(matter) = - beta (change of <H clock>) - S(matter || warm)", e3 < 1e-10 and e4 < 1e-12, f"{e3:.1e}")

print("--- 2. Who can make the step fail")
g = np.zeros((len(lev),) * 2, dtype=complex)
for x in set(tot):
    idx = np.nonzero(tot == x)[0]
    q, _ = np.linalg.qr(rng.normal(size=(len(idx),) * 2) + 1j * rng.normal(size=(len(idx),) * 2))
    g[np.ix_(idx, idx)] = q
start = lift(np.diag((lambda v: v / v.sum())(rng.uniform(size=len(lev)))))
rs = reduce_room(start)
rt = g @ rs @ g.conj().T
dM, dC = float(np.sum(np.diag(rt - rs).real * EM)), float(np.sum(np.diag(rt - rs).real * EC))
check("ACT from within the room: matter gains, the clock pays, the area does not move at all. The step is off by all of it",
      abs(area(rt) - area(rs)) < 1e-12 and abs(dM + dC) < 1e-12 and abs(dM) > 1e-3, f"change of <H matter> {dM:+.4f}, of <H clock> {dC:+.4f}, of area {area(rt) - area(rs):+.1e}")
r = r0.copy()
a, b = lev.index((0, 1)), lev.index((1, 0))
r[a, b] = r[b, a] = .5 * np.sqrt(r0[a, a] * r0[b, b]).real
check("Matter and clock may become entangled at no cost: neither the clock alone nor the area sees it", np.allclose(clock(r), thC) and abs(area(r) - A0) < 1e-14 and ent(matter(r)) < S0m - 1e-3)

print("--- 3. A real edge bends")


def bigroot(mu):
    """largest root of rho^3 - rho + mu = 0"""
    return 2 / np.sqrt(3) * np.cos(np.arccos(-1.5 * np.sqrt(3) * mu) / 3)


def logW(x, S0):
    """entropy of the outer edge with a mass in the middle, minus S0. x = 2 pi R M. No rounding loss for large S0"""
    mu = np.asarray(x, float) / S0
    d = -mu * (1 + mu * (1 / 2 + mu * (5 / 8 + mu))) if np.max(mu) < 1e-3 else bigroot(mu) ** 2 - 1
    return S0 * d


mu = 1e-3
check("log W = S0 - x - x^2/(2 S0) - ... (row 'jitter' uses the same bend)", abs((bigroot(mu) ** 2 - 1) - (-mu - mu ** 2 / 2)) < 3 * mu ** 3 and abs(logW(np.array([.999e-3 * 50]), 50.)[0] / 50 - (bigroot(.999e-3) ** 2 - 1)) < 1e-13)


def iota(lw):
    """log of p(i,c)/(p(i)p(c)) for p = W/D"""
    p = np.exp(lw - lw.max())
    p /= p.sum()
    return np.log(p) - np.log(p.sum(1))[:, None] - np.log(p.sum(0))[None, :], p


def worst(io, both):
    """largest |sum dp iota| over sum |dp| = 1, clock left alone (and the matter's odds too, if both)"""
    n, m = io.shape
    rows = [np.outer(np.ones(n), np.arange(m) == c).ravel() for c in range(m)]
    if both:
        rows += [np.outer(np.arange(n) == i, np.ones(m)).ravel() for i in range(n)]
    rows = np.array(rows, float)
    Aeq = np.vstack([np.hstack([rows, -rows]), np.ones((1, 2 * n * m))])
    beq = np.concatenate([np.zeros(len(rows)), [1.]])
    scale = np.abs(io).max()
    sol = linprog(-np.concatenate([io.ravel(), -io.ravel()]) / scale, A_eq=Aeq, b_eq=beq, method="highs")
    return -sol.fun * scale


XM, XC = np.linspace(0, 4, 5), np.linspace(0, 12, 7)
rows = []
for S0 in (1e2, 1e3, 1e4, 1e5, 1e6):
    io, p = iota(logW(XM[:, None] + XC[None, :], S0))
    rows.append((S0, worst(io, False), worst(io, True), (io.max(0) - io.min(0)).max() / 2, XM[-1] * XC[-1] / S0))
R = np.array(rows)
print("      S0 = log(ways)   worst, clock alone   worst, both alone   half the span   x_M x_C / S0")
for q in R:
    print("     " + "".join(f"{v:18.4e}" for v in q))
pw = np.polyfit(np.log(R[1:, 0]), np.log(R[1:, 1]), 1)[0]
check("Error for a change of size 1 that leaves the clock alone: worst case = half the span of log p(i,c)/p(i)p(c) at one c", np.allclose(R[:, 1], R[:, 3], rtol=1e-6))
check("It stays below x_M x_C / S0 and falls like 1/S0 = 1/log D. NOT like 1/D", np.all(R[:, 1] < R[:, 4]) and abs(pw + 1) < .01, f"power {pw:.4f}")
check("Leaving BOTH the matter's odds and the clock's odds alone does not help: links between them still move the area, by x_M x_C/(4 S0)", np.allclose(R[1:, 2], R[1:, 4] / 4, rtol=.05))
io, p = iota(logW(XM[:, None] + XC[None, :], 1e4))
dp = rng.normal(size=p.shape) * p
dp -= p * (dp.sum(0) / p.sum(0))[None, :]
lw = logW(XM[:, None] + XC[None, :], 1e4)
lhs = np.sum(dp * lw) - np.sum(dp.sum(1) * np.log(p.sum(1)))
check("The formula itself: change of (area + S(matter)) = sum dp log p(i,c)/p(i)p(c) at first order, if the clock is left alone", abs(lhs - np.sum(dp * io)) < 1e-9)
G, c_, R_ = 6.674e-11, 2.998e8, 1.6e26
check("For our room and a clock of one kilogram the correction to the warmth is x_C/S0 = 2Gm/(c^2 R)", 1e-54 < 2 * G / (c_ ** 2 * R_) < 1e-52, f"{2 * G / (c_ ** 2 * R_):.1e}")

print("--- 4. Whole numbers, steps, forces")
ok, out = True, []
for S0 in (12., 16., 20., 24., 28.):
    x = 1.03 * np.arange(3)[:, None] + 1.03 * np.arange(6)[None, :]
    w = np.floor(np.exp(S0 - x))
    io, _ = iota(np.log(w))
    e = worst(io, False)
    ok &= e < 1.001 / w.min()
    out.append((np.log(w.sum()), e, 1 / w.min()))
check("Whole numbers of ways cost at most 1/(least number of ways). This part does fall like 1/D", ok, "; ".join(f"log D = {a:.1f}: {b:.1e}" for a, b, _ in out[::2]))
out = []
em = np.array([0, 1 / np.sqrt(2), np.sqrt(3), np.pi])                    # no common step
for n in (8, 16, 32, 64, 128, 256):
    w = 8. / n                                                          # step of the clock = width of the edge's energy bins
    bins = np.floor((em[:, None] + w * np.arange(n)[None, :]) / w + 1e-9)
    io, q = iota(-w * bins)
    Km = -np.log(q.sum(1))
    levels = [set(bins[i].astype(int)) for i in range(4)]
    linked = all(len(levels[i] & levels[j]) > 0 for i in range(4) for j in range(i))
    out.append((n, np.max(np.abs(Km - Km[0] - em)), w, linked, np.abs(io).max()))
check("Matter levels without a common step: the edge must not tell energies closer than the clock's step w. The balance stays exact, and K(matter) is beta H up to beta w",
      all(1e-6 < e <= w and l and z < 1e-12 for _, e, w, l, z in out), "; ".join(f"{n} ticks: {e:.1e} < {w:.1e}" for n, e, w, _, _ in out[1::2]))
sharp = np.unique(np.round(em[:, None] + .5 * np.arange(8)[None, :], 9)).size
check("If the edge tells them exactly, no two levels of matter are ever linked, and the room sees odds only", sharp == 32, "32 levels, 32 blocks")
v = rng.uniform(-1, 1, size=(4, 6))
ok, lst = True, []
for gg in (.1, .01, .001):
    io, _ = iota(-(np.arange(4)[:, None] + np.arange(6)[None, :] + gg * v))
    e = worst(io, False)
    ok &= e <= gg * (v.max() - v.min())
    lst.append(e / gg)
check("A force g v between matter and clock costs at most beta g (span of v), whatever D is", ok and np.std(lst) / np.mean(lst) < .05, f"error/g = {np.mean(lst):.3f}. It does not fall with D")

print("--- 5. What does not carry over: products")


def carried(a, n, k0=0):
    """matter question a, carried to the time of a clock with n levels: sum a_ij |i><j| x (step of the clock by j - i). Levels i of matter = 0, 1, ..."""
    m = a.shape[0]
    out = np.zeros((m * n, m * n), dtype=complex)
    for i in range(m):
        for j in range(m):
            for c in range(n):
                e = c + j - i
                if 0 <= e < n:
                    out[i * n + e, j * n + c] += a[i, j]
    return out


def lab(omega, beta=ln2, m=3):
    n = len(omega)
    th = np.exp(-beta * np.arange(m))
    th /= th.sum()
    return np.diag(np.kron(th, omega)), np.diag(th)


qa, qb = [rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)) for _ in range(2)]
n = 60
warmc = np.exp(-ln2 * np.arange(n))
warmc /= warmc.sum()
rho, sig = lab(warmc)
ca, cb = carried(qa, n), carried(qb, n)
check("One question at a time: the clock finds exactly the warm state", abs(np.trace(rho @ ca) - np.trace(sig @ qa)) < 1e-12)
t1, t2, w1, w2 = np.trace(rho @ ca @ cb), np.trace(rho @ cb @ ca), np.trace(sig @ qa @ qb), np.trace(sig @ qb @ qa)
check("Two in a row, in the empty state: ab and ba have the same average. Warm matter must tell them apart (known since Sprint 2)", abs(t1 - t2) < 1e-12 and abs(w1 - w2) > .05, f"|ab - ba|: room {abs(t1 - t2):.0e}, warm matter {abs(w1 - w2):.2f}")
H = np.kron(np.diag(np.arange(3.)), np.eye(n)) + np.kron(np.eye(3), np.diag(np.arange(float(n))))
top = np.kron(np.eye(3), np.diag((np.arange(n) < n - 3).astype(float)))
kk = np.max(np.abs(H @ ca - ca @ H))
check("So the flow of K(room) moves nothing that the room can ask", kk < 1e-12, "K(room) = beta (H matter + H clock) + const commutes with every carried question")
up, dn = np.zeros((3, 3)), np.zeros((3, 3))
up[1, 0] = dn[0, 1] = 1
short = thM[0] * (1 - np.exp(-ln2))
got = (np.trace(sig @ dn @ up) - np.trace(rho @ carried(dn, n) @ carried(up, n))).real
check("Missing: p(lower)(1 - e^(-beta gap)). It has no D in it", abs(got - short) < 1e-12, f"{got:.4f}")
print("     A clock with energy to spare: even odds on n levels that start at `low`, top far away")
tabl = []
six = (qa, qb, up, dn, qb, qa)
for low in (0, 1, 2, 3):
    om = np.zeros(80)
    om[low:low + 20] = 1 / 20
    rho, sig = lab(om)
    d2 = max(abs(np.trace(rho @ carried(x, 80) @ carried(y, 80)) - np.trace(sig @ x @ y)) for x, y in ((qa, qb), (qb, qa), (dn, up)))
    d6 = abs(np.trace(rho @ np.linalg.multi_dot([carried(z, 80) for z in six])) - np.trace(sig @ np.linalg.multi_dot(six)))
    tabl.append((low, d2, d6))
    print(f"       low = {low}: two questions off by {d2:.1e}, six by {d6:.1e}")
check("If the clock can always pay (low >= the matter's top energy 2), any number of questions comes out EXACTLY warm. The clock's level is total minus matter, so it never needs more",
      min(tabl[1][1:]) > 1e-3 and max(tabl[2][1:] + tabl[3][1:]) < 1e-11)
rowsL = []
for S0 in (1e3, 1e4, 1e5, 1e6):
    low, width = 8, 20
    lw = logW(np.arange(3.)[:, None] + np.arange(low, low + width)[None, :], S0)
    base = np.exp(lw - lw.max())
    base /= base.sum(0)[None, :] * width                                 # clock even over its levels, matter as the edge has it
    pm = base.sum(1)
    io = lw - np.log(pm)[:, None]
    e = np.max(io.max(0) - io.min(0)) / 2
    d = max(abs(np.log(pm[0] / pm[i]) - i) for i in (1, 2))
    rowsL.append((S0, e, d, 2 * (low + width) / S0))
RL = np.array(rowsL)
check("The same clock in a room that bends: area + S(matter) is still first-order still, up to 1/S0, and K(matter) = beta H up to 1/S0",
      np.all(RL[:, 1] < RL[:, 3]) and np.all(RL[:, 2] < 1.01 * RL[:, 3]) and abs(np.polyfit(np.log(RL[:, 0]), np.log(RL[:, 1]), 1)[0] + 1) < .02, "; ".join(f"S0 {a:.0e}: {b:.1e}, {c:.1e}" for a, b, c, _ in RL))
cost = ln2 * (8 + 19 / 2) + np.log(2) - np.log(20)                         # beta <H> + log Z - log(levels)
rr = np.sum([1 / 20 * np.log((1 / 20) / (.5 * .5 ** c)) for c in range(8, 28)])
check("Price: such a clock is not empty space. The room is short of log D by beta <H clock> + log Z - log(levels)", abs(rr - cost) < 1e-9, f"{rr:.2f} for this one, whatever D is")

print("--- 6. Second order")
out = []
for top_x in (2., 4., 8., 16.):
    xs = np.linspace(0, top_x, 9)
    q = np.exp(-xs)
    q /= q.sum()
    # size eps moved to the highest level: when is second order a tenth of first order?
    f = lambda e: (lambda r: np.sum(r * np.log(r / q)))(np.where(np.arange(9) == 8, q + e, q - e * q / (1 - q[8]))) / (e * (top_x - np.sum(q[:8] * xs[:8]) / (1 - q[8])))
    lo, hi = 1e-14, .5
    for _ in range(80):
        mid = np.sqrt(lo * hi)
        lo, hi = (mid, hi) if f(mid) < .1 else (lo, mid)
    out.append((top_x, lo, lo / q[8]))
check("The balance in S needs changes smaller than the odds of the level that gains: size / odds is 0.3 to 9 here", all(.05 < c < 20 for _, _, c in out), "; ".join(f"x = {a:.0f}: size {b:.1e}, {c:.2f} of the odds" for a, b, c in out))
print("     No D enters part 6. eq:K does not need small changes: K = log D - eta A is linear in the state (part 1)")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
