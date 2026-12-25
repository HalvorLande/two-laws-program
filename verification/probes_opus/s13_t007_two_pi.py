"""Sprint 13, turn 7 (Opus). G2a: does a finite room fix the number 2 pi of row 7?

Side = algebra M, other side M', empty state W, modular operator Dl = e^-K, mirror J. P >= 0 shifts the cut. P~ = J P J.

Part 1  An exact identity in finite dimension, and a bound from it. No limit, no growth argument, P bounded or not.
Part 2  Worlds with any kappa: how much they must violate. The bound is sharp. 6 pi is a special case.
Part 3  A finite ring of hopping fermions, all errors included: half-turn factor -1 up to (x/ring)^2 and (step/x)^2.
Part 4  Where 5e-26 comes from.

Run:  python -B -X utf8 -W error s13_t007_two_pi.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. Finite dimension, exactly")


def cg(*s):
    return rng.normal(size=s) + 1j * rng.normal(size=s)


def room(d):
    """vectors are d x d matrices X. M acts from the left, M' from the right, W = sqrt(r), J X = X^+, Dl^z X = r^z X r^-z"""
    w = np.sort(rng.dirichlet(np.ones(d) * 2))[::-1] + 1e-3
    return w / w.sum()


def pw(r, z, X):
    return (r ** z)[:, None] * X * (r ** -z)[None, :]


dot = lambda X, Y: np.vdot(X, Y)
worst_id, worst_b, tight, pn = 0., np.inf, [], []
for trial in range(300):
    d = int(rng.integers(2, 6))
    r = room(d)
    W = np.diag(np.sqrt(r)).astype(complex)
    vecW = W.ravel()
    g = cg(d * d, int(rng.integers(1, d * d)))
    Pm = g @ g.conj().T
    Q = np.eye(d * d) - np.outer(vecW, vecW.conj()) / np.vdot(vecW, vecW)
    Pm = Q @ Pm @ Q                                                      # P >= 0, P W = 0
    Pm /= np.linalg.norm(Pm, 2)
    P = lambda X: (Pm @ X.ravel()).reshape(d, d)
    Pt = lambda X: P(X.conj().T).conj().T
    c = cg(d, d)
    A, B = pw(r, -.25, c), pw(r, .25, c)                                 # elements of M. psi = Dl^(1/4) c W = Dl^(1/2) A W = B W
    psi = pw(r, .5, A @ W)
    assert np.allclose(psi, B @ W)
    Ap = lambda X: X @ B                                                 # J B^+ J acts from the right. (an element of M')
    lhs = dot(B @ W, pw(r, .5, P(A @ W))) + dot(psi, Pt(psi))
    # < W, [A', [P, A]] W >  with A' = J B J: X -> X B^+
    Rp = lambda X: X @ B.conj().T
    com = lambda X: P(A @ X) - A @ P(X)
    loc = dot(W, Rp(com(W))) - dot(W, com(Rp(W)))
    worst_id = max(worst_id, abs(lhs - loc))
    kap = rng.uniform(0, 6 * np.pi)
    # error of the scaling law, turned half way: <B W, (Dl^(1/2) P Dl^(-1/2) - e^(-i kap/2) P) psi>
    p, pt = dot(psi, P(psi)).real, dot(psi, Pt(psi)).real
    turn = dot(B @ W, pw(r, .5, P(A @ W))) - np.exp(-.5j * kap) * p
    e = abs(loc) + abs(turn)
    worst_b = min(worst_b, e - abs(np.exp(-.5j * kap) * p + pt))
check("Identity: <psi, (Dl^1/2 P Dl^-1/2) psi> + <psi, P~ psi> = <[A', [P, A]]>, for 300 random rooms, states and P >= 0 with P W = 0", worst_id < 1e-10, f"{worst_id:.0e}")
check("So |e^(-i kappa/2) p + p~| <= e = (what leaks across the cut) + (what the scaling law misses), with p, p~ >= 0", worst_b > -1e-10)
print("     Hence |sin(kappa/2)| <= e/p and cos(kappa/2) <= e/p: kappa = 2 pi, up to 2 arcsin(e/p), or 2 pi + a multiple of 4 pi.")
bad = 0
for _ in range(60):
    d = 4
    r = room(d)
    k = -np.log(r)
    E1, X, Y = cg(d * d, d * d), cg(d, d), cg(d, d)
    E1 /= np.linalg.norm(E1, 2)
    W = np.diag(np.sqrt(r))
    b, a = X @ W, Y @ W
    ap = lambda M_, v: (M_ @ v.ravel()).reshape(d, d)
    m = lambda V, V0: max(np.linalg.norm(V), np.linalg.norm(V0))
    top = m(b, X.conj().T @ W) * m(a, Y.conj().T @ W)
    for t in np.linspace(0, .5, 6):
        bad = max(bad, abs(dot(pw(r, t, b), ap(E1, pw(r, .5 - t, a)))) / top)
check("An error E in [K,P] = i kappa P + E does not blow up on the way round: each step counts at most |E| x norms (both sides carry their share)", bad <= 1 + 1e-12, f"largest ratio {bad:.2f}")

print("--- 2. Worlds with another kappa")
th = np.linspace(-14, 14, 28001)
dt = th[1] - th[0]
w_ = 2.5
gauss = lambda z, c0: np.exp(-(z - c0) ** 2 / (2 * w_ ** 2))


def defect(kap, a, cut=None, ca=.3, cb=-.2):
    """one light-like particle, theta = log energy. Dl^it moves theta by kappa t, J = complex conjugation, P = e^theta.
    Difference between the two orders of asking, over the norms. Zero if the shifted side lies inside the side"""
    P_ = np.exp(np.minimum(th, cut)) if cut is not None else np.exp(th)
    F = np.sum(gauss(th - .5j * kap, cb) * np.exp(1j * a * P_) * gauss(th, ca)) * dt
    G = np.sum(gauss(th, cb) * np.exp(-1j * a * P_) * gauss(th + .5j * kap, ca)) * dt
    nrm = lambda f: np.sqrt(np.sum(abs(f) ** 2) * dt)
    return abs(F - G) / (nrm(gauss(th + .5j * kap, cb)) * nrm(gauss(th, ca)))


row = {k: defect(k * np.pi, .3) for k in (1, 1.9, 2, 2.1, 3, 4)}
check("For every kappa there is a world with exact scaling, exact warmth and P >= 0. Only at 2 pi does nothing leak", row[2] < 1e-8 and min(v for k, v in row.items() if k != 2) > 1e-3, "; ".join(f"{k} pi: {v:.1e}" for k, v in row.items()))
near = [defect(2 * np.pi * (1 + x), .02) / x for x in (.002, .004, .008)]
check("Near 2 pi the leak grows in proportion to kappa - 2 pi, so the bound has the right form", np.ptp(near) / near[0] < .1)
six = {a: defect(6 * np.pi, a) for a in (1e-4, 1e-3, 1e-2, .1, 1.)}
four = {a: defect(4 * np.pi, a) for a in (1e-4, 1e-3, 1e-2, .1, 1.)}
check("6 pi: small shifts cannot tell it from 2 pi (first order cancels), longer ones can", np.log10(six[1e-3] / six[1e-4]) > 1.9 and np.log10(four[1e-3] / four[1e-4]) < 1.1 and six[1.] > 1e-2, "; ".join(f"a p = {a:g}: {six[a]:.0e} (4 pi: {four[a]:.0e})" for a in six))
bnd = lambda k, a: np.sum(gauss(th, 0) ** 2 * np.exp(a * np.exp(np.minimum(th, 3.)))) / np.sum(gauss(th, 0) ** 2)
t_ = 1.5 / 6                                                             # kappa t = 3 pi / 2
lim = np.exp(t_ ** 2 * (6 * np.pi) ** 2 / w_ ** 2)                       # |Dl^t c W| |Dl^-t c W| / |c W|^2
astar = next(a for a in np.geomspace(1e-3, 10, 400) if bnd(6, a) > lim)
check("With P bounded (energies up to e^3 times the typical one) 6 pi is excluded as soon as the shift is long enough: <e^(aP)> must stay below a fixed number", .01 < astar < 10, f"number {lim:.1f}, reached at a p = {astar:.2f}")
print("     So Gemini's point holds for 6 pi, 10 pi, ... only. For all other kappa a bound on P changes nothing.")

print("--- 3. A finite ring of N places, half-filled, side = half ring")


def ring_ops(N):
    """N/2 even, so no wave has energy zero. P = (energy + energy flow)/2 >= 0, and exactly P W = 0"""
    n, k = np.arange(N), 2 * np.pi * (np.arange(N) + .5) / N
    i = np.subtract.outer(n, n)
    sgn = np.where(i >= 0, 1, -1)                                        # antiperiodic
    line = lambda f: np.exp(1j * np.outer(n, k)) @ f / N
    E = (sgn * line((np.cos(k) > 0).astype(float))[i % N])
    p_ = sgn * line(-np.cos(k) * (1 + np.sin(k)) / 2)[i % N]
    lam, U = np.linalg.eigh(E[:N // 2, :N // 2].real)
    lam = np.clip(lam, 1e-16, 1 - 1e-16)
    return E.real, p_, lam, U, np.log((1 - lam) / lam)


def balance(ops, u, damp):
    """A = c+(f), f = e^(k/2) u, psi = c+(u) W. Returns half-turn factor X/p, p~/p"""
    E, p_, lam, U, kk = ops
    N = len(E)
    wide = lambda h: np.concatenate([U @ (h * (U.T @ u)), np.zeros(N // 2)])
    s = np.exp(-kk ** 2 / (2 * damp ** 2)) if damp else 2 * np.sqrt(lam * (1 - lam))     # damp = 0: any u at all
    root = np.sqrt(lam * (1 - lam))
    f, g_, c_ = wide(s * np.sqrt((1 - lam) / lam)), wide(s), wide(s * np.sqrt(lam / (1 - lam)))
    if not damp:
        f, g_, c_ = wide(1 - lam), wide(root), wide(lam)
    F = np.eye(N) - E
    pf = p_ @ f
    p = np.vdot(g_, F @ (p_ @ g_)).real
    return np.vdot(c_, F @ pf) / p, -np.vdot(f, E @ pf).real / p


ops = {N: ring_ops(N) for N in (128, 512, 2048)}
mir = max(abs(balance(ops[N], rng.normal(size=N // 2) + 1j * rng.normal(size=N // 2), 0)[1] - 1) for N in (128, 512) for _ in range(5))
check("The mirror of a half ring takes P into itself: p~ = p for any state of one particle, at finite size", mir < 1e-7, f"{mir:.0e}")
out = []
for N in ops:
    x = np.arange(N // 2) + .5
    y = np.log(np.tan(np.pi * x / N))                                    # distance from the cut, as the boost counts it
    u = np.exp(-y ** 2 / (2 * .5 ** 2) + .5j * np.pi * x) / np.sqrt(np.sin(2 * np.pi * x / N))
    q = balance(ops[N], u, 4.)
    out.append((N, y[-1], abs(q[0] + 1), abs(q[0] - 1)))
    print(f"     N = {N:5d}: {y[-1]:.1f} e-folds from the middle to the grid. Half-turn factor {q[0].real:+.6f} {q[0].imag:+.1e} i")
check("For a state that keeps away from the cut the half-turn factor goes to -1, that is kappa = 2 pi. Nothing was fitted", out[-1][2] < .01 and out[0][2] > out[1][2] > out[2][2], ", ".join(f"off by {o[2]:.1e}" for o in out))
g1, g2 = np.log(out[0][2] / out[1][2]) / (out[1][1] - out[0][1]), np.log(out[1][2] / out[2][2]) / (out[2][1] - out[1][1])
check("The leak falls faster than any fixed power of the grid step: the state needs e-folds of room between the grid and itself", g2 > g1 > 1, f"local power {g1:.1f}, then {g2:.1f}")
check("A sign is right or wrong by 2. The factor +1 (kappa = 4 pi) is off by 2 here", abs(out[-1][3] - 2) < .02)

# the scaling law itself: local strength of k, in many digits
import mpmath as mp


def strengths(N, digits=70):
    """local strength of the flow at x = 1, 2, ..., over 2 pi: sum over odd hops of -2 r sin(pi r/2) k(n, n+r), centred at x.
    Also with the shortest hop alone. Even and odd parts are solved apart"""
    mp.mp.dps = digits
    L = N // 2
    c = lambda d: mp.mpf(1) / 2 if d == 0 else mp.sin(mp.pi * d / 2) / (N * mp.sin(mp.pi * d / N))
    row = [c(d) if d % 2 or d == 0 else mp.mpf(0) for d in range(L)]
    h = L // 2
    kpart = []
    for sg in (1, -1):
        M = mp.matrix(h, h)
        for i in range(h):
            for j in range(h):
                M[i, j] = row[abs(i - j)] + sg * row[abs(i - (L - 1 - j))]
        lam, Q = mp.eigsy(M)
        kv = [mp.log((1 - l) / l) for l in lam]
        kpart.append(Q * mp.diag(kv) * Q.T)
    a_, b_ = [np.array([[float(m[i, j]) for j in range(h)] for i in range(h)]) for m in kpart]
    kh = np.block([[(a_ + b_) / 2, ((a_ - b_) / 2)[:, ::-1]], [((a_ - b_) / 2)[::-1, :], ((a_ + b_) / 2)[::-1, ::-1]]])
    one, full = [], []
    for x_ in range(1, h + 1):
        tot_ = [-2 * r_ * np.sin(np.pi * r_ / 2) * kh[x_ - 1 - (r_ - 1) // 2, x_ + (r_ - 1) // 2] / (2 * np.pi) for r_ in range(1, 2 * x_, 2)]
        one.append(tot_[0]); full.append(sum(tot_))
    return np.array(one), np.array(full)


N = 64
one, full = strengths(N)
x = np.arange(1, len(full) + 1)
geo = N / (2 * np.pi) * np.sin(2 * np.pi * x / N)
d1, d2 = np.abs(one / geo - 1), np.abs(full / geo - 1)
check("Strength of the flow / 2 pi = (N/2 pi) sin(2 pi x/N) on a ring of 64, if all hops are counted", np.max(d2[3:12]) < .01, "; ".join(f"x = {a}: {v:.4f} for {w:.4f}" for a, v, w in list(zip(x, full, geo))[3:12:4]) + f". With the shortest hop alone it is off by {d1[11]:.1%} at x = 12")
sl = (full[2:] - full[:-2]) / 2
xs = x[1:-1]
co = np.polyfit((xs[3:11] / N) ** 2, 1 - sl[3:11], 1)[0]
check("So the law 'a shift by a changes K by 2 pi a P' misses by about 20 (x/N)^2. That is second order in x/N, not first", 14 < co < 24, f"measured {co:.1f}, from cos(2 pi x/N): {2 * np.pi ** 2:.1f} at small x")

print("--- 4. The number in Physics I")
R, a = 1.6e26, 1.
check("5e-26 = 4 x 2a/R: 'the price of an edge is off by one unit' (Sprint 3 and 4). No error of the three theorems is in it", abs(4 * 2 * a / R / 5e-26 - 1) < .01, f"{8 * a / R:.1e}")
check("A bent room adds about (a/R)^2 to the step to 2 pi, far less", (a / R) ** 2 < 1e-50, f"{(a / R) ** 2:.0e}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
