"""Sprint 16, turn 1 (Opus). P2-A, the exact part: one finite dressed algebra, two states on it, full coherence.

Room = matter x clock. Total energy X = H_M + H_C. Edge = W(X) ways, ANY positive whole numbers (here deliberately ragged).
Space: |x, i, e>, i = matter level, x = total energy, clock level c = x - E_i in 0..N-1, e = 1..W(x). D = number of these.
A_D  = everything on matter x clock that leaves X alone = sum over x of Mat(n_x). Trace state tau = 1/D.
hat a = sum a_ij |i><j| x (clock step E_j - E_i), cut off where the clock has no such level.
sigma_b = tau reweighted by exp(b H_C).   sigma_g = tau reweighted so that the clock's energy has the odds g.

Part 1  the algebra.  Part 2  flow of sigma_b.  Part 3  words.  Part 4  entropy as a maximum.
Part 5  the entropy sandwich for coherent, mixed-clock and entangled states.  Part 6  an act and a comparison.

Run:  python -B -X utf8 -W error s16_t001_one_algebra.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def cgauss(*shape):
    return rng.normal(size=shape) + 1j * rng.normal(size=shape)


def ent(r):
    v = np.linalg.eigvalsh(r) if np.ndim(r) == 2 else np.asarray(r, float)
    v = v[v > 1e-15]
    return float(-np.sum(v * np.log(v)))


def logm(r):
    v, u = np.linalg.eigh(r)
    return (u * np.log(v)) @ u.conj().T


def power(r, z):
    v, u = np.linalg.eigh(r)
    return (u * np.exp(z * np.log(v))) @ u.conj().T


def rel(r, s):
    return float(np.real(-ent(r) - np.trace(r @ logm(s))))


print("--- 1. The algebra, in the whole space")
E, N = np.array([0, 1, 1, 3]), 6                                         # two matter levels coincide
dM, m = len(E), int(E.max())
W = np.array([9, 7, 8, 3, 5, 2, 4, 1, 2])                                # ways of the edge at X = 0..N-1+m. No law at all
pairs = [(x, i) for x in range(N + m) for i in range(dM) if 0 <= x - E[i] < N]
P = len(pairs)
xs, lev = np.array([p[0] for p in pairs]), np.array([p[1] for p in pairs])
cs = xs - E[lev]
Wp = W[xs]
room = np.repeat(np.arange(P), Wp)
edge = np.concatenate([np.arange(w) for w in Wp])
D = len(room)
same = (edge[:, None] == edge[None, :]) & (xs[room][:, None] == xs[room][None, :])


def full(r):
    """an element of A_D as a D x D matrix"""
    return r[np.ix_(room, room)] * same


def spread(r):
    """state of the room -> state of all D ways (edge evenly spread)"""
    return full(r / np.sqrt(np.outer(Wp, Wp)))


def hat(a):
    return a[np.ix_(lev, lev)] * (xs[:, None] == xs[None, :])


def hat_by_clock(a):
    """the definition: matter element a_ij times a step of the clock by E_j - E_i"""
    out = np.zeros((P, P), complex)
    pos = {(i, c): k for k, (i, c) in enumerate(zip(lev, cs))}
    for (j, c), k in pos.items():
        for i in range(dM):
            q = pos.get((i, c + E[j] - E[i]))
            if q is not None:
                out[q, k] += a[i, j]
    return out


a, b_, c_ = cgauss(dM, dM), cgauss(dM, dM), cgauss(dM, dM)
HC, HM, X = np.diag(cs.astype(float)), np.diag(E[lev].astype(float)), np.diag(xs.astype(float))
check(f"Space of D = {D} ways, {P} matter-clock levels. Stepping the clock = acting on the matter at fixed total energy", np.allclose(hat(a), hat_by_clock(a)))
gens = [hat(a), hat(a).conj().T, HC]
eye = np.eye(P)
big = np.vstack([np.kron(g, eye) - np.kron(eye, g.T) for g in gens])
sv = np.linalg.svd(big, compute_uv=False)
nul = int(np.sum(sv < 1e-9))
check("The dressed questions and the clock's energy generate ALL of A_D: only functions of X commute with them", nul == N + m, f"commutant dimension {nul} = number of total energies")
check("H_C itself belongs to A_D, and H_C = X - H_M with X central", np.allclose(HC, X - HM) and np.allclose(X @ hat(a), hat(a) @ X) and not np.allclose(HC @ hat(a), hat(a) @ HC))
tau = np.eye(D) / D
fa, fb = full(hat(a)), full(hat(b_))
check("tau is a trace: ab and ba alike. Its flow is trivial", abs(np.trace(tau @ fa @ fb) - np.trace(tau @ fb @ fa)) < 1e-12)


def random_room(kind="any"):
    """a random state on A_D: coherent and entangled inside each block of fixed X"""
    r = np.zeros((P, P), complex)
    for x in range(N + m):
        k = np.nonzero(xs == x)[0]
        g = cgauss(len(k), len(k))
        r[np.ix_(k, k)] = g @ g.conj().T * rng.uniform(.1, 2)
    return r / np.trace(r).real


logW = np.diag(np.log(Wp.astype(float)))
e = 0
for _ in range(10):
    r = random_room()
    R = spread(r)
    e = max(e, abs(ent(R) - (np.log(D) - rel(R, tau))), abs(ent(R) - (ent(r) + np.trace(r @ logW).real)))
check("Counting: S(all ways) = log D - S(rho || tau) = <eta A> + S(room), for coherent and entangled rho and any W", e < 1e-9, f"{e:.1e}")

print("--- 2. The flow of sigma_b")
worst, sign_ok = 0, True
for b in (.3, np.log(2), 1.7):
    h = full(np.diag(np.exp(b * cs)))
    sig = h @ tau
    sig = sig / np.trace(sig).real
    for t in (.4, -2.3, 11.):
        U = power(sig, 1j * t)
        lhs = U @ fa @ U.conj().T
        ut = np.diag(np.exp(-1j * t * b * E))                            # rho_b^{it}, rho_b = exp(-b H_M)/Z
        rhs = full(hat(ut @ a @ ut.conj().T))
        worst = max(worst, np.linalg.norm(lhs - rhs, 2) / np.linalg.norm(a, 2))
        wrong = full(hat(ut.conj().T @ a @ ut))
        sign_ok &= np.linalg.norm(lhs - wrong, 2) > .1
check("EXACT, in operator norm, in the whole space, clock ends included: the flow of sigma_b on hat a is hat of the warm flow of a", worst < 1e-11, f"largest error {worst:.1e}, ragged W, N = {N}")
check("Sign: Delta^{it} a Delta^{-it} = e^{-itK} a e^{+itK}, K = -log rho. The charter has the opposite sign", sign_ok)
b = np.log(2)
sig_r = np.diag(Wp * np.exp(b * cs))
sig_r = sig_r / np.trace(sig_r)
K = -logm(spread(sig_r))
Kc = full(np.diag(-b * cs.astype(float)))
off = np.diag(K - Kc)
check("Why: K(sigma_b) = -b H_C + const. The clock's energy alone. X is central, so -b H_C moves things as +b H_M does", np.ptp(off.real) < 1e-10 and np.allclose(K - np.diag(np.diag(K)), 0, atol=1e-10))
price = rel(spread(sig_r), tau)
formula = b * np.trace(sig_r @ HC).real - np.log(np.sum(Wp * np.exp(b * cs)) / D)
check("K(sigma_b) lies in A_D, so the flow is inner and tau and sigma_b share one algebra. Price S(sigma_b || tau) = b<H_C> - log tau(e^(b H_C))",
      np.linalg.norm(K - full(np.diag(-b * cs + off.real.mean()))) < 1e-9 and abs(price - formula) < 1e-10, f"{price:.4f} = {formula:.4f}")

print("--- 3. Words of any length, at any times")
complete = np.array([np.sum(xs == x) == dM for x in range(N + m)])
leak = float(sum(np.trace(sig_r[np.ix_(xs == x, xs == x)]) for x in range(N + m) if not complete[x]))
rb = np.exp(-b * E)
rb = np.diag(rb / rb.sum())
Q = np.diag(complete[xs].astype(float))
bad, worstw = 0, 0
for n in (1, 2, 3, 6, 12):
    for _ in range(20):
        ops = [cgauss(dM, dM) for _ in range(n)]
        ops = [o / np.linalg.norm(o, 2) for o in ops]
        ts = rng.uniform(-9, 9, size=n)
        moved = [np.diag(np.exp(-1j * t * b * E)) @ o @ np.diag(np.exp(1j * t * b * E)) for o, t in zip(ops, ts)]
        w_room, w_mat = np.eye(P, dtype=complex), np.eye(dM, dtype=complex)
        for o in moved:
            w_room, w_mat = w_room @ hat(o), w_mat @ o
        bad = max(bad, abs(np.trace(sig_r @ Q @ w_room) - (1 - leak) * np.trace(rb @ w_mat)))
        worstw = max(worstw, abs(np.trace(sig_r @ w_room) - np.trace(rb @ w_mat)) / (2 * leak))
check("On total energies that every matter level can reach, all words at all times are EXACTLY warm", bad < 1e-12, f"1 to 12 questions, {bad:.1e}")
check("So |word - warm word| <= 2 (share of the other total energies), for any number of questions", worstw <= 1, f"share here {leak:.3f} (tiny room), worst case used {worstw:.2f} of the bound")

print("--- 4. sigma_b and sigma_g as states of largest entropy")
e1 = e2 = e3 = 0
for _ in range(20):
    r = random_room()
    e1 = max(e1, abs(ent(spread(r)) - (ent(spread(sig_r)) - rel(spread(r), spread(sig_r)) - b * np.trace((r - sig_r) @ HC).real)))
    g = np.array([np.sum(np.diag(r).real[cs == c]) for c in range(N)])
    Nc = np.array([np.sum(Wp[cs == c]) for c in range(N)])
    sg = np.diag(Wp * (g / Nc)[cs])
    e2 = max(e2, abs(ent(spread(r)) - (ent(spread(sg)) - rel(spread(r), spread(sg)))))
    kd = np.diag(-logm(spread(sg))).real - (np.log(Nc) - np.log(g))[cs][room]
    e3 = max(e3, np.ptp(kd))
check("S(rho) = S(sigma_b) - S(rho || sigma_b) - b(change of <H_C>): of all states with this MEAN clock energy, sigma_b is the emptiest", e1 < 1e-9, f"{e1:.1e}")
check("S(rho) = S(sigma_g) - S(rho || sigma_g) if the clock keeps its odds g. So eta dA + dS(room) = 0 at first order, any W, any coherence, entangled or not", e2 < 1e-9, f"{e2:.1e}")
check("K(sigma_g) = log N(H_C) - log g(H_C) + const, N(c) = sum_j W(E_j + c). Again the clock's energy alone", e3 < 1e-9, f"{e3:.1e}")

print("--- 5. The entropy sandwich")


def twirl(R):
    """what A_D sees of a state on matter x clock (index (i, c)): blocks of fixed X"""
    t = (E[:, None] + np.arange(N)[None, :]).ravel()
    return R * (t[:, None] == t[None, :])


def deph(r, lab):
    return r * (lab[:, None] == lab[None, :])


ran = np.arange(N)
low = up = upk = 1e9
ratio = 0
vn = []
for trial in range(400):
    g = cgauss(dM, rng.integers(1, dM + 1))
    rM = g @ g.conj().T
    rM /= np.trace(rM).real
    k = 1 if trial % 2 else rng.integers(1, N + 1)
    g = cgauss(N, k)
    rC = g @ g.conj().T
    rC /= np.trace(rC).real
    gc = np.diag(rC).real
    err = ent(twirl(np.kron(rM, rC))) - ent(rM) - ent(gc)
    A_M = ent(deph(rM, E)) - ent(rM)
    low, up = min(low, err), min(up, A_M - err)
    ratio = max(ratio, err / A_M)
    vn.append(abs(ent(twirl(np.kron(rM, rC))) - ent(rM) - ent(rC)))
    if k == 1:                                                           # clear clock state: a sharper ceiling
        lam, vec = np.linalg.eigh(rM)
        f = np.linalg.eigh(rC)[1][:, -1]
        ceil = 0
        for l, v in zip(lam, vec.T):
            if l > 1e-13:
                gam = np.array([[np.sum(np.where((ran + E[j] - E[i] >= 0) & (ran + E[j] - E[i] < N), f[np.clip(ran + E[j] - E[i], 0, N - 1)].conj() * f, 0)) for j in range(dM)] for i in range(dM)])
                ceil += l * ent(np.outer(v, v.conj()) * gam)
        upk = min(upk, ceil - err)
check("0 <= S(A_D) - [<eta A> + S(matter) + S(clock's energy readings)] <= coherence of the matter, S(diag rho) - S(rho)", low > -1e-10 and up > -1e-10, f"400 random pairs. Largest share of the ceiling {ratio:.2f}")
check("Clear clock state: also <= average entropy of the matter's own clear states after the clock has blurred them", upk > -1e-10)
check("With von Neumann's S(clock) in place of the entropy of its energy readings the formula FAILS", np.max(vn) > .5, f"off by up to {np.max(vn):.2f} nats")
low = up = 1e9
for _ in range(300):
    g = cgauss(dM * N, rng.integers(1, 5))
    R = g @ g.conj().T
    R /= np.trace(R).real
    T4 = R.reshape(dM, N, dM, N)
    rM, rC = np.einsum("icjc->ij", T4), np.einsum("icid->cd", T4)
    err = ent(twirl(R)) - ent(rM) - ent(np.diag(rC).real)
    low = min(low, err + ent(rM) + ent(rC) - ent(R))
    up = min(up, ent(deph(rM, E)) - ent(rM) - err)
check("Entangled matter and clock: -I(matter : clock) <= error <= the same ceiling", low > -1e-10 and up > -1e-10, "300 random entangled states")
rM = np.diag(rng.dirichlet(np.ones(dM)))
rC = np.outer(*(lambda v: (v, v.conj()))((lambda v: v / np.linalg.norm(v))(cgauss(N))))
z = abs(ent(twirl(np.kron(rM, rC))) - ent(rM) - ent(np.diag(rC).real))
check("Matter without coherence: the error is zero for every clock, sharp or broad, high or low", z < 1e-10, f"{z:.1e}")

print("--- 6. An act and a comparison")
G = cgauss(P, P) * (xs[:, None] == xs[None, :])
Ur = power(np.eye(P) + G @ G.conj().T, 1j)                               # a unitary IN A_D
r2 = Ur @ sig_r @ Ur.conj().T
check("ACT (unitary in A_D): area, S(A_D) stay. The clock's odds do not", abs(np.trace((r2 - sig_r) @ logW)) < 1e-12 and abs(ent(spread(r2)) - ent(spread(sig_r))) < 1e-9 and abs(np.trace((r2 - sig_r) @ HC)) > 1e-3, f"change of <H_C> {np.trace((r2 - sig_r) @ HC).real:+.3f}")
g = np.array([np.sum(np.diag(sig_r)[cs == c]) for c in range(N)])
cond = np.array([[W[E[i] + c] for c in range(N)] for i in range(dM)], float)
cond /= cond.sum(0)
pert = cgauss(dM, dM)
pert = pert + pert.conj().T
pert -= np.eye(dM) * np.trace(pert).real / dM
R0 = np.diag((cond * g[None, :]).ravel()) + 0j                           # sigma_g on matter x clock
f = np.sqrt(g)
lW = np.log(W[(E[:, None] + ran[None, :]).ravel()].astype(float))
out = []
for eps in (2e-5, 1e-5):
    R1 = R0 + eps * np.kron(pert, np.outer(f, f))                        # coherent change of the matter, clock's odds kept
    t1 = twirl(R1)
    assert np.linalg.eigvalsh(t1).min() > 0
    dA, dS = np.sum(np.diag(R1 - R0).real * lW), ent(t1) - ent(R0)
    out.append((dA, dS, dA + dS + rel(t1, R0)))
order = np.log2((out[0][0] + out[0][1]) / (out[1][0] + out[1][1]))
check("COMPARISON (coherent change, clock's odds kept): eta dA + dS(room) = -S(rho || sigma_g) exactly, so the first order cancels",
      max(abs(o[2]) for o in out) < 1e-12 and abs(order - 2) < .05 and abs(out[0][0]) > 1e-7, f"eta dA {out[1][0]:+.2e}, dS {out[1][1]:+.2e}, rest falls with power {order:.3f}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
