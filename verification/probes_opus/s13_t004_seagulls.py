"""Sprint 13, turn 4 (Opus). G3b: can a term of second order in h save the ripples on a fixed grid?

Free spin 0, D = m^2 + 2 sum(1 - cos q), first-order vertex V = 4 s^T h s with s = sin q (exact at first order, turn 1).
B(p) = average of V^2 / (D(q+p/2) D(q-p/2)). Protected would mean: at two slopes B is the one allowed term, zero for a
transverse h on the cone, and equal for the two transverse swings.

Part 1  Astra's two numbers again, by another route.
Part 2  Natural terms of second order do not touch them. Checked with whole determinants of a nonlinear action.
Part 3  A fixed hop term, the same for ALL masses, removes them. Constructed for any h and p by summation by parts.
Part 4  But no term of second order makes the ACTION unchanged. The steps of the proof.
Part 5  Changed waves (as forces change them): the hop term of part 3 no longer fits.

Run:  python -B -X utf8 -W error s13_t004_seagulls.py [seed]
"""
import itertools
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


N = 32
g = 2 * np.pi * np.arange(N) / N
Q = np.ix_(g, g, g, g)
S, C = [np.sin(x) for x in Q], [np.cos(x) for x in Q]
D0 = 8 - 2 * sum(C)
r2 = np.sqrt(2)
DIAG, OFF = np.diag([1., -1, 0, 0]) / r2, np.zeros((4, 4))
OFF[0, 1] = OFF[1, 0] = 1 / r2


def vertex(h):
    return 4 * sum(h[i, j] * S[i] * S[j] for i in range(4) for j in range(4) if h[i, j] != 0)


def B0B2(h, p, m2, wave=None):
    """terms of B without slopes, and with p p"""
    D = (D0 if wave is None else wave) + m2
    V2 = vertex(h) ** 2
    sp = sum(p[i] * S[i] for i in range(4))
    cp = sum(p[i] ** 2 * C[i] for i in range(4))
    return np.mean(V2 / D ** 2), np.mean(V2 * (sp ** 2 / D ** 4 - cp / (2 * D ** 3)))


print("--- 1. Astra's numbers")
e3 = np.array([0, 0, 0, 1.])
dB = {m: B0B2(DIAG, e3, m)[1] - B0B2(OFF, e3, m)[1] for m in (1., 2., 8., 128.)}
n = np.array([1, -1, 0, 0]) / r2
e2 = np.array([0, 0, 1., 0])
hob, pob = (np.outer(n, n) - np.outer(e2, e2)) / r2, np.array([1, 1, 0, 1j * r2])
ob = B0B2(hob, pob, 2.)[1]
check("Two swings differ by 0.00103703 at m^2 = 2, and not by zero at m^2 = 128", abs(dB[2.] - .00103703) < 1e-8 and dB[128.] > 5.55e-9, f"{dB[2.]:.8f}, {dB[128.]:.3e}")
check("Oblique, on the cone (p^2 = 0, h transverse and trace-free): 0.0003199 and not 0", abs(pob @ pob) < 1e-12 and np.allclose(hob @ pob, 0) and abs(ob - .0003199) < 1e-7 , f"{ob.real:.7f}, imaginary part {abs(ob.imag):.0e}")

print("--- 2. Natural terms of second order")
check("For p along 3 both swings have the same h h (as matrices) and the same trace. So sqrt(g) and g^-1 at second order cannot tell them apart", np.allclose(DIAG @ DIAG, OFF @ OFF))


def half_logdet(h, L, a, spread, m2=2.):
    """(1/2) log det for S = S0 + 1/2 sum (sqrt(g) g^mn - 1) d_m phi d_n phi + 1/2 m^2 (sqrt(g) - 1) phi^2, d centred,
    g = 1 + a h cos(k x3). spread: the metric is first averaged over the two neighbours along 3."""
    l3 = L[3]
    kx = np.cos(2 * np.pi * np.arange(l3) / l3)
    if spread:
        kx = (np.roll(kx, 1) + np.roll(kx, -1)) / 2 + 0 * kx
    G, vol = [], []
    for v in kx:
        met = np.eye(4) + a * v * h
        w = np.sqrt(np.linalg.det(met))
        G.append(w * np.linalg.inv(met) - np.eye(4))
        vol.append(w - 1)
    G, vol = np.array(G), np.array(vol)
    tot = 0.
    ks = [2 * np.pi * np.arange(l) / l for l in L[:3]]
    shift = np.roll(np.eye(l3), 1, 1)
    d3 = (shift - shift.T) / 2
    for q in itertools.product(*ks):                                     # plane waves along 0, 1, 2; matrices along 3
        s = np.sin(q)
        K = np.diag(np.full(l3, m2 + 2 * sum(1 - np.cos(q)) + 2)) - shift - shift.T + 0j
        K += np.diag(sum(G[:, i, j] * s[i] * s[j] for i in range(3) for j in range(3)) + m2 * vol)
        K += d3.T @ np.diag(G[:, 3, 3]) @ d3
        tot += np.linalg.slogdet(K)[1] / 2
    return tot / np.prod(L)


def second(h, spread, L=(8, 8, 8, 8), a=.02):
    f = lambda x: half_logdet(h, L, x, spread)
    return (16 * (f(a) + f(-a)) - f(2 * a) - f(-2 * a) - 30 * f(0)) / (12 * a * a) / 2


def bubble_only(h, spread, L=8):
    q = 2 * np.pi * np.arange(L) / L
    p = 2 * np.pi / L
    s = [np.sin(x) for x in np.ix_(q, q, q)]
    V = sum(h[i, j] * s[i] * s[j] for i in range(3) for j in range(3))
    base = 2 + sum(2 * (1 - np.cos(x)) for x in np.ix_(q, q, q))
    tot = np.mean([np.mean(V ** 2 / (base + 2 - 2 * np.cos(x)) / (base + 2 - 2 * np.cos(x + p))) for x in q])
    return -tot / 8 * (np.cos(p) ** 2 if spread else 1)                  # -B/4, half from cos^2


for spread in (False, True):
    a, b = second(DIAG, spread) - second(OFF, spread), bubble_only(DIAG, spread) - bubble_only(OFF, spread)
    check(f"Whole determinants on 8^4 places, metric {'averaged over neighbours' if spread else 'at places'}: the two swings differ exactly as in the bubble alone", abs(a - b) < 3e-3 * abs(b) and abs(b) > 1e-6, f"{a:.6e} and {b:.6e}")
print("     Any split along the directions of h's own indices gives no p_3 at all. So staggered places (turn 1) do not help either.")

print("--- 3. A hop term that is the same for every mass")
# polynomials in s_i, c_i : dict {(a0..a3, b0..b3): coefficient}


def padd(P, k, v):
    P[k] = P.get(k, 0) + v


def pmul(P, R):
    out = {}
    for k, v in P.items():
        for l, w in R.items():
            padd(out, tuple(x + y for x, y in zip(k, l)), v * w)
    return out


def sinv(i):
    return tuple(int(j == i) for j in range(8))


def ddq(P, i):
    out = {}
    for k, v in P.items():
        if k[i]:
            l = list(k); l[i] -= 1; l[4 + i] += 1
            padd(out, tuple(l), v * k[i])
        if k[4 + i]:
            l = list(k); l[4 + i] -= 1; l[i] += 1
            padd(out, tuple(l), -v * k[4 + i])
    return out


def reduce_to_one(P, k):
    """average of P / D^k = average of O / D, by parts: s_i R / D^k -> (d_i R) / (2 (k-1) D^(k-1))"""
    while k > 1:
        new = {}
        for key, v in P.items():
            if all(x % 2 == 0 for x in key[:4]) is False:
                continue                                                 # odd in some q_i: averages to zero
            i = next(j for j in range(4) if key[j] > 0)
            l = list(key); l[i] -= 1
            for kk, vv in ddq({tuple(l): v}, i).items():
                padd(new, kk, vv / (2 * (k - 1)))
        P, k = new, k - 1
    return P


def hop(h, p):
    V = {}
    for i in range(4):
        for j in range(4):
            padd(V, tuple(x + y for x, y in zip(sinv(i), sinv(j))), 4 * h[i, j])
    V2 = pmul(V, V)
    sp = {sinv(i): p[i] for i in range(4)}
    cp = {sinv(4 + i): -p[i] ** 2 / 2 for i in range(4)}
    out = reduce_to_one(pmul(V2, pmul(sp, sp)), 4)
    for k, v in reduce_to_one(pmul(V2, cp), 3).items():
        padd(out, k, v)
    return out, reduce_to_one(V2, 2)


def value(P, sv, cv):
    return sum(v * np.prod([sv[i] ** k[i] * cv[i] ** k[4 + i] for i in range(4)], axis=0) if np.ndim(sv[0]) == 0 else
               v * (sv[0] ** k[0] * cv[0] ** k[4]) * (sv[1] ** k[1] * cv[1] ** k[5]) * (sv[2] ** k[2] * cv[2] ** k[6]) * (sv[3] ** k[3] * cv[3] ** k[7]) for k, v in P.items() if abs(v) > 1e-14)


short = {m: -2 * np.mean(C[3] * (np.cos(2 * Q[0]) - C[0] * C[1]) / (D0 + m)) for m in dB}
check("Difference of the two swings = -2 average of cos q3 (cos 2q0 - cos q0 cos q1) / D, for every mass", all(abs(short[m] - dB[m]) < 1e-12 for m in dB), "; ".join(f"m^2 = {m:g}: {v:.3e}" for m, v in dB.items()))
h = rng.normal(size=(4, 4)); h = h + h.T
p = rng.normal(size=4)
O2, O0 = hop(h, p)
vO2, vO0 = value(O2, S, C), value(O0, S, C)
errs = [max(abs(np.mean(vO0 / (D0 + m)) - B0B2(h, p, m)[0]) / abs(B0B2(h, p, m)[0]), abs(np.mean(vO2 / (D0 + m)) - B0B2(h, p, m)[1]) / abs(B0B2(h, p, m)[1])) for m in (1., 2., 8., 128.)]
check("The same for a random h and p, for the masses and for the two-slope terms: B = average of O(q; h, p)/D with one O for all masses", max(errs) < 1e-8, f"relative {max(errs):.0e}, {len(O2)} hops")
Oob, _ = hop(hob, pob)
check("It removes the oblique leak, too", abs(np.mean(value(Oob, S, C) / (D0 + 2.)) - ob) < 1e-10)
zero_, one_ = np.zeros(4), np.ones(4)
ks = []
for _ in range(6):
    pr = rng.normal(size=4) + (1j * rng.normal(size=4) if _ > 2 else 0)
    a = rng.normal(size=(4, 4)) + 0j
    P = np.eye(4) - np.outer(pr, pr) / (pr @ pr)
    a = P @ (a + a.T) @ P
    a -= P * np.trace(a) / 3                                              # transverse and trace-free
    ks.append(value(hop(a, pr)[0], zero_, one_) / ((pr @ pr) * np.trace(a @ a)))
check("For long waves of matter (q -> 0) its coefficient is k p^2 tr(h h) for every transverse trace-free h: the allowed form. So the part that breaks the turns lives on short waves only",
      np.ptp(np.array(ks).real) < 1e-10 and np.max(np.abs(np.imag(ks))) < 1e-10, f"k = {np.mean(ks).real:.6f}")
print("     So a term h h phi phi with O/2 as its hops cancels all 3 + 9 numbers at one loop, for free spin 0 of any mass, once and for all.")

print("--- 4. But the action itself cannot be made unchanged")


def shell(k, m2=1.3):
    """points with D = 0: three free angles, the fourth from the equation"""
    q = rng.uniform(-np.pi, np.pi, (k, 4)) + 1j * rng.uniform(-.5, .5, (k, 4))
    q[:, 3] = np.arccos(m2 / 2 + 4 - np.sum(np.cos(q[:, :3]), 1))
    return q


pt = shell(160)
sn, cn = np.sin(pt), np.cos(pt)
check("Points on D = 0 found", np.max(np.abs(2 * np.sum(1 - cn, 1) + 1.3)) < 1e-12)


def rank(A, tol=1e-9):
    A = A / np.linalg.norm(A, axis=0)
    s = np.linalg.svd(A, compute_uv=False)
    return int(np.sum(s > tol * s[0]))


mono = lambda X, d: np.array([np.prod(X[:, list(c)], axis=1) for c in itertools.combinations_with_replacement(range(4), d)]).T
check("The four sines obey no relation of order 1, 2 or 3 on D = 0", (rank(sn), rank(mono(sn, 2)), rank(mono(sn, 3))) == (4, 10, 20))
W = mono(sn, 2)


def outside(f):
    """how much of f is not a constant combination of s_a s_b, on D = 0"""
    c = np.linalg.lstsq(W, f, rcond=None)[0]
    return np.linalg.norm(W @ c - f) / np.linalg.norm(f)


check("The rule of turn 1 (sin q): what two renamings in a row do is no T h for any h", outside(cn[:, 0] * sn[:, 0] * sn[:, 1]) > 1e-3, f"part outside {outside(cn[:, 0] * sn[:, 0] * sn[:, 1]):.2f}")
# general local rule: r_1 = s_1 rho(c) + D A_1, A_1 = s_1 a(c), degree <= 3. Demand on D = 0: d r_1/d q_l = c delta_1l
exps = [e for e in itertools.product(range(4), repeat=4) if sum(e) <= 3]
cm = lambda e: np.prod([cn[:, i] ** e[i] for i in range(4)], axis=0)
dcm = lambda e, l: -sn[:, l] * e[l] * np.prod([cn[:, i] ** (e[i] - (i == l)) for i in range(4)], axis=0) if e[l] else np.zeros(len(cn), complex)
rows = []
for l in range(4):
    cols = [(cn[:, 0] * cm(e) if l == 0 else 0) + sn[:, 0] * dcm(e, l) for e in exps]
    cols += [2 * sn[:, l] * sn[:, 0] * cm(e) for e in exps]
    cols += [-np.ones(len(cn), complex) * (l == 0)]
    rows.append(np.array(cols).T)
M = np.vstack(rows)
M = np.vstack([M.real, M.imag])
sc = np.linalg.norm(M, axis=0)
u, s_, vt = np.linalg.svd(M / sc, full_matrices=False)
null = vt[s_ < 1e-10 * s_[0]] / sc
r_on = np.array([sn[:, 0] * sum(v[i] * cm(e) for i, e in enumerate(exps)) for v in null])
check("All local rules up to three hops: the demand 'gradient constant on D = 0' leaves only the constant 0 and rules that do nothing on D = 0",
      len(null) > 0 and np.max(np.abs(null[:, -1])) < 1e-8 and np.max(np.abs(r_on)) < 1e-7, f"{2 * len(exps) + 1} unknowns, {len(null)} solutions left, all trivial")
t = np.linspace(0, 2 * np.pi, 400)
root = 1.3 / 2 + 4 - np.cos(t) - 1 - 1
check("Why for any number of hops: q1 can go once around on D = 0 and all else comes back. A linear function would not", np.min(root) > 1 and np.ptp(np.arccosh(root)[[0, -1]]) < 1e-12)

print("--- 5. Waves changed by forces")
extra = sum((1 - c) ** 2 for c in C)
rel = []
for z in (0., .05, .2):
    D = D0 + z * extra + 2.
    # second slopes of 1/(D(q+p/2) D(q-p/2)) for a general wave: ((D')^2 - D D'')/(4 D^4), D' along 3
    d1, d2 = 2 * S[3] + z * 2 * (1 - C[3]) * S[3], 2 * C[3] + z * 2 * (S[3] ** 2 + (1 - C[3]) * C[3])
    diff = np.mean((vertex(DIAG) ** 2 - vertex(OFF) ** 2) * (d1 ** 2 - D * d2) / (4 * D ** 4))
    rest = diff + 2 * np.mean(C[3] * (np.cos(2 * Q[0]) - C[0] * C[1]) / D)
    rel.append((z, diff, rest))
check("If the waves themselves are changed at short length, the same hop term leaves something over", abs(rel[0][2]) < 1e-12 and abs(rel[1][2]) > 1e-6 and abs(rel[2][2]) > abs(rel[1][2]), "; ".join(f"z = {z}: {d:.2e}, left {r:.1e}" for z, d, r in rel))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
