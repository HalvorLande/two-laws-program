"""Sprint 16, turn 4 (Opus). P2-B: row 6 in a finite room. O = K(AX) + K(XB) - K(A) - K(B) >= 0, mu = tr(sigma O).

O >= 0 as an operator is a theorem of Lin, Kim and Hsieh (arXiv 2211.13372). Their form allows UNRELATED states on the two sides.

Part 1  slopes: |tr(D O)| <= 2 sqrt(mu E_B) for D = B sigma + sigma B+, E_B = tr(B sigma B+ O). Rare modes included.
Part 2  the warm strip in closed form, against a free-fermion chain. Where 'the width cancels' stops being true.
Part 3  is the floor real? Lowest eigenvalue of O with 120 digits, and the state that sits there.

Run:  python -B -X utf8 -W error s16_t004_row6_floor.py [seed]
"""
import sys

import mpmath as mp
import numpy as np
from scipy.linalg import expm

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def chain(L):
    return -.5 * (np.eye(L, k=1) + np.eye(L, k=-1))


def cov(L, beta):
    e, U = np.linalg.eigh(chain(L))
    return (U / (1 + np.exp(beta * e))) @ U.T


def modular(C, idx):
    """single-particle matrix h, entropy, log Z of the reduced state"""
    e, V = np.linalg.eigh(C[np.ix_(idx, idx)])
    e = np.clip(e, 1e-15, 1 - 1e-15)
    h = np.log((1 - e) / e)
    return (V * h) @ V.T, float(-np.sum(e * np.log(e) + (1 - e) * np.log(1 - e))), float(np.sum(np.log1p(np.exp(-h))))


print("--- 1. Slopes, in the whole space of an 8-site chain, A = 3, X = 2, B = 3")
n = 8
lower, Z, one = np.array([[0, 1.], [0, 0]]), np.diag([1., -1]), np.eye(2)


def site(j):
    o = np.eye(1)
    for k in range(n):
        o = np.kron(o, Z if k < j else (lower if k == j else one))
    return o


c = [site(j) for j in range(n)]
A, X, B = [0, 1, 2], [3, 4], [5, 6, 7]


def reference(beta):
    C = cov(n, beta)

    def K(idx):
        h, _, z = modular(C, idx)
        return sum(h[a, b] * c[i].T @ c[j] for a, i in enumerate(idx) for b, j in enumerate(idx)) + z * np.eye(2 ** n)

    O = K(A + X) + K(X + B) - K(A) - K(B)
    w, V = np.linalg.eigh(K(A + X + B))
    return (V * np.exp(-w)) @ V.T, O


tab, okp, okb, tight = [], True, True, 0
for beta in (2., 4., 8.):
    sig, O = reference(beta)
    mu = float(np.trace(sig @ O))
    okp &= np.linalg.eigvalsh(O).min() > 0
    for t in range(150):
        g = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
        if t % 3 == 0:                                                   # act inside X
            Bm = np.kron(np.kron(np.eye(8), g), np.eye(8))
        elif t % 3 == 1:                                                 # a turn exp(i eps G) across X and B
            g8 = np.kron(g, rng.normal(size=(2, 2)))
            Bm = np.kron(np.kron(np.eye(8), 1j * (g8 + g8.conj().T)), np.eye(4))
        else:                                                            # anything at all, close to the operator that makes the bound sharp
            Bm = np.eye(2 ** n) + .3 * np.kron(np.eye(16), np.kron(g, np.eye(4)))
        slope = 2 * np.trace(O @ Bm @ sig).real
        E_B = np.trace(Bm @ sig @ Bm.conj().T @ O).real
        okb &= abs(slope) <= 2 * np.sqrt(mu * E_B) * (1 + 1e-10)
        tight = max(tight, abs(slope) / (2 * np.sqrt(mu * E_B)))
    tab.append((beta, mu))
check("O > 0 and |tr(D O)| <= 2 sqrt(mu E_B): 450 changes, local, turning, across the cut", okp and okb, f"closest {tight:.3f} of the bound; mu = " + ", ".join(f"{m:.2f}" for _, m in tab))
eps = 1e-10
s2, O2 = np.diag([1 - eps, eps]), np.diag(-2 * np.log([1 - eps, eps]))
mu2 = np.trace(s2 @ O2)
v = np.array([1, 1j]) / np.sqrt(2)
D = np.outer(v, v.conj()) - s2
Bm = D @ np.diag(1 / np.diag(s2)) / 2                                    # D = B sigma + sigma B+ with this B
E_B = np.trace(Bm @ s2 @ Bm.conj().T @ O2).real
sl = np.trace(D @ O2).real
check("Astra's rare mode obeys it. Its slope is large because the state it points at costs energy, not because mu fails", np.allclose(Bm @ s2 + s2 @ Bm.conj().T, D) and abs(sl) <= 2 * np.sqrt(mu2 * E_B), f"slope {sl:.1f}, mu {mu2:.1e}, E_B {E_B:.1e}")
out = []
for eps in (1e-4, 1e-6, 1e-8, 1e-10, 1e-12):
    s2, O2 = np.diag([1 - eps, eps]), np.diag(-2 * np.log([1 - eps, eps]))
    m2, big = np.trace(s2 @ O2), 0
    for _ in range(300):
        g = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
        g /= np.sqrt(np.trace(g @ s2 @ g.conj().T @ O2).real)            # E_B = 1
        big = max(big, abs(2 * np.trace(O2 @ g @ s2).real))
    out.append((big, 2 * np.sqrt(m2)))
out = np.array(out)
check("Same rare mode, changes with E_B = 1: the largest slope found goes to zero with mu. In this class a small I(X:E|B) IS enough", np.all(np.diff(out[:, 0]) < 0) and np.all(out[:, 0] <= out[:, 1]) and out[-1, 0] < 2e-5, f"slopes {out[0, 0]:.1e} down to {out[-1, 0]:.1e}")
sig, O = reference(8.)
mu = np.trace(sig @ O)
g = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
G = np.kron(np.kron(np.eye(8), g + g.conj().T), np.eye(8))
G /= np.linalg.norm(G, 2)
E_G = np.trace(G @ sig @ G @ O).real
gains, okf = [], True
for a in (.01, .03, .1, .3, 1.):
    U = expm(1j * a * G)
    gain = np.trace((U @ sig @ U.conj().T - sig) @ O).real
    gains.append(gain)
    okf &= gain >= -mu
first = 2 * np.trace(O @ (1j * G) @ sig).real
check("Weak turns exp(i a G): first order at most 2a sqrt(mu E_G), then second order. Never below -mu", okf and abs(first) <= 2 * np.sqrt(mu * E_G) and abs(gains[0] - .01 * first) < .05 ** 2, ", ".join(f"{g_:+.4f}" for g_ in gains))

print("--- 2. The warm strip: closed form")


def strip(L, l, beta):
    C = cov(L, beta)
    a = (L - l) // 2
    AX, A_ = list(range(a + l)), list(range(a))
    (h1, S1, z1), (h0, S0, z0) = modular(C, AX), modular(C, A_)
    O_ = np.zeros((L, L))
    O_[:a + l, :a + l] += h1
    O_[:a, :a] -= h0
    O_ += O_[::-1, ::-1]
    e, V = np.linalg.eigh(chain(l))                                       # Gemini's excitation: swap lowest and highest mode of X
    P = np.eye(l)
    P[[0, -1]] = P[[-1, 0]]
    U = np.eye(L)
    U[a:a + l, a:a + l] = V @ P @ V.T
    d = U @ C @ U.T - C
    return 2 * (S1 - S0), float(np.sum(d * O_)), float(np.sum(d * chain(L)))


print("     beta   l    mu        2 pi l/(3 beta)   gain     2 beta(1-e^(-pi l/beta)) E   mu/gain   T/(3E)")
rows = []
for beta, l in ((8., 6), (16., 6), (32., 6), (64., 6), (8., 14), (8., 24), (8., 40)):
    mu_, sg, dE = strip(80, l, beta)
    f1, f2 = 2 * np.pi * l / (3 * beta), 2 * beta * (1 - np.exp(-np.pi * l / beta)) * dE
    rows.append((beta, l, mu_, f1, sg, f2, mu_ / sg, 1 / (3 * beta * dE)))
    print(f"     {beta:4.0f} {l:4d}   {mu_:.4f}    {f1:.4f}          {sg:7.2f}   {f2:7.2f}                     {mu_ / sg:.4f}    {1 / (3 * beta * dE):.4f}")
R = np.array(rows)
check("mu = (2 pi/3) l T for one massless channel; gain = 2 beta (1 - e^(-pi l/beta)) E, so 2 pi l E for a narrow strip", np.all(abs(R[:, 2] / R[:, 3] - 1) < .06) and np.all(abs(R[:, 4] / R[:, 5] - 1) < .08))
w = np.pi * R[:, 1] / R[:, 0]
law = R[:, 7] * w / (1 - np.exp(-w))
check("mu/gain = T/(3E) x w/(1 - e^-w), w = pi l/beta. Narrow: no width in it. WIDE: it grows with the width. 'The width cancels' needs l << beta", np.all(abs(R[:, 6] / law - 1) < .1), f"beta = 8: {R[0, 6]:.3f} at l = 6, {R[6, 6]:.3f} at l = 40")
kT = 1.0546e-34 * 2.998e8 / (2 * np.pi * 1.6e26) / 1.602e-19
print(f"     Our room: T = {kT:.1e} eV. For one electron volt T/(3E) = {kT / 3:.0e}. Soft means E ~ T, a wave as long as the room")

print("--- 3. Is the floor real?")
mp.mp.dps = 120


def exact(L, l, beta):
    q = [mp.pi * (k + 1) / (L + 1) for k in range(L)]
    phi = np.array([[mp.sqrt(mp.mpf(2) / (L + 1)) * mp.sin(p * (j + 1)) for p in q] for j in range(L)], dtype=object)
    C = (phi * np.array([1 / (1 + mp.exp(-beta * mp.cos(p))) for p in q], dtype=object)) @ phi.T
    a = (L - l) // 2

    def K(m):
        e, V = mp.eigsy(mp.matrix(C[:m, :m].tolist()))
        V = np.array(V.tolist(), dtype=object)
        h = np.array([mp.log((1 - x) / x) for x in e], dtype=object)
        return (V * h) @ V.T, sum(mp.log(1 + mp.exp(-x)) for x in h)

    (h1, z1), (h0, z0) = K(a + l), K(a)
    O_ = np.zeros((L, L), dtype=object) + mp.mpf(0)
    O_[:a + l, :a + l] += h1
    O_[:a, :a] -= h0
    O_ = O_ + O_[::-1, ::-1]
    const = 2 * (z1 - z0)
    e, V = mp.eigsy(mp.matrix(O_.tolist()))
    V = np.array(V.tolist(), dtype=object)
    neg = np.array([1 if x < 0 else 0 for x in e], dtype=object)
    low = const + sum(x for x in e if x < 0)
    mean = const + np.sum(C * O_)
    dE = np.sum(((V * neg) @ V.T - C) * np.array([[mp.mpf(-.5) if abs(i - j) == 1 else mp.mpf(0) for j in range(L)] for i in range(L)], dtype=object))
    return float(mean), float(low), float(dE)


mu_, low, dE = exact(40, 4, 32)
E0 = np.sum(np.minimum(np.linalg.eigvalsh(chain(40)), 0))
heat = float(np.sum(cov(40, 32.) * chain(40)) - E0)
check("O >= 0 with 120 digits, and its lowest value is far below mu: some states really use up the floor", 0 < low < .2 * mu_, f"mu {mu_:.4f}, lowest {low:.4f}: {100 * (1 - low / mu_):.0f}% used")
check("That state is the strip's room COOLED. It lies below the reference by less than the heat that is there", -heat < dE < 0, f"energy {dE:.4f}, heat {heat:.4f}, floor -T/3 = {-1 / 96:.4f}")
print("     So row 6 at finite R reads E >= -(c/3) T, E weighted by O/(2 pi l), which fades over beta/2 pi from the strip. The right side is the warmth of the room")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
