"""Sprint 19, Turn 10 (Opus). The leak per place, with every constant worked out.

Audit of Astra's smooth-filter bound (turn 8). Slab of free matter, wall = lower half,
bonds of strength lam across the cut. f(w) = exp(-(w/s)^2).
D(p) = (weight at +p minus weight at -p, each times f) / N.
Bound: |D(p1)|/p1 <= K (l/q + C q) + B (q + p1)/2 for every allowed q >= p1.
B is the sum of r^2 |c(r)|, c the Fourier coefficients of D at signed shortest distance.
"""
import numpy as np

done = []


def check(label, ok, note=""):
    print("PASS" if ok else "FAIL", label, note, flush=True)
    done.append(bool(ok))


sx = np.array([[0, 1], [1, 0]], complex)
sy = np.array([[0, -1j], [1j, 0]])
sz = np.diag([1., -1]).astype(complex)
step = .5j * sy - .5 * sz
x = np.linspace(1e-4, 12, 200001)
K1 = ((1 - np.exp(-x ** 2)) / x).max()


def solve(N, lam, Ls=8, m=-1.):
    k = 2 * np.pi * (np.arange(N) + .5) / N
    h = np.zeros((N, 2 * Ls, 2 * Ls), complex)
    for j in range(Ls):
        i = slice(2 * j, 2 * j + 2)
        h[:, i, i] = np.sin(k)[:, None, None] * sx + (m + 2 - np.cos(k))[:, None, None] * sz
        if j < Ls - 1:
            n = slice(2 * j + 2, 2 * j + 4)
            T = step * (lam if j == Ls // 2 - 1 else 1)
            h[:, n, i], h[:, i, n] = T, T.conj().T
    w, v = np.linalg.eigh(h)
    c = Ls                                   # orbitals of the wall: 2 * (Ls/2)
    occ, emp = v[:, :c, :Ls], v[:, :c, Ls:]
    low, up = w[:, :Ls], w[:, Ls:]
    P = np.einsum("nia,nja->nij", occ, v[:, c:, :Ls].conj())
    leak = -2 * np.einsum("nij,nji->", P, h[:, c:, :c]).real / N
    Pw = np.einsum("nia,nja->nij", occ, occ.conj())
    # d^2/dp^2 of the along term: only the part of h that moves along the wall
    hop = np.sin(k)[:, None, None] * np.kron(np.eye(c // 2), sx) - np.cos(k)[:, None, None] * np.kron(np.eye(c // 2), sz)
    C = -np.einsum("nij,nji->", Pw, hop).real / N
    return occ, emp, low, up, leak, C


def imbalance(data, shifts, s):
    occ, emp, low, up, leak, C = data
    N = len(occ)
    out = []
    for j in shifts:
        val = tot = 0
        for sgn in (1, -1):
            a = np.abs(np.einsum("nia,nib->nab", np.roll(emp, -sgn * j, 0).conj(), occ)) ** 2
            e = np.roll(up, -sgn * j, 0)[:, :, None] - low[:, None, :]
            val += sgn * (a * np.exp(-(e / s) ** 2)).sum() / N
            tot += (a * e).sum() / N
        p = 2 * np.pi * j / N
        assert abs(tot - leak - 2 * (1 - np.cos(p)) * C) < 1e-9
        out.append(val)
    return np.array(out)


s = .5
K = K1 / s
print(f"K = {K:.4f}")
curv = {}
for lam in (1., .1, 0.):
    for N in (48, 96, 144):
        data = solve(N, lam)
        D = imbalance(data, range(N), s)
        r = (np.arange(N) + N // 2) % N - N // 2
        coef = np.array([(D * np.sin(2 * np.pi * np.arange(N) * d / N)).sum() for d in r]) / N
        back = np.array([(coef * np.sin(2 * np.pi * j * r / N)).sum() for j in range(N)])
        assert np.abs(back - D).max() < 1e-10
        curv[lam, N] = (r ** 2 * np.abs(coef)).sum()
    print(f"bond {lam}: B at N = 48, 96, 144:", [round(curv[lam, N], 4) for N in (48, 96, 144)])
check("B settles as the wall grows", all(abs(curv[l, 144] - curv[l, 96]) < .02 * max(1, curv[l, 96]) for l in (1., .1, 0.)))
B = 1.05 * max(curv.values())

ok, rows = True, []
for N in (256, 1024):
    p1 = 2 * np.pi / N
    for lam in (1., .3, .1, .03, .01, 0.):
        data = solve(N, lam)
        leak, C = data[4:]
        d = abs(imbalance(data, [1], s)[0]) / p1
        q = p1 * np.arange(1, N // 2 + 1)
        cap = (K * (leak / q + C * q) + B * (q + p1) / 2).min()
        ok &= d <= cap
        rows.append((N, lam, 2 * np.pi * d, leak, cap * 2 * np.pi))
        print("N=%d bond %.2f: imbalance %.5f  leak per place %.6f  bound %.3f" % rows[-1])
check("the bound holds with all constants put in", ok)
big = {r[1]: r for r in rows if r[0] == 1024}
check("whole bonds: imbalance 1 within 1 %, positive leak per place", abs(big[1.][2] - 1) < .01 and big[1.][3] > .1)
check("no bonds: imbalance 0", big[0.][2] < 1e-9)
ratio = [big[l][2] / np.sqrt(big[l][3]) for l in (.1, .03, .01)]
print("   imbalance / root of leak at bonds .1 .03 .01:", np.round(ratio, 4))
power = np.log(big[.1][2] / big[.03][2]) / np.log(big[.1][3] / big[.03][3])
print(f"   imbalance goes as leak^{power:.2f}. The bound says at least leak^0.50")
check("weak bonds: imbalance falls at least as fast as the root of the leak", ratio[0] > ratio[1] > ratio[2] and power > .5)
print(f"{sum(done)}/{len(done)} checks passed")
raise SystemExit(0 if all(done) else 1)
