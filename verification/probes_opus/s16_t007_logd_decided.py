"""Sprint 16, turn 7 (Opus). P2-B: is log d in the slope bound real?  O = K(AX) + K(XB) - K(A) - K(B), mu = tr sigma O.

Part 1  Yes. An exact family with |sigma O|_1 = sqrt(2 mu log d), reached by a rotation. Astra's bound is sharp, constant included.
Part 2  The same with full rank and a real B, and what the steep slope buys when the change is finite: never more than mu.
Part 3  Who can see it: rotations on one part alone give slope zero, any act on the strip alone at most 2|R| mu.
Part 4  Acts on a wing alone: not bounded by a multiple of mu. Three witnesses.

Run:  python -B -X utf8 -W error s16_t007_logd_decided.py [seed]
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


def nuc(m):
    return np.linalg.svd(m, compute_uv=False).sum()


def K(r):
    """-log on the support, 0 off it (only used next to the state)"""
    e, V = np.linalg.eigh(r)
    return (V * np.where(e > 1e-13, -np.log(np.maximum(e, 1e-300)), 0)) @ V.conj().T


def parts(s, d):
    a, x, b = d
    t = s.reshape(*d, *d)
    return (np.einsum("axbcyb->axcy", t).reshape(a * x, -1), np.einsum("axbayd->xbyd", t).reshape(x * b, -1),
            np.einsum("axbcxb->ac", t), np.einsum("axbaxd->bd", t))


def cut(s, d):
    a, x, b = d
    AX, XB, A, B = parts(s, d)
    return np.kron(K(AX), np.eye(b)) + np.kron(np.eye(a), K(XB)) - np.kron(K(A), np.eye(x * b)) - np.kron(np.eye(a * x), K(B))


def Ct(mu, d):
    t = np.geomspace(1e-300, .5, 60001)
    return np.min(np.sqrt(2 * (np.log(d) - np.log(t)) * (mu - 2 * np.log1p(-t))) + 2 * np.sqrt(t / (1 - t)))


print("--- 1. The family")


def family(d, s):
    """(1/d) sum_j |f_j><f_j|, f_j = c |j>_A |0>_X + s |0>_A |j>_X, j = 1..d. And the rotation j0 -> 0j"""
    n, c = d + 1, np.sqrt(1 - s * s)
    f = np.zeros((n * n, d))
    G = np.zeros((n * n, n * n))
    for j in range(1, n):
        f[j * n, j - 1], f[j, j - 1] = c, s
        G[j, j * n], G[j * n, j] = 1, -1
    return f @ f.T / d, G


rows = []
for d in (2, 4, 8, 16, 24):
    for mu in (1e-1, 1e-2, 1e-4):
        s = np.sqrt(mu / (2 * np.log(d)))
        if s > .7:
            continue
        r, G = family(d, s)
        M = r @ cut(r, (d + 1, d + 1, 1))
        rows.append([np.trace(M) / mu, nuc(M) / np.sqrt(2 * mu * np.log(d)), 2 * abs(np.trace(G @ M)) / (np.sqrt(1 - s * s) * np.sqrt(8 * mu * np.log(d)))])
R = np.array(rows)
check("sigma = (1/d) sum |f_j><f_j|, s^2 = mu/(2 log d). Then mu, |sigma O|_1 = sqrt(2 mu log d) and the rotation's slope c sqrt(8 mu log d) are exact", np.abs(R - 1).max() < 1e-9, f"{len(R)} pairs (d, mu), worst {np.abs(R - 1).max():.0e}")
mu = 1e-2
grow = [(d, np.sqrt(2 * mu * np.log(d)) / mu, np.sqrt(2 * mu * np.log(d)) / Ct(mu, d + 1)) for d in (2., 24., 1e6, 1e30, 1e100, 1e300)]
check("At fixed mu it grows without limit in d, and closes on Astra's C_t", all(p[2] < q[2] < 1 for p, q in zip(grow, grow[1:])) and grow[-1][2] > .95, "mu = 0.01: " + ", ".join(f"d = {d:.0e}: {q:.0f} mu, {t:.2f} C_t" for d, q, t in grow))

print("--- 2. Full rank, a real B, and finite changes")
d, dB = 5, 2
r, G = family(d, np.sqrt(mu / (2 * np.log(d))))
n = d + 1
G3 = np.kron(G, np.eye(dB))
lst, ok = [], True
for eta in (1e-3, 1e-5, 1e-7):
    q = cg(n * n * dB, n * n * dB)
    q = q @ q.conj().T
    q /= np.trace(q).real
    s3 = (1 - eta) * np.kron(r, np.diag([.7, .3])) + eta * q
    O = cut(s3, (n, n, dB))
    m3 = np.trace(s3 @ O).real
    slope = abs(np.trace(s3 @ (O @ G3 - G3 @ O)))
    val = []
    for th in np.linspace(-.3, .3, 241):                                 # exp(th G): a plain rotation of the pairs j0, 0j
        U = np.eye(len(G)) + np.sin(th) * G + (1 - np.cos(th)) * G @ G
        U = np.kron(U, np.eye(dB))
        val.append(np.trace(U @ s3 @ U.T @ O).real - m3)
    drop = min(val)
    com = np.linalg.norm(s3 @ O - O @ s3, 2)
    ok &= np.linalg.eigvalsh(O).min() > -1e-8 and slope <= 2 * Ct(m3, n) and -m3 <= drop < 0
    lst.append((eta, m3, slope, slope / m3, drop / m3, com))
L = np.array(lst)
check("Full rank on A x X x B (6 x 6 x 2), nothing commutes: the slope is still far above mu, and under the bound", ok and L[-1, 3] > 25 and L[:, 5].min() > .01, "; ".join(f"mixed in {e:.0e}: mu {m:.4f}, slope {s:.3f}" for e, m, s, *_ in lst))
check("But the change itself never goes below -mu, however steep the start", (L[:, 4] >= -1).all() and L[-1, 4] < -.05, "deepest point " + ", ".join(f"{v:.2f} mu" for v in L[:, 4]))

print("--- 3. One part at a time")
worst = dict(turn=0, herm=0, neg=0, tr=0, mirror=0, filt=0)
top = dict(A=0, B=0)
for k in range(60):
    dims = [(2, 2, 2), (3, 2, 2), (2, 3, 2), (2, 2, 3)][k % 4]
    a, x, b = dims
    e = [2, 3, a * x * b][k % 3]
    psi = cg(a, x, b, e) * 10 ** rng.uniform(-2, 0, size=(a, x, b, e))
    if e == 2:
        psi = psi + .02 * cg(a, x, b, e)
    psi /= np.linalg.norm(psi)
    v = psi.reshape(-1, e)
    sig = v @ v.conj().T
    O = cut(sig, dims)
    M = sig @ O
    mu_ = np.trace(M).real
    t = M.reshape(*dims, *dims)
    w = {"X": np.einsum("axbayb->xy", t), "A": np.einsum("axbcxb->ac", t), "B": np.einsum("axbaxd->bd", t)}
    worst["herm"] = max(worst["herm"], *(np.linalg.norm(m - m.conj().T) for m in w.values()))
    for P in "AXB":
        g = cg(*w[P].shape)
        g = g + g.conj().T
        worst["turn"] = max(worst["turn"], abs(np.trace(g @ (w[P] - w[P].conj().T))) / np.linalg.norm(g, 2))
    worst["neg"] = max(worst["neg"], -np.linalg.eigvalsh(w["X"])[0] / mu_)
    worst["tr"] = max(worst["tr"], abs(np.trace(w["X"]) - mu_))
    # the mirror: the same vector O psi, written with E in place of X
    mir = np.moveaxis(psi, 1, 3)                                         # A, B, E, X
    s2 = mir.reshape(a * b * e, x) @ mir.reshape(a * b * e, x).conj().T
    t2 = s2.reshape(a, b, e, a, b, e)
    rAE, rBE = np.einsum("abeCbE->aeCE", t2).reshape(a * e, -1), np.einsum("abeaBE->beBE", t2).reshape(b * e, -1)
    rA, rB = np.einsum("abeCbe->aC", t2), np.einsum("abeaBe->bB", t2)
    kAE, kBE = K(rAE).reshape(a, e, a, e), K(rBE).reshape(b, e, b, e)
    Om = np.einsum("aeCE,axbe->CxbE", kAE.conj(), psi) + np.einsum("beBE,axbe->axBE", kBE.conj(), psi) - np.einsum("aC,axbe->Cxbe", K(rA).conj(), psi) - np.einsum("bB,axbe->axBe", K(rB).conj(), psi)
    worst["mirror"] = max(worst["mirror"], np.linalg.norm(Om.reshape(-1, e) - O @ v))
    for P in "AB":
        top[P] = max(top[P], nuc(w[P]) / mu_)
    g = cg(x, x)
    g /= np.linalg.norm(g, 2)
    worst["filt"] = max(worst["filt"], abs(2 * np.trace(g @ w["X"]).real) / (2 * mu_))
check("A rotation on A alone, on X alone or on B alone: slope exactly zero", worst["turn"] < 1e-9, f"60 states, {worst['turn']:.0e}")
check("O psi = O' psi, where O' = K(AE) + K(BE) - K(A) - K(B) does not touch the strip X", worst["mirror"] < 1e-8, f"{worst['mirror']:.0e}")
check("So w_X = tr_AB(sigma O) is >= 0 with trace mu, and ANY act R on the strip alone has slope <= 2|R| mu. No log d", worst["neg"] < 1e-9 and worst["tr"] < 1e-12 and worst["filt"] <= 1 + 1e-12, f"most negative {worst['neg']:.0e} mu, steepest random act {worst['filt']:.2f} of 2|R| mu")

print("--- 4. A wing alone")
WIT = ([-.39451, -.1107, .11059, -.39453, .11067, -.39457, .39452, .11071, -.00703, .28646, -.2864, -.00705, -.28645, -.00709, .00704, -.28645],
       [.34756, -.01834, .41009, .05212, -.01251, -.39272, -.05303, .3262, -.2832, -.05009, -.34062, .01168, .04389, -.37654, .01553, .31867],
       [.34254, .00853, -.08569, .16403, -.06331, .24154, -.51369, .01713, -.10264, .17095, -.35331, -.01402, -.53485, .01041, .08575, -.25202])
out = []
for u in WIT:
    v = np.array(u).reshape(8, 2)
    v /= np.linalg.norm(v)
    M = v @ v.T @ cut(v @ v.T, (2, 2, 2))
    w = np.einsum("axbcxb->ac", M.reshape(2, 2, 2, 2, 2, 2))
    out.append((np.trace(M), nuc(w)))
W = np.array(out)
check("A filter on A alone can beat every fixed multiple of mu that the strip obeys: the slope goes like sqrt(mu) in these witnesses", (W[:, 1] / W[:, 0] > [4, 15, 30]).all() and (W[:, 1] / np.sqrt(W[:, 0]) > .9).all() and (W[:, 1] < [Ct(m, 2) for m in W[:, 0]]).all(), "; ".join(f"mu = {m:.4f}: {t / m:.0f} mu = {t / np.sqrt(m):.2f} sqrt(mu)" for m, t in out))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
