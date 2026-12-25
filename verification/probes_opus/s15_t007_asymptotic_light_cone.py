"""Sprint 15, turn 7. The family W(L): a finite room with a light cone, and no twin outside it.

One thing: the waves of a spin-1/2 field on a sphere of radius 1, two copies, energies up to L + 3/2 (the shells).
The world: all ways to fill them, 2 to the power 4 n. The moves are exp(i s K) with K cut off at the last shell.
A room or region R: everything built from an even number of c(f), c*(f), f in the range of the projector "cos(distance) > ..".

Part 1  The worlds are nested, the moves are unitary, the empty state is left alone exactly.
Part 2  Chains of pushes: what goes to zero, for which questions, and what does not.
Part 3  The light cone, and how long it lasts.
Part 4  All states that no move changes. There are more than the empty one.
Part 5  What parts that do not touch share.

Run:  python -B -X utf8 -W error s15_t007_asymptotic_light_cone.py
"""
import math
import sys
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.linalg import expm, logm
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import expm_multiply

norm, dag = np.linalg.norm, lambda m: m.conj().T
com = lambda a, b: a @ b - b @ a
few = lambda xs, f=".0e": ", ".join(format(float(x), f) for x in xs)
t1, t2, t3 = np.array([[0, 1], [1, 0.]]), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1])
src = (Path(__file__).parent / "s3_t013_one_world.py").read_text(encoding="utf-8")
ns = dict(np=np, norm=norm, dag=dag, pi=np.pi)
exec(src[src.index("class Rays"):src.index("w8 = W[8]")], ns)             # the finite sphere of Sprint 3, unchanged
exec(src[src.index("def couple"):src.index("sizes = [4")], ns)
Rays, World = lru_cache(None)(ns["Rays"]), ns["World"]
bump = lambda r: lambda x: np.where(x < r, np.exp(-1 / np.maximum(1e-9, 1 - (x / r) ** 2)), 0)


@lru_cache(None)
def angles(mass, top):
    """Shell by shell, how far the empty state is turned by the mass (turn 1, section 4)."""
    b = np.arctan2(mass, np.arange(1.5, 60000.) + .5)
    t, out = b[-1], np.zeros(len(b))
    for i in range(len(b) - 1, -1, -1):
        t = 2 * b[i] - t
        out[i] = t
    return np.pi + out[:top]


def state(e, kind="empty", mass=0., amount=0.):
    """Which one-quantum states are filled, as a matrix C: odds of f are <f, C f>. e = energies of one copy."""
    shell = (abs(e) - 1.5).round().astype(int)
    if kind == "ether":                                              # some shells of matter on top of the massless empty state
        return np.diag(np.concatenate([e < amount, -e < amount]) * 1.)
    if kind == "neutral ether":                                      # as much matter as antimatter
        return np.diag(np.concatenate([(e < 0) != (abs(e) < amount), (e > 0) != (abs(e) < amount)]) * 1.)
    if kind == "warm":
        return np.diag(1 / (1 + np.exp(np.concatenate([e, -e]))))
    if kind == "flat":                                                 # see part 4
        return (np.eye(2 * len(e)) + np.kron(t2, np.diag((-1.) ** shell * np.sign(e)))) / 2
    c = (angles(mass, shell.max() + 1)[shell] + amount * (-1.) ** shell) / 2      # amount = 0: empty. Else "tilted"
    F = np.vstack([np.diag(np.where(e > 0, np.cos(c), np.sin(c))), np.diag(np.where(e > 0, np.sin(c), np.cos(c)))])
    return F @ F.T


def push(k, X, mass=0.):
    return np.kron(t3, k) + mass * np.kron(t1, X)


def openness(C):
    v = np.clip(np.linalg.eigvalsh(C), 1e-15, 1 - 1e-15)
    return float(-(v * np.log(v) + (1 - v) * np.log(1 - v)).sum())


def in_room(C, r, chosen):
    P = np.kron(np.eye(2), r.U[:, chosen])
    return dag(P) @ C @ P


def openness_of(L, chosen, **kw):
    """Openness of a region round the pole, summed over all spins about it."""
    out = 0.
    for lam in range(1, L + 2):
        r = Rays(L, lam)
        if chosen(r.w).any():
            out += 2 * lam * openness(in_room(state(r.e, **kw), r, chosen(r.w)))
    return out


def shared(L, cap=1., **kw):
    """What two opposite caps share, and that against the price of the edge of one."""
    c = math.cos(cap)
    a, b, ab = (openness_of(L, f, **kw) for f in (lambda w: w > c, lambda w: w < -c, lambda w: abs(w) > c))
    return a + b - ab, (a + b - ab) / a


G = np.zeros((4, 5, 5))
for _a in range(4):
    G[_a, 0, _a + 1] = G[_a, _a + 1, 0] = 1
eps3 = lambda a, b: (3 - a - b, 1 if (b - a) % 3 == 1 else -1)
sparse = lambda A: csr_matrix(np.where(abs(A) > 1e-13, A, 0))
turn_of = lambda n, s: expm(s * np.tensordot(n, G, 1))
AXES = np.array([[1, .5, 0, .3], [0, .4, 1, -.6]])
AXES /= norm(AXES, axis=1)[:, None]


def all_pushes(w, mass=0., k=None):
    return [push(a, b, mass) for a, b in zip(k or w.k, w.X)]


def single(w, K, g):
    """The one move that belongs to g, a 5 x 5 matrix."""
    c = logm(g).real
    out = sum(c[0, a + 1] * K[a] for a in range(4)).astype(complex)
    for a in range(4):
        for b in range(a):
            out += c[a + 1, b + 1] * np.kron(np.eye(2), w.N[b] if a == 3 else eps3(a, b)[1] * w.T[eps3(a, b)[0]])
    return sparse(1j * out)


def there_and_back(w, K, s, q):
    """Two pushes forth and back, against the one turn that they should make. Returns the misfit and the moved q."""
    g1, g2 = turn_of(AXES[0], s), turn_of(AXES[1], s)
    A = [sparse(1j * s * sum(c * k for c, k in zip(n, K))) for n in AXES]
    v = q
    for B in (-A[1], -A[0], A[1], A[0]):
        v = expm_multiply(B, v)
    return norm(v - expm_multiply(single(w, K, g1 @ g2 @ np.linalg.inv(g1) @ np.linalg.inv(g2)), q)), v


def main():
    results = []

    def check(name, ok, detail=""):
        results.append(bool(ok))
        print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))

    print("--- 1. The family")
    ok = 0.
    for lam in (1, 4):
        a, b = Rays(9, lam), Rays(17, lam)
        n, m = len(a.e) // 2, len(b.e) // 2
        at = np.concatenate([np.arange(n), m + np.arange(n)])
        ok = max(ok, abs(a.X - b.X[np.ix_(at, at)]).max(), abs(a.k - b.k[np.ix_(at, at)]).max())
    check("Each world lies in the next: places and pushes are those of the larger one, cut off", ok < 1e-13, f"{ok:.0e}")
    W = {L: World(L) for L in (4, 6, 8)}
    fit = {}
    for L in (4, 6):
        for mass in (0., 2.):
            K = all_pushes(W[L], mass)
            inner = np.tile(abs(W[L].e) < L + 1.4, 2)
            bad = np.zeros(K[0].shape)
            for a in range(4):
                for b in range(a):
                    want = -1j * np.kron(np.eye(2), W[L].N[b] if a == 3 else eps3(a, b)[1] * W[L].T[eps3(a, b)[0]])
                    bad = np.maximum(bad, abs(com(K[a], K[b]) - want))
            C = state(W[L].e, mass=mass)
            fit[L, mass] = bad[:, inner].max(), bad[:, ~inner].max(), max(abs(com(k, C)).max() for k in K)
    check("Two small pushes make the right turn exactly, for all that is not in the last shell", max(f[0] for f in fit.values()) < 1e-10, few(f[0] for f in fit.values()))
    check("In the last shell the error is of order one or larger, and does not go away", min(f[1] for f in fit.values()) > 1, few((f[1] for f in fit.values()), ".1f"))
    check("The empty state is left alone by all four pushes, last shell and all, with and without a mass", max(f[2] for f in fit.values()) < 1e-12, few(f[2] for f in fit.values()))

    print("--- 2. Chains of pushes")
    miss, moved = {}, 0.
    for mass in (0., 2.):
        for s in (.3, .6, 1.2):
            for L, w in W.items():
                q = np.concatenate([w.lump([.2, .1, 0, 1]), 0 * w.e]).astype(complex)
                miss[mass, s, L], v = there_and_back(w, all_pushes(w, mass), s, q)
                C = state(w.e, mass=mass)
                moved = max(moved, abs(np.vdot(v, C @ v) - np.vdot(q, C @ q)))
    row = lambda m, s: [miss[m, s, L] for L in W]
    check("For one fixed lump and fixed pushes the misfit falls as the world grows", all(a > b for m in (0., 2.) for s in (.3, .6, 1.2) for a, b in zip(row(m, s), row(m, s)[1:])), "; ".join(few(row(m, .3)) for m in (0., 2.)))
    check("Not for all pushes at once: at any fixed size, strong ones miss altogether", min(row(0., 1.2) + row(2., 1.2)) > .5, "speeds .3, .6, 1.2 at L = 8: " + few(miss[0., s, 8] for s in (.3, .6, 1.2)))
    check("The odds in the empty state do not change, even where the chain itself misses altogether", moved < 1e-13, f"{moved:.0e}")

    print("--- 3. The light cone, and how long it lasts")
    gd, back = lambda x: 2 * np.arctan(np.tanh(x / 2)), lambda y: np.arcsinh(np.tan(y))
    edge = gd(back(.8) + .4)                                       # where light from .8 has come after .4 by the clock at the pole
    leak, worst = {}, {}
    for mass in (0., 8.):
        for L in (16, 32, 64, 128):
            r = Rays(L, 1)
            e, V = np.linalg.eigh(push(r.k, r.X, mass))
            U = (V * np.exp(-.4j * e)) @ V.T
            far, Q = np.tile(r.far, 2), np.kron(np.eye(2), r.U)
            leak[mass, L] = [norm((Q.T @ U @ np.concatenate([r.shape(f), 0 * r.e]))[far > edge]) for f in (bump(.8), lambda d: (d < .8) * 1.)]
            worst[mass, L] = norm(Q[:, far > edge].T @ U @ Q[:, far < .8], 2)
    smooth = [[leak[m, L][0] for L in (16, 32, 64, 128)] for m in (0., 8.)]
    check("What a smooth lump sends beyond the light cone goes to zero, with and without a mass", all(x[0] > 100 * x[-1] and all(a > b for a, b in zip(x, x[1:])) for x in smooth), "; ".join(few(x) for x in smooth))
    check("For the worst lump of each size it does not", min(worst.values()) > .05, few((worst[0., L] for L in (16, 32, 64, 128)), ".2f") + ". With a sharp edge: " + few((leak[0., L][1] for L in (16, 32, 64, 128)), ".2f"))
    big, ts = 256, np.arange(.25, 5.1, .25)

    def later(L, mass):
        r = Rays(L, 1)
        e, V = np.linalg.eigh(push(r.k, r.X, mass))
        f = np.concatenate([np.exp(-abs(r.e) / 2) * (r.e > 0), 0 * r.e])
        out = np.zeros((4, big + 1, len(ts)), complex)
        out[:, :L + 1] = ((V * (V.T @ f)) @ np.exp(-1j * np.outer(e, ts))).reshape(4, L + 1, -1) / norm(f)
        return out.reshape(-1, len(ts))

    ends = {}
    for mass in (0., 8.):
        true = later(big, mass)
        ends[mass] = [ts[np.argmax(norm(later(L, mass) - true, axis=0) > .1)] for L in (8, 16, 32, 64)]
    steps = np.array([np.diff(x) for x in ends.values()])
    check("A world of size L keeps time only for about log L. Then all is wrong", (steps > 0).all() and steps.max() <= 1. and abs(steps.mean() - math.log(2)) < .25, "error above .1 first at t = " + "; ".join(few(x, ".2f") for x in ends.values()) + f" for L = 8, 16, 32, 64. Mean step {steps.mean():.2f}, log 2 = .69")

    print("--- 4. All states that no move changes")
    w = World(1)
    ways = {}
    for mass in (0., 2.):
        K = all_pushes(w, mass)
        one = np.eye(len(K[0]))
        M = np.vstack([np.kron(k, one) - np.kron(one, k.T) for k in K])
        ways[mass] = int((np.linalg.svd(M, compute_uv=False) < 1e-9).sum())
    check("What commutes with all pushes: 2 x 2 matrices, twice without a mass, once with one", ways == {0.: 8, 2.: 4}, str(ways))
    still, flat, tilted = 0., 0., 0.
    for mass in (0., 2., 8.):
        for lam in (1, 3):
            r = Rays(12, lam)
            K = push(r.k, r.X, mass)
            for kw in (dict(mass=mass), dict(mass=mass, amount=.3), dict(kind="flat")):
                C = state(r.e, **kw)
                still = max(still, abs(com(K, C)).max(), abs(C @ C - C).max())
            c = in_room(state(r.e, kind="flat"), r, r.w > 0)
            flat = max(flat, abs(c - np.eye(len(c)) / 2).max())
    check("So the empty state is not the only one: tilted ones and a flat one are clear and unmoved, too", still < 1e-12, f"{still:.0e}")
    check("In the flat one the room (half of the sphere) is wholly open: every question is even, to the last bit", flat < 1e-12, f"{flat:.0e}")

    print("--- 5. What parts that do not touch share")
    S = {name: [shared(L, **kw) for L in (8, 16, 32)] for name, kw in dict(empty={}, tilted=dict(amount=.3), little=dict(amount=.03), flat=dict(kind="flat")).items()}
    e = S["empty"]
    check("Empty: against the price of the edge it goes to zero", e[0][1] > 5 * e[2][1] and e[0][1] > e[1][1] > e[2][1], few(x[1] for x in e))
    check("But what is shared does not go to zero itself. It stays", max(x[0] for x in e) < 1.3 * min(x[0] for x in e), few((x[0] for x in e), ".3f"))
    caps = [shared(32, c)[0] for c in (1.2, 1., .8, .6)]
    check("It gets less when the parts are smaller and lie further apart", all(a > 3 * b for a, b in zip(caps, caps[1:])), "caps 1.2, 1, .8, .6: " + few(caps))
    check("Tilted states share more and more against the price, also with the tiniest tilt", all(S[n][0][1] < S[n][1][1] < S[n][2][1] for n in ("tilted", "little")), "; ".join(few((x[1] for x in S[n]), ".2f") for n in ("tilted", "little")))
    check("In the flat one opposite caps share all they have", all(abs(x[1] - 2) < 1e-9 for x in S["flat"]), few((x[1] for x in S["flat"]), ".3f"))

    print(f"\n{sum(results)}/{len(results)} checks passed")
    return all(results)


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
