"""Sprint 23, turn 1 (Opus). P1(b, c): rules that do know places. Each place splits in two by its own act, V: C^q -> C^q x C^q.

K = q/(q^2+1).  P = mean purity of one place.  For one yes-or-no with Bloch vector r:  r^2/2 <= ln 2 - S <= r^2 ln 2.

Part 1  One random split: P -> K (1 + P). So P* = q/(q^2-q+1), above 1/q. A typical local rule keeps a fixed share of the order in sight.
Part 2  A whole tree of such splits: the mean over the places settles down, with a squared spread of at most 8 (q^2+1)/((q-1)^2 (number of places)).
Part 3  One and the same split everywhere (2a). Which splits hide everything? For yes-or-no's: only those that copy a fact. How rare are they?
Part 4  Splitting and stirring: g layers of random neighbour gates per doubling. Exact mean purity by following the two ends of a stretch of places.
        What shows falls by the factor (2q/(q^2+1))^2 per layer of stirring.
Part 5  Growth at one end only, with stirring everywhere: what shows stays bounded, so its share dies.

Run:  python -B -X utf8 -W error s23_t001_places_local.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []
LN2 = np.log(2)


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def haar(shape, rows, cols):
    """Stack of random isometries from `cols` to `rows` levels."""
    a = rng.normal(size=(*shape, rows, cols)) + 1j * rng.normal(size=(*shape, rows, cols))
    q, r = np.linalg.qr(a)
    d = np.diagonal(r, axis1=-2, axis2=-1)
    return q * (d / abs(d))[..., None, :]


def order(rho):
    p = np.linalg.eigvalsh(rho).clip(1e-300)
    return np.log(rho.shape[-1]) + (p * np.log(p)).sum(-1)


def halves(rho, V):
    """The two daughters of places with states rho under splits V."""
    q = rho.shape[-1]
    big = (V @ rho @ V.conj().swapaxes(-1, -2)).reshape(*rho.shape[:-2], q, q, q, q)
    return np.einsum("...abcb->...ac", big), np.einsum("...abac->...bc", big)


purity = lambda rho: np.einsum("...ab,...ba->...", rho, rho).real
star = lambda q: q / (q * q - q + 1)

# ---------------------------------------------------------------- 1
print("--- 1. One random split")
off, lines = [], []
for q in (2, 3, 4):
    for P in (1., None):
        psi = haar((), q, 1)
        rho = psi @ psi.conj().T if P else np.diag(np.arange(1, q + 1) / (q * (q + 1) / 2)).astype(complex)
        got = purity(halves(np.broadcast_to(rho, (30000, q, q)), haar((30000,), q * q, q))[0])
        said = q / (q * q + 1) * (1 + purity(rho))
        off.append((got.mean() - said) / (got.std() / 30000 ** .5))
    lines.append(f"q={q}: P* = {star(q):.4f}, all alike would be {1 / q:.4f}")
check("Mean purity of a daughter is q/(q^2+1) x (1 + purity of the parent)", max(map(abs, off)) < 4, ", ".join(f"{x:+.1f}" for x in off) + " standard errors")
check("It settles at P* = q/(q^2-q+1), above 1/q by (q-1)/(q(q^2-q+1))", all(abs(star(q) - q / (q * q + 1) * (1 + star(q))) < 1e-15 and abs(star(q) - 1 / q - (q - 1) / (q * (q * q - q + 1))) < 1e-15 for q in (2, 3, 4, 9)), "; ".join(lines))

# ---------------------------------------------------------------- 2
print("--- 2. A whole tree")


def tree(trees, depth, q=2, same=None):
    """States of all places after `depth` rounds of splitting, from one settled place."""
    rho = np.zeros((trees, 1, q, q), complex)
    rho[..., 0, 0] = 1
    for _ in range(depth):
        V = haar(rho.shape[:2], q * q, q) if same is None else np.broadcast_to(same[:, None], (*rho.shape[:2], q * q, q))
        rho = np.concatenate(halves(rho, V), axis=1)
    return rho


table = []
for depth in (3, 5, 7, 9):
    rho = tree(300, depth)
    P, shown = purity(rho).mean(1), order(rho).mean(1)
    table.append((2 ** depth, P.mean(), P.var(), shown.mean(), shown.std(), shown.min()))
check("In a tree of random splits one place shows a fixed share of its order, however many places there are", all(abs(t[1] - 2 / 3) < .02 for t in table[1:]) and all(1 / 6 - .02 < t[3] < LN2 / 3 + .02 for t in table[1:]),
      "; ".join(f"{t[0]} places: {t[3]:.3f} of 0.693, spread {t[4]:.3f}, least {t[5]:.3f}" for t in table))
check("The squared spread of the mean purity is at most 8(q^2+1)/((q-1)^2 places) = 40/places, and falls like 1/places", all(t[2] < 40 / t[0] for t in table) and table[0][2] / table[-1][2] > 20, ", ".join(f"{t[2] * t[0]:.2f}/{t[0]}" for t in table))
exact = .2                                                                              # the state of a place for i.i.d. splits far down the tree
far = np.zeros((200000, 2, 2), complex)
far[:, 0, 0] = 1
for _ in range(12):
    far = halves(far, haar((200000,), 4, 2))[0]
exact, err = order(far).mean(), order(far).std() / 200000 ** .5
check("For yes-or-no's that is between 1/6 and (ln 2)/3 by proof, and by sampling", 1 / 6 < exact < LN2 / 3, f"{exact:.4f} +- {err:.4f}, or {exact / LN2:.1%} of all that a place can hold")

# ---------------------------------------------------------------- 3
print("--- 3. One and the same split everywhere")
s = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])


def bloch_maps(V):
    """The two maps parent -> daughter as r -> T r + c."""
    A, B = [np.einsum("...ab,ibc->...iac", V.conj().swapaxes(-1, -2), np.array([np.kron(x, y) for x, y in pairs])) @ V[..., None, :, :] for pairs in ([(p, np.eye(2)) for p in s], [(np.eye(2), p) for p in s])]
    return [(np.einsum("...iab,jba->...ij", X, s).real / 2, np.einsum("...iaa->...i", X).real / 2) for X in (A, B)]


def shown_forever(V):
    """Mean of |r|^2 over all places, far down a tree with the same split V everywhere. Linear equations for the first two moments."""
    maps = bloch_maps(V)
    n = V.shape[0]
    T1 = sum(T for T, _ in maps) / 2
    c1 = sum(c for _, c in maps) / 2
    m = np.linalg.solve(np.eye(3) - T1, c1[..., None])[..., 0]
    T2 = sum(np.einsum("...ij,...kl->...ikjl", T, T) for T, _ in maps).reshape(n, 9, 9) / 2
    c2 = sum(np.einsum("...ij,...j,...k->...ik", T, m, c) for T, c in maps)
    c2 = (c2 + c2.swapaxes(-1, -2) + sum(np.einsum("...i,...k->...ik", c, c) for _, c in maps)) / 2
    R = np.linalg.solve(np.eye(9) - T2, c2.reshape(n, 9, 1)).reshape(n, 3, 3)
    return np.einsum("...ii->...", R)


def shown_after(V, depth):
    """The same after `depth` rounds from the settled place (0, 0, 1), step by step."""
    maps = bloch_maps(V)
    m = np.broadcast_to(np.array([0, 0, 1.]), (V.shape[0], 3))
    R = np.einsum("...i,...k->...ik", m, m)
    for _ in range(depth):
        cross = sum(np.einsum("...ij,...j,...k->...ik", T, m, c) for T, c in maps) / 2
        R = sum(T @ R @ T.swapaxes(-1, -2) + np.einsum("...i,...k->...ik", c, c) for T, c in maps) / 2 + cross + cross.swapaxes(-1, -2)
        m = sum(np.einsum("...ij,...j->...i", T, m) + c for T, c in maps) / 2
    return np.einsum("...ii->...", R)


V = haar((40,), 4, 2)
rho = tree(40, 11, same=V)
r2 = 2 * purity(rho) - 1
off = np.max(abs(r2.mean(1) - shown_after(V, 11)))
check("Two moments are enough to follow the mean of r^2 down the tree, and they settle where the linear equations say", off < 1e-10 and np.median(abs(shown_after(V, 400) - shown_forever(V))) < 1e-9, f"40 splits, 2048 places: off by {off:.0e}")
check("r^2/2 <= order <= r^2 ln 2 at every place", bool(np.all(order(rho) >= r2 / 2 - 1e-12) and np.all(order(rho) <= r2 * LN2 + 1e-12)))
runs = 400000
r2 = np.concatenate([shown_forever(haar((100000,), 4, 2)) for _ in range(runs // 100000)])
eps = np.array([.02, .01, .005, .0025])
share = np.array([(r2 < e).mean() for e in eps])
power = np.polyfit(np.log(eps), np.log(share), 1)[0]
check("Nearly all splits leave order in sight for good. The share with r^2 below eps goes like eps^2", abs(power - 2) < .25, f"middle value of r^2: {np.median(r2):.3f}. Shares: " + ", ".join(f"r^2 < {e}: {x:.1e}" for e, x in zip(eps, share)) + f". Power {power:.2f}")
copy = np.zeros((4, 2), complex)
copy[0, 0] = copy[3, 1] = 1
turn = lambda k: haar((k,), 2, 2)
kron = lambda a, b: np.einsum("...ab,...cd->...acbd", a, b).reshape(*a.shape[:-2], 4, 4)
W = kron(turn(500), turn(500)) @ copy @ turn(500)
flat = max(np.abs(c).max() for _, c in bloch_maps(W))
deep = tree(40, 12, same=W[:40])
hidden = (2 * purity(deep) - 1).mean(1)
check("Splits that copy a fact, |k> -> |kk> up to turns, send 'all alike' to 'all alike' on both sides. Under them what shows dies out", flat < 1e-14 and np.median(hidden) < 1e-2 and hidden.max() < .9, f"middle {np.median(hidden):.1e}, largest {hidden.max():.2f} (a turn that is nearly none takes long)")
# The converse on paper: 2VV^+ - 1 = sum t_ij s_i x s_j if both sides are flat. Turn it to diagonal t. Its square is 1 only if t_i t_j = 0 for i != j. So VV^+ = (1 +- s_u x s_w)/2, the plane of a copy
bad = 0
for _ in range(400):
    t = rng.normal(size=3)
    X = sum(t[i] * np.kron(s[i], s[i]) for i in range(3))
    dev = np.abs(X @ X - np.trace(X @ X) / 4 * np.eye(4)).max()
    bad += dev < 1e-3 * np.sort(abs(t))[1]
one = np.kron(s[0], s[0])
check("And only they do: a plane that is flat on both sides is (1 +- s_u x s_w)/2", bad == 0 and np.allclose(one @ one, np.eye(4)), "the cross terms t_i t_j s_k x s_k must vanish")

# ---------------------------------------------------------------- 4
print("--- 4. Splitting and stirring")


def layer(P, K, odd):
    """One layer of random gates on a ring. P[l, m] = mean purity of the m places from l on. Gates sit on (a, a+1) with a = odd mod 2."""
    N = P.shape[0]
    l, m = np.meshgrid(np.arange(N), np.arange(N + 1), indexing="ij")
    hitl, hitr = (l - 1 - odd) % 2 == 0, (l + m - 1 - odd) % 2 == 0                       # does the end lie inside a gate?
    val = lambda dl, dr: P[(l + dl) % N, np.clip(m + dr - dl, 0, N)]
    out = np.where(hitl & hitr, K * K * (val(-1, -1) + val(-1, 1) + val(1, -1) + val(1, 1)), np.where(hitl, K * (val(-1, 0) + val(1, 0)), np.where(hitr, K * (val(0, -1) + val(0, 1)), P)))
    out[:, 0] = out[:, N] = 1                                                             # nothing, and the settled whole
    return out


def split(P, K):
    """Every place splits. Daughters of a are 2a and 2a+1."""
    N = P.shape[0]
    l, m = np.meshgrid(np.arange(2 * N), np.arange(2 * N + 1), indexing="ij")
    r = l + m
    out = np.zeros(l.shape)
    for dl in (0, 1):
        for dr in (0, 1):
            w = np.where(l % 2 == 1, K, .5) * np.where(r % 2 == 1, K, .5)
            a, b = np.where(l % 2 == 1, (l - 1) // 2 + dl, l // 2), np.where(r % 2 == 1, (r - 1) // 2 + dr, r // 2)
            out += w * P[a % N, np.clip(b - a, 0, N)]
    out[:, 0] = out[:, 2 * N] = 1
    return out


def stirred(q, g, doublings):
    K = q / (q * q + 1)
    P = np.ones((1, 2))
    for _ in range(doublings):
        P = split(P, K)
        for k in range(g):
            P = layer(P, K, (k + 1) % 2)
    return P[:, 1].mean()


def direct(g, doublings, runs, same=False):
    """The same on real states of 2^doublings yes-or-no's."""
    shown, pur = [], []
    for _ in range(runs):
        psi, N = np.array([1, 0], complex), 1
        V0, U0 = haar((), 4, 2), haar((), 4, 4)
        for _ in range(doublings):
            for a in range(N):                                                            # split place 2a, which stands after 2a daughters
                psi = np.einsum("ij,ajb->aib", V0 if same else haar((), 4, 2), psi.reshape(4 ** a, 2, -1)).reshape(-1)
            N *= 2
            for k in range(g):
                psi = psi.reshape([2] * N)
                if k % 2 == 0:
                    psi = np.moveaxis(psi, 0, -1)                                         # gates on (1,2), (3,4), ..., (N-1,0)
                psi = psi.reshape(-1)
                for a in range(N // 2):
                    psi = np.einsum("ij,ajb->aib", U0 if same else haar((), 4, 4), psi.reshape(4 ** a, 4, -1)).reshape(-1)
                if k % 2 == 0:
                    psi = np.moveaxis(psi.reshape([2] * N), -1, 0).reshape(-1)
        rho = np.array([(lambda m: m @ m.conj().T)(np.moveaxis(psi.reshape([2] * N), i, 0).reshape(2, -1)) for i in range(N)])
        pur.append(purity(rho).mean())
        shown.append(order(rho).mean())
    return np.array(pur), np.array(shown)


pulls = []
for g in (1, 2, 3):
    pur, _ = direct(g, 3, 250)
    pulls.append((pur.mean() - stirred(2, g, 3)) / (pur.std() / 250 ** .5))
check("Following the two ends gives the same mean purity as 250 real states of eight places", max(map(abs, pulls)) < 4, ", ".join(f"{x:+.1f}" for x in pulls) + " standard errors for 1, 2, 3 layers")
settled = {q: [stirred(q, g, 8) - 1 / q for g in range(0, 15)] for q in (2, 3)}
still = [abs(stirred(2, g, 9) / stirred(2, g, 7) - 1) for g in (0, 1, 3)]
check("For each number of layers per doubling, what shows per place stays the same while the room doubles again and again", max(still) < 1e-3 and all(x > 0 for v in settled.values() for x in v), "r^2 for 0, 1, 2, 4, 8 layers: " + ", ".join(f"{2 * settled[2][g]:.1e}" for g in (0, 1, 2, 4, 8)))
rate = {q: np.log((stirred(q, b, 8) - 1 / q) / (stirred(q, a, 8) - 1 / q) * (b / a) ** 1.5) / (b - a) for q, a, b in ((2, 20, 40), (3, 9, 18))}
check("Each layer more costs the factor (2q/(q^2+1))^2, times a power (layers)^(-3/2) in all", all(abs(rate[q] / (2 * np.log(2 * q / (q * q + 1))) - 1) < .03 for q in rate), ", ".join(f"q={q}: {np.exp(rate[q]):.3f}, said {(2 * q / (q * q + 1)) ** 2:.3f}" for q in rate))
_, one_rule = direct(1, 3, 250, same=True)
check("One and the same split and gate everywhere and always (2a), one layer: order shows for nearly all rules", (one_rule > .02).mean() > .9, f"middle {np.median(one_rule):.3f}, share above 0.02: {(one_rule > .02).mean():.0%}")

# ---------------------------------------------------------------- 5
print("--- 5. Growth at one end only")


def at_one_end(steps, q=2, layers=2):
    """An open row. Each step brings one settled place at the right end, then `layers` layers of random gates. Gives sum over places of (P - 1/q)."""
    K = q / (q * q + 1)
    size = steps + 1
    P = np.ones((size + 1, size + 1))                                                      # P[l, r] for the places l .. r-1
    out = []
    for N in range(1, size + 1):
        old = P.copy()
        P[:N, N] = old[:N, N - 1]                                                         # the new place N-1 is settled for itself
        P[N, N] = 1
        for k in range(layers):
            odd = (N + k) % 2
            inside = lambda c: (c - 1 - odd) % 2 == 0 and 1 <= c - 0 and c + 1 <= N
            hit = np.array([inside(c) for c in range(size + 1)])
            up = np.where(hit[:, None], K * (np.roll(P, 1, 0) + np.roll(P, -1, 0)), P)
            P = np.where(hit[None, :], K * (np.roll(up, 1, 1) + np.roll(up, -1, 1)), up)
            same = np.arange(size + 1)
            P[same, same] = 1
        out.append(sum(P[i, i + 1] - 1 / q for i in range(N)))
    return np.array(out)


total = at_one_end(160)
check("What shows adds up to a fixed amount, while the row grows. So its share goes to nothing like 1/(number of places)", abs(total[159] / total[79] - 1) < 1e-3, f"sum of r^2 over the places: {2 * total[39]:.3f}, {2 * total[79]:.3f}, {2 * total[159]:.3f} at 40, 80, 160 places")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
