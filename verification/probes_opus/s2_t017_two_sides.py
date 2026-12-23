"""Sprint 2, turn 17. Blurred cuts, independent sides, and something that travels at the top speed.

Part 1  A perfectly sharp cut would cost endlessly much. A finite price sets a least blur.
Part 2  What neither side saw first cannot depend on the order. What both sides can read is
        a list of labels, and given these the sides are independent.
Part 3  If only relations count, moving one part is moving the rest the other way.
        So what moves a body can be read from outside.
Part 4  A label that adds up over the cut, and can be read from any distance, needs something
        without mass. A yes-or-no label does not.

Run:  python -B -X utf8 -W error s2_t017_two_sides.py [seed]
"""
import sys
from itertools import combinations, product

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 17
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. How sharp can a cut be?")


def chain(m, n):
    """Correlations of a free field on an endless chain, mass m, up to distance n."""
    M = 2 ** int(np.ceil(np.log2(max(4 * n, 60 / m))))
    w = np.sqrt(m * m + 4 * np.sin(np.pi * np.arange(M) / M) ** 2)
    return np.fft.ifft(1 / (2 * w)).real[:n], np.fft.ifft(w / 2).real[:n]


def modes(X, P):
    L = np.linalg.cholesky(P)
    return np.sqrt(np.maximum(np.linalg.eigvalsh(L.T @ X @ L), 0.25 + 1e-14))


def field_entropy(X, P):
    v = modes(X, P)
    return float(((v + .5) * np.log(v + .5) - (v - .5) * np.log(v - .5)).sum())


def across(x, gap):
    """What two half lines share across a gap, for a field with mass x / gap."""
    m = x / gap
    L = int(min(7 / m, 400))
    X, P = chain(m, 2 * L + gap + 1)
    at = np.r_[0:L, L + gap:2 * L + gap]
    d = abs(at[:, None] - at[None])
    one = field_entropy(X[d[:L, :L]], P[d[:L, :L]])
    return 2 * one - field_entropy(X[d], P[d])


# A flat cut in three dimensions is a stack of such lines, one for each wave along the cut.
xs = np.array([.1, .2, .35, .5, .75, 1, 1.4, 1.8, 2.4, 3.2, 4.2])
kappa = []
for gap in (3, 6, 12):
    y = xs * np.array([across(x, gap) for x in xs])
    kappa.append((((y[1:] + y[:-1]) / 2 * np.diff(xs)).sum() + y[0] * xs[0] / 2) / (2 * np.pi))
check("What the two sides share across a gap is a fixed number times area / gap squared", max(kappa) / min(kappa) < 1.03 and abs(kappa[-1] - .0055) < 2e-4,
      "number " + ", ".join(f"{k:.5f}" for k in kappa) + " for finer and finer lines. So without a gap it is endless")
least = [np.sqrt(4 * n * kappa[-1] / 2) for n in (1, 118)]
check("A finite price of 1/4 for each Planck area sets a least gap: about one Planck length for the known kinds of matter",
      0.05 < least[0] < 0.2 and 0.5 < least[1] < 2, f"{least[0]:.2f} for one field, {least[1]:.1f} for about 118")

steps = []
for n in (50, 200, 800):                                          # half of a massless line with 2 n points
    q = np.pi * np.arange(1, 2 * n + 1) / (2 * n + 1)
    S = np.sqrt(2 / (2 * n + 1)) * np.sin(np.outer(np.arange(1, n + 1), q))
    w = 2 * np.sin(q / 2)
    v = modes((S / (2 * w)) @ S.T, (S * w / 2) @ S.T)
    level = np.sort(np.log((v + .5) / (v - .5)))
    steps.append((level[2] - level[1]) * np.log(8 * n))
check("The finer the cut, the closer the steps of its generator: they shrink like 1 / log(size / blur). Boosts have no steps",
      max(steps) / min(steps) < 1.15, "step x log: " + ", ".join(f"{s:.1f}" for s in steps))

print("--- 2. Order, and labels")


def random_projector(d):
    q, _ = np.linalg.qr(rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)))
    k = d // 2
    return q[:, :k] @ q[:, :k].conj().T


def order_matters(A, B):
    """Largest change in the odds of 'yes, yes' if the order is swapped, over all states."""
    return abs(np.linalg.eigvalsh(A @ B @ A - B @ A @ B)).max()


pairs = [(random_projector(4), random_projector(4)) for _ in range(40)]
apart = [(np.kron(random_projector(2), np.eye(2)), np.kron(np.eye(2), random_projector(2))) for _ in range(40)]
check("The order never matters exactly when the two questions do not disturb each other",
      max(order_matters(*p) for p in apart) < 1e-12 and min(order_matters(*p) for p in pairs) > 1e-3
      and min(np.linalg.norm(a @ b - b @ a) for a, b in pairs) > 1e-3)


def commutant(ops):
    n = len(ops[0])
    M = np.vstack([np.kron(a, np.eye(n)) - np.kron(np.eye(n), a.T) for a in ops])
    _, s, vh = np.linalg.svd(M, full_matrices=True)
    return [v.conj().reshape(n, n) for v in vh[(s > 1e-9).sum():]]


# Gemini's chain: four places with a charge 0 or 1, total even, flux on the links fixed by the charges
charges = [c for c in product((0, 1), repeat=4) if sum(c) % 2 == 0]
at = {c: i for i, c in enumerate(charges)}


def swap(i, j):
    M = np.zeros((8, 8))
    for c, k in at.items():
        e = list(c)
        e[i], e[j] = 1 - e[i], 1 - e[j]
        M[at[tuple(e)], k] = 1
    return M


def count(i):
    return np.diag([float(c[i]) for c in charges])


left, right = [count(0), count(1), swap(0, 1)], [count(2), count(3), swap(2, 3)]
rest = commutant(left)
both = commutant(left + right)
flux = np.diag([(-1.0) ** (c[0] + c[1]) for c in charges])
span = np.array([b.ravel() for b in both])
inside = np.linalg.matrix_rank(np.vstack([span, flux.ravel()])) == len(both)
check("In the chain both sides can read exactly one thing, the flux through the cut",
      len(both) == 2 and inside and len(rest) == 8, f"{len(both)} independent shared quantities, counting the trivial one")
alike = []
for z in (1, -1):
    keep = np.flatnonzero(np.diag(flux) == z)
    P = np.eye(8)[:, keep]
    l = len(commutant([P.T @ a @ P for a in left]))
    r = len(commutant([P.T @ a @ P for a in right]))
    alike.append((len(keep), l, r))
check("Given the flux, the two sides are independent: the room is a product", all(k ** 2 == l * r and l == r == k ** 2 // 4 for k, l, r in alike),
      f"room, left and right for each flux: {alike}")

print("--- 3. If only relations count")
sx, sy, sz = np.array([[0, 1], [1, 0]]) / 2, np.array([[0, -1j], [1j, 0]]) / 2, np.diag([.5, -.5])


def total(n, first, last):
    out = []
    for s in (sx, sy, sz):
        J = np.zeros((2 ** n, 2 ** n), complex)
        for i in range(first, last):
            J += np.kron(np.kron(np.eye(2 ** i), s), np.eye(2 ** (n - i - 1)))
        out.append(J)
    return out


JA, JB = total(7, 0, 4), total(7, 4, 7)                       # four and three: cannot balance
C = sum((a + b) @ (a + b) for a, b in zip(JA, JB))
none = int((np.linalg.eigvalsh(C) < 1e-9).sum())
JA, JB = total(8, 0, 4), total(8, 4, 8)
C = sum((a + b) @ (a + b) for a, b in zip(JA, JB))
w, V = np.linalg.eigh(C)
V = V[:, w < 1e-9]
worst = max(np.linalg.norm((a + b) @ V) for a, b in zip(JA, JB))
check("In a whole without a direction of its own, the turning of one part is minus that of the rest",
      worst < 1e-9 and V.shape[1] == 14 and none == 0, f"{V.shape[1]} such states of eight small things")
n = rng.normal(size=3)
U = [np.linalg.eigh(sum(c * j for c, j in zip(n, J))) for J in (JA, JB)]
turn = [u @ np.diag(np.exp(s * 1j * e)) @ u.conj().T for (e, u), s in zip(U, (-1, 1))]
psi = V @ (rng.normal(size=14) + 1j * rng.normal(size=14))
phi = rng.normal(size=256) + 1j * rng.normal(size=256)
psi, phi = psi / np.linalg.norm(psi), phi / np.linalg.norm(phi)
check("To turn one part is to turn the rest the other way", np.linalg.norm(turn[0] @ psi - turn[1] @ psi) < 1e-9
      and np.linalg.norm(turn[0] @ psi - psi) > .1 and np.linalg.norm(turn[0] @ phi - turn[1] @ phi) > .1)
cas = V.conj().T @ sum(j @ j for j in JA) @ V
lev = np.round(np.linalg.eigvalsh(cas), 6) + 0.0
kinds = {float(k): int((lev == k).sum()) for k in np.unique(lev)}
ways = {j * (j + 1): c for j, c in ((0, 2), (1, 3), (2, 1))}    # ways to build spin j from four halves
check("Given how much a part turns, everything else about it is independent of the rest", kinds == {k: c * c for k, c in ways.items()},
      f"spin squared and number of states: {kinds}, each a square")

print("--- 4. Reading from far away")
N = 72
k = 2 * np.pi * np.fft.fftfreq(N)
K2 = sum(np.meshgrid(*[2 - 2 * np.cos(k)] * 3, indexing="ij"))
src = np.zeros((N,) * 3)
src[0, 0, 0] = 1


def through(R, m):
    """Flux through the surface of a cube of half width R around a unit source."""
    G = np.fft.ifftn(np.fft.fftn(src) / np.where(K2 + m * m > 0, K2 + m * m, 1)).real
    if m == 0:
        G -= G.mean()
    s = np.arange(-R, R + 1)
    face = np.ix_(s, s)
    return float(6 * (G[R][face] - G[R + 1][face]).sum())


sizes = (3, 6, 12, 20)
light = [through(R, 0) + (2 * R + 1) ** 3 / N ** 3 for R in sizes]
heavy = [through(R, .5) for R in sizes]
pieces = [6 * (2 * R + 1) ** 2 for R in sizes]
check("Without mass the same amount passes every surface, however far away", max(abs(f - 1) for f in light) < 1e-9)
check("With mass it dies out faster than the surface grows, so nothing can be read from far away",
      heavy[0] > 3 * heavy[1] > 30 * heavy[2] > 900 * heavy[3] > 0 and heavy[3] < 1e-3, ", ".join(f"{h:.0e}" for h in heavy) + f" through {pieces} pieces")

# A yes-or-no label on a 3 x 3 torus: links carry 0 or 1, and at each place the sum is even
L = 3
links = [(x, y, d) for x in range(L) for y in range(L) for d in (0, 1)]
no = {l: i for i, l in enumerate(links)}
star = {(x, y): [no[x, y, 0], no[x, y, 1], no[(x - 1) % L, y, 0], no[x, (y - 1) % L, 1]] for x in range(L) for y in range(L)}
plaq = [[no[x, y, 0], no[(x + 1) % L, y, 1], no[x, (y + 1) % L, 0], no[x, y, 1]] for x in range(L) for y in range(L)]


def bits(ls):
    return sum(1 << l for l in ls)


loops = {0}
for p in [bits(p) for p in plaq] + [bits([no[x, 0, 0] for x in range(L)]), bits([no[0, y, 1] for y in range(L)])]:
    loops |= {c ^ p for c in loops}
quiet = np.array(sorted(loops))
charged = quiet ^ bits([no[0, 0, 0]])                            # a charge at (0, 0) and one at (1, 0)


def local(conf, part):
    """State of a few links, if all configurations are superposed equally."""
    mask = bits(part)
    inner = np.array([[c >> l & 1 for l in part] for c in conf]) @ (1 << np.arange(len(part)))
    table = {}
    for c, i in zip(conf & ~mask, inner):
        table.setdefault(int(c), np.zeros(1 << len(part)))[i] += 1
    M = np.array(list(table.values()))
    return M.T @ M / len(conf)


rng_parts = [sorted(rng.choice(18, 3, replace=False)) for _ in range(150)]
few = max(abs(local(quiet, p) - local(charged, p)).max() for p in list(combinations(range(18), 2)) + rng_parts)
ring = [sum((-1.0) ** (bin(c & bits(star[0, 0])).count("1")) for c in conf) / len(conf) for conf in (quiet, charged)]
check("A yes-or-no label can be read around a body although nothing changes on any three links",
      few < 1e-12 and ring == [1.0, -1.0], "it is read only on the whole ring at once, so it needs nothing without mass")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
