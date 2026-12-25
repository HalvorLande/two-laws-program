"""Sprint 15, turn 10. Closing checks.

Part 1  Is any question in a room settled for sure in the empty state? What is proved, what is computed, and why no smooth argument will do.
Part 2  A room cannot be wholly open and warm at the same time.
Part 3  What "only from within" (0b) is used for in rows U, S and G, and what an ether does to each.

A block with n shells and spin lam - 1/2 about the pole (n = L + 2 - lam) splits: places are M = A + D on even and A - D on odd combinations
of matter and antimatter, and A - D = -S M S, S = (-1)^shell. A question in the half room is settled for sure in the empty state exactly when
the positive vectors of M and those of -SMS have a vector in common. So put both sets side by side: B. Settled means det B = 0.

Run:  python -B -X utf8 -W error s15_t010_closing_checks.py
"""
import math
import sys

import mpmath as mp
import numpy as np

from s15_t007_asymptotic_light_cone import Rays, World, all_pushes, bump, com, few, in_room, norm, push, state

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. Is anything settled for sure?")


def jacobi(n, lam):
    i = np.arange(n)
    a = .5 * np.sqrt(1 - lam ** 2 / (lam + 1. + i[:-1]) ** 2)
    return np.diag(lam / (2. * (lam + i) * (lam + i + 1))) + np.diag(a, 1) + np.diag(a, -1)


mp.mp.dps = 40


def exact(n, lam, flipped=0):
    """B with 40 digits, as a smooth function of lam, also between whole numbers."""
    M = mp.matrix(n)
    for i in range(n):
        M[i, i] = lam / (2 * (lam + i) * (lam + i + 1))
        if i:
            M[i, i - 1] = M[i - 1, i] = mp.sqrt(1 - lam ** 2 / (lam + i) ** 2) / 2
    e, V = mp.eigsy(M)
    B, cols = mp.matrix(n), [j for j in range(n) if e[j] > 0] + [j for j in range(n) if e[j] < 0]
    for c, j in enumerate(cols):
        for i in range(n):
            B[i, c] = V[i, j] * mp.sign(V[0, j]) * (1 if e[j] > 0 else (-1) ** i * (-1 if i < flipped else 1))
    return B


def side_by_side(n, lam, flipped=0):
    """B, for the empty state, or with the lowest shell of matter and antimatter swapped (neutral ether)."""
    e, V = np.linalg.eigh(jacobi(n, lam))
    V = V * np.sign(V[0])                                              # the first entry is never zero
    S = (-1.) ** np.arange(n)
    S[:flipped] *= -1
    return np.hstack([V[:, e > 0], S[:, None] * V[:, e < 0]]), e


worst = 0.
for L, lam in ((5, 1), (5, 3), (9, 2)):
    r = Rays(L, lam)
    B, e = side_by_side(L + 2 - lam, lam)
    c = np.linalg.eigvalsh(in_room(state(r.e), r, r.w > 0))
    # both copies have the same odds up to yes and no; the cosines between the two sets give them
    m = int((e > 0).sum())
    cosines = np.linalg.svd(B[:, :m].T @ B[:, m:], compute_uv=False)
    want = np.sort(np.concatenate([(1 + cosines) / 2, (1 - cosines) / 2, np.full(len(e) - 2 * len(cosines), .5)]))
    worst = max(worst, abs(np.sort(c) - np.sort(np.tile(want, 2))).max())
check("The odds of the questions in a room are (1 + c)/2 and (1 - c)/2, with c the cosines between the two sets", worst < 1e-12, f"{worst:.0e}")
TOP = 16
blocks = [(n, lam) for lam in range(1, TOP + 2) for n in range(1, TOP + 3 - lam)]
middle = min(abs(side_by_side(n, lam)[1]).min() * n for n, lam in blocks)
check("No place lies exactly on the edge, so both halves have the same number of questions", middle > 1e-3, f"nearest, in steps of the blur: {middle:.2f}")


def least(n, lam, flipped=0):
    x = np.linalg.svd(side_by_side(n, lam, flipped)[0], compute_uv=False)[-1]
    if x < 1e-7:                                                       # too near to rounding: again with 40 digits
        B = exact(n, mp.mpf(lam), flipped)
        x = float(mp.sqrt(mp.eigsy(B.T * B, eigvals_only=True)[0]))
    return x


low = {q: least(*q) for q in blocks}
n, lam = min(low, key=low.get)
check(f"Empty state: up to L = {TOP}, in all {len(blocks)} blocks, nothing is settled for sure", low[n, lam] > 1e-14, f"least singular value {low[n, lam]:.1e}, at n = {n}, spin {lam} - 1/2, with 40 digits")
ether = [least(n, 1, 1) for n in range(1, TOP + 2)]
check("Neutral ether, lowest shell: the same", min(ether) > 1e-14, f"{min(ether[1:]):.1e}. With one shell only: {ether[0]:.0f}")
masses = {}
for mass in (2., 5.):
    out = []
    for L in range(1, 13):
        for lam in range(1, L + 2):
            r = Rays(L, lam)
            c = in_room(np.eye(4 * (L + 2 - lam)) - state(r.e, mass=mass), r, r.w > 0)
            C, half = state(r.e, mass=mass), np.kron(np.eye(2), r.U[:, r.w > 0])
            for sea in (C, np.eye(len(C)) - C):
                v, W = np.linalg.eigh(sea)
                out.append(np.linalg.svd(W[:, v > .5].T @ half, compute_uv=False)[-1])
    masses[mass] = min(out)
check("With a mass: the same up to L = 12", min(masses.values()) > 1e-10, few(masses.values(), ".1e"))
odds = {L: min(low[L + 2 - k, k] for k in range(1, L + 2)) ** 2 / 2 for L in (4, 8, 12, 16)}
mine = low[11, 1] ** 2 / 2
check("The same rarest odds as in Astra's own script, L = 10, spin 1/2", abs(mine / 8.663e-14 - 1) < 1e-3, f"{mine:.3e}")
slope = math.log(odds[8] / odds[16]) / 8
check("The rarest odds fall like exp(-cL). So 'never zero' and 'never below a fixed number' are two claims, and only the first can hold", 1.5 < slope < 3.5, few(odds.values(), ".1e") + f" for L = 4, 8, 12, 16, c = {slope:.1f}")
wide = []
for L in (5, 9):
    r = Rays(L, 1)
    k = np.sort(r.w)[L]                                                # one more place than the half room
    c = np.linalg.eigvalsh(in_room(state(r.e), r, r.w > k - 1e-9))
    wide.append(max(c.max(), 1 - c.min()))
check("A region larger than half of the sphere always has a question that is settled for sure. Counting forces it", all(abs(x - 1) < 1e-12 for x in wide), "the room is the largest region that can be free of them")

crossing = {}
for n in (3, 4, 5, 6):
    grid = [mp.mpf(k) / 8 for k in range(1, 41)]
    d = [mp.det(exact(n, x)) for x in grid]
    for x, y, a, b in zip(grid, grid[1:], d, d[1:]):
        if a * b < 0:
            for _ in range(60):
                z = (x + y) / 2
                f = mp.det(exact(n, z))
                x, y, a = (z, y, f) if a * f > 0 else (x, z, a)
            crossing[n, float(z)] = abs(f)
nearest = min(abs(z - round(z)) for _, z in crossing)
check("Between whole spins det B does pass through zero. So no argument that is smooth in the spin can prove that it never does", crossing and max(crossing.values()) < 1e-15 and nearest > 1e-3, "; ".join(f"n = {n}: {z:.4f}" for n, z in crossing))

print("--- 2. Wholly open, or warm")
heat, flat, blind = [], [], []
for L in (16, 32, 64, 128):
    r = Rays(L, 1)
    K = push(r.k, r.X)
    P = np.kron(np.eye(2), r.U[:, r.w > 0])
    v, V = np.linalg.eigh(P.T @ K @ P)
    warm = (V / (1 + np.exp(np.clip(2 * np.pi * v, -500, 500)))) @ V.T
    q = r.U @ (bump(.6)(abs(r.far - .6)) * (r.U.T @ (r.U @ (bump(.6)(abs(r.far - .6)) * r.U[0]))))
    f = P.T @ np.concatenate([q, 0 * r.e])
    f /= norm(f)
    C = P.T @ state(r.e) @ P
    heat.append(norm((C - warm) @ f))
    F = in_room(state(r.e, kind="flat"), r, r.w > 0)
    flat.append(norm((F - warm) @ f))
    blind.append(norm(F - np.eye(len(F)) / 2, 2))
check("Empty state: for a smooth lump in the room it is nearly warm in the time of the one at the pole, 1/2pi. The error falls slowly", heat[-1] < 2e-3 and all(a > b for a, b in zip(heat, heat[1:])), few(heat, ".1e"))
check("Flat state, same room, same clock: it is not, at any size. It is even, and so its own flow stands still", min(flat) > .1 and max(blind) < 1e-11, few(flat, ".2f"))
v = np.linspace(-1, 1, 9)
beta = [float(np.abs(1 / (1 + np.exp(b * v)) - .5).max()) for b in (0., .1, 1., 2 * np.pi)]
check("Even is the same as endlessly hot: only at 1/temperature = 0 are the odds of all energies alike", beta[0] == 0 and beta[1] > .01 and beta[3] > .4, few(beta, ".2f"))

print("--- 3. Three uses of 'only from within'")
w = World(4)
kinds = {"empty": {}, "flat": dict(kind="flat"), "neutral ether": dict(kind="neutral ether", amount=2.), "ether": dict(kind="ether", amount=2.)}
K, still, pushed = all_pushes(w), {}, {}
for name, kw in kinds.items():
    C = state(w.e, **kw)
    away = lambda k: norm((np.eye(len(C)) - C) @ k @ C)                    # how far k takes the whole from itself: the spread of its total
    still[name] = max(away(np.kron(np.eye(2), t)) for t in w.T + w.N)
    pushed[name] = [away(k) for k in K]
check("Row S: 'to move the whole is to do nothing'. For the six turns and shifts that holds with an ether, too", max(still.values()) < 1e-10)
check("For the pushes it holds in the empty and the flat state, and not with an ether", max(pushed["empty"] + pushed["flat"]) < 1e-10 and min(pushed["neutral ether"] + pushed["ether"]) > .5, "; ".join(few(pushed[n], ".2f") for n in ("neutral ether", "ether")))
rng = np.random.default_rng(10)
r3 = rng.normal(size=3)
cross = lambda x: np.array([[0, -x[2], x[1]], [x[2], 0, -x[0]], [-x[1], x[0], 0]])
even = lambda x: np.outer(x, x) - x @ x / 3 * np.eye(3)
law = lambda x: np.kron(cross(x), even(x)) - np.kron(even(x), cross(x))
g = np.linalg.qr(rng.normal(size=(3, 3)))[0]
g = g * np.sign(np.linalg.det(g))
gg = np.kron(g, g)
with_r, fixed_r = norm(gg @ law(r3) @ gg.T - law(g @ r3)), norm(gg @ law(r3) @ gg.T - law(r3))
check("Row U: the law of two real things is the same after a common turn only if the way between them is turned as well", with_r < 1e-12 and fixed_r > .1, f"{with_r:.0e} and {fixed_r:.1f}")

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
