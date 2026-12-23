"""Sprint 2, turn 19. Which of our sentences follow from the others?

Part 1  "All clear pairs are alike" does not follow from "all clear states are alike".
Part 2  "Like can act on like": what a pair can do when there is nothing else in the world.
Part 3  "Little by little" follows: turns that show in the smallest thing and reach all its
        clear states come in steps as small as you like, and so do all other moves.
Part 4  "What does not touch shares nothing": when it follows and when it does not.
Part 5  In the small everything looks like empty space.

Run:  python -B -X utf8 -W error s2_t019_fewer_sentences.py [seed]
"""
import sys
from itertools import combinations

import numpy as np
from scipy.linalg import expm

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 19
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. Clear states and clear pairs")


def polygon(n):
    a = 2 * np.pi * np.arange(n) / n
    return np.c_[np.cos(a), np.sin(a)]


def clear_pairs(P):
    """Pairs with a question that is surely yes for one and surely no for the other."""
    n, out = len(P), set()
    for t in np.linspace(0, 2 * np.pi, 720 * n, endpoint=False):
        v = P @ [np.cos(t), np.sin(t)]
        top, low = np.flatnonzero(v > v.max() - 1e-9), np.flatnonzero(v < v.min() + 1e-9)
        out |= {frozenset((int(i), int(j))) for i in top for j in low}
    return out


def kinds(n):
    """Kinds of clear pairs of a regular polygon, up to its turns and mirror images."""
    return {min((i - j) % n, (j - i) % n) for i, j in map(tuple, clear_pairs(polygon(n)))}


found = {n: len(kinds(n)) for n in range(3, 9)}
check("In all regular polygons the clear states are alike, but only in the odd ones are the clear pairs alike",
      all((found[n] == 1) == (n % 2 == 1) for n in found), f"corners: kinds of clear pairs {found}")

print("--- 2. Two alike things and nothing else")


def null_dim(M):
    s = np.linalg.svd(M, compute_uv=False)
    return M.shape[1] - int((s > 1e-9 * max(1, s[0])).sum())


def turns_of(n):
    out = []
    for i, j in combinations(range(n), 2):
        a = np.zeros((n, n))
        a[i, j], a[j, i] = 1, -1
        out.append(a)
    return out


def free_changes(gens, basis, extra=()):
    """How many independent changes of the pair look the same however the two are described."""
    n = len(gens[0])
    both = [np.kron(g, np.eye(n)) + np.kron(np.eye(n), g) for g in gens]
    cols = []
    for b in basis:
        parts = [b @ g - g @ b for g in both] + [np.kron(m, m) @ b - b @ np.kron(m, m) for m in extra]
        cols.append(np.concatenate([np.r_[p.real.ravel(), p.imag.ravel()] for p in parts]))
    return null_dim(np.array(cols).T)


real = {n: free_changes(turns_of(n), turns_of(n * n)) for n in (3, 4)}
check("In real quantum theory two alike things alone can do nothing at all", set(real.values()) == {0}, f"levels: free changes {real}")


def unitary_basis(n):
    out = [1j * np.diag(np.eye(n)[i]) for i in range(n)]
    for a in turns_of(n):
        out += [a.astype(complex), 1j * abs(a)]
    return out


comp = {n: free_changes(unitary_basis(n), unitary_basis(n * n)) for n in (2, 3)}
check("In complex quantum theory they can do exactly one thing, besides a phase that nobody sees", set(comp.values()) == {2}, f"levels: free changes with the phase {comp}")
flat = free_changes(turns_of(2), turns_of(4))
flat_mirror = free_changes(turns_of(2), turns_of(4), [np.diag([1., -1.])])
check("Real two-level things can only turn by themselves, one way rather than the other. A mirror removes it", flat > 0 and flat_mirror == 0, f"{flat} without a mirror, {flat_mirror} with it")


def state(n, k=None):
    v = rng.normal(size=(n, k or n)) + 1j * rng.normal(size=(n, k or n))
    r = v @ v.conj().T
    return r / np.trace(r).real


n = 3
swap = np.array([[float(i == l and j == k) for k in range(n) for l in range(n)] for i in range(n) for j in range(n)])


def push(a, b, eps=1e-5):
    """First change of the first thing when the pair does its one thing for a short while."""
    U, V = expm(-1j * eps * swap), expm(1j * eps * swap)
    r = np.kron(a, b)
    part = lambda m: np.trace(m.reshape(n, n, n, n), axis1=1, axis2=3)
    return (part(U @ r @ U.conj().T) - part(V @ r @ V.conj().T)) / (2 * eps)


a, b, c = state(n), state(n), state(n)
u = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))[0]
turn = lambda m: u @ m @ u.conj().T
errs = [abs(push(turn(a), turn(b)) - turn(push(a, b))).max(), abs(push(a, .3 * b + .7 * c) - .3 * push(a, b) - .7 * push(a, c)).max(), abs(push(a, np.eye(n) / n)).max(),
        abs(push(a, b) + 1j * (b @ a - a @ b)).max()]
check("That one thing has all that 'like acts on like' asked for: same however described, averages, nothing from complete indecision",
      max(errs) < 1e-8 and abs(push(a, b)).max() > 1e-2)

print("--- 3. Little by little")


def rotation(axis, angle):
    x, y, z = axis / np.linalg.norm(axis)
    return expm(angle * np.array([[0, -z, y], [z, 0, -x], [-y, x, 0]]))


def group(gens, limit=200):
    G = [np.eye(3)]
    for g in G:
        for h in gens:
            new = h @ g
            if not any(abs(new - k).max() < 1e-7 for k in G):
                G.append(new)
                if len(G) >= limit:
                    return G
    return G


gold = (1 + 5 ** .5) / 2
solids = {"tetrahedron": group([rotation(np.array([1., 1, 1]), 2 * np.pi / 3), rotation(np.array([0., 0, 1]), np.pi)]),
          "cube": group([rotation(np.array([1., 1, 1]), 2 * np.pi / 3), rotation(np.array([0., 0, 1]), np.pi / 2)]),
          "icosahedron": group([rotation(np.array([0., 1, gold]), 2 * np.pi / 5), rotation(np.array([1., 1, 1]), 2 * np.pi / 3)])}
sizes = {k: len(g) for k, g in solids.items()}
probe = rng.normal(size=(3000, 3))
probe /= np.linalg.norm(probe, axis=1)[:, None]
miss = {}
for k, g in solids.items():
    orbit = np.array([h @ probe[0] for h in g])
    miss[k] = float(np.degrees(np.arccos(np.clip((probe @ orbit.T).max(1), -1, 1))).max())
check("Finitely many turns never reach all clear states", sizes == {"tetrahedron": 12, "cube": 24, "icosahedron": 60} and 10 < min(miss.values()) < max(miss.values()) < 60,
      ", ".join(f"{k}: {sizes[k]} turns, misses by {miss[k]:.0f} degrees" for k in miss))
small = []
for _ in range(2):                                                # two turns about different axes, by any amount
    t = rng.uniform(.5, 2.5) * np.arange(1, 10001)
    away = np.degrees(abs((t + np.pi) % (2 * np.pi) - np.pi))
    small.append([float(away[:k].min()) for k in (10, 100, 1000, 10000)])
check("Endlessly many turns always include turns as small as you like: among n of them, one below 360 / n degrees",
      all(s[i] <= 360 / 10 ** (i + 1) for s in small for i in range(4)) and all(s[3] > 0 for s in small),
      "smallest among 10, 100, 1000 and 10000: " + ", ".join(f"{x:.3f}" for x in small[0]))


def spin(j):
    m = np.arange(j, -j - 1, -1)
    up = np.diag(np.sqrt(j * (j + 1) - m[1:] * (m[1:] + 1)), 1)
    return (up + up.T) / 2, (up - up.T) / 2j, np.diag(m)


reach = {}
for j in (1, 2, 3, 4):                                            # real kinds of displacement with 2j + 1 directions
    J = spin(j)
    m = np.arange(j, -j - 1, -1)
    C = np.zeros((2 * j + 1, 2 * j + 1), complex)                 # change of basis in which the turns are real
    for i, q in enumerate(m):
        k = int(j + q)
        if q > 0:
            C[i, i], C[i, k] = (-1.) ** q / 2 ** .5, 1 / 2 ** .5
        elif q == 0:
            C[i, i] = 1
        else:
            C[i, i], C[i, k] = 1j / 2 ** .5, -1j * (-1.) ** q / 2 ** .5
    R = [C @ (-1j * x) @ C.conj().T for x in J]
    assert max(abs(r.imag).max() for r in R) < 1e-9
    v = rng.normal(size=2 * j + 1)
    reach[2 * j + 1] = int(np.linalg.matrix_rank(np.array([r.real @ v for r in R]), tol=1e-9))
quat = [np.block([[(-1j * s).real, -(-1j * s).imag], [(-1j * s).imag, (-1j * s).real]]) for s in spin(.5)]
v = rng.normal(size=4)
four = int(np.linalg.matrix_rank(np.array([q @ v for q in quat])))
full = expm(2 * np.pi * quat[2])
idle = expm(-2j * np.pi * spin(.5)[2])
rho = state(2)
check("Such turns reach all directions of a displacement only in three dimensions",
      [d for d, r in reach.items() if r == d - 1] == [3], f"dimensions: reached directions {reach}")
check("Four dimensions would also do, but there a full turn moves everything and does not show in the smallest thing",
      four == 3 and abs(full + np.eye(4)).max() < 1e-9 and abs(idle @ rho @ idle.conj().T - rho).max() < 1e-9)


def boost(v):
    s = np.linalg.norm(v)
    g = 1 / np.sqrt(1 - s * s)
    B = np.eye(4)
    B[0, 0], B[0, 1:], B[1:, 0] = g, -g * v, -g * v
    B[1:, 1:] += (g - 1) * np.outer(v, v) / s ** 2
    return B


v0, axis = np.array([.6, 0, 0]), np.array([0., 0, 1])
tiny = []
for ang in (.1, .01, .001):
    r = rotation(axis, ang)
    tiny.append((abs(boost(v0) @ boost(-(r @ v0)) - np.eye(4)).max() / ang, np.linalg.norm(r @ v0 - v0) / ang))
x = np.array([1., 0, 0])                                          # an event moved by x, seen before and after a boost and its undoing
B = boost(v0)
shift = B @ np.r_[0, x] - np.r_[0, x]
check("One displacement and one change of speed, turned a little and undone, give displacements and changes of speed as small as you like",
      max(t[0] for t in tiny) / min(t[0] for t in tiny) < 1.1 and max(t[0] for t in tiny) < 2 and abs(tiny[0][1] - .6) < .01)
check("Speed and place together give a shift in time", abs(shift[0]) > .5, f"{shift[0]:.2f} for a step of 1 at speed 0.6")

print("--- 4. Not touching")


def entropy(r):
    w = np.linalg.eigvalsh(r)
    return float(-(w[w > 1e-14] * np.log2(w[w > 1e-14])).sum())


def keep(psi, sites):
    q = int(np.log2(psi.size))
    t = np.moveaxis(psi.reshape([2] * q), sites, range(len(sites))).reshape(2 ** len(sites), -1)
    return t @ t.conj().T


ghz = np.zeros(16)
ghz[[0, 15]] = .5 ** .5
pairs4 = np.zeros((2,) * 8)                                       # four pairs: (0,1) (2,3) (4,5) (6,7)
for i, j, k, l in np.ndindex(2, 2, 2, 2):
    pairs4[i, i, j, j, k, k, l, l] = .25
sh = lambda p, A, B: entropy(keep(p, A)) + entropy(keep(p, B)) - entropy(keep(p, A + B))
check("Each place by itself completely open does not mean that places share nothing. Two places together must be completely open",
      abs(entropy(keep(ghz, [0])) - 1) < 1e-9 and abs(sh(ghz, [0], [2]) - 1) < 1e-9 and entropy(keep(ghz, [0, 2])) < 2 - .5
      and abs(entropy(keep(pairs4.ravel(), [0, 2])) - 2) < 1e-9 and abs(sh(pairs4.ravel(), [0], [2])) < 1e-9 and abs(sh(pairs4.ravel(), [0], [1]) - 2) < 1e-9)

print("--- 5. In the small")
worst, tight = 0, 1e9
for _ in range(60):
    p = rng.normal(size=2 ** 9) + 1j * rng.normal(size=2 ** 9)
    if rng.random() < .5:
        p *= rng.random(2 ** 9) < .1
    elif rng.random() < .5:                                       # some places settled for sure
        fixed = int(rng.integers(1, 2 ** 6)) << 3
        p *= (np.arange(2 ** 9) & fixed) == 0
    p /= np.linalg.norm(p)
    whole = keep(p, list(range(6)))
    loss = 6 - entropy(whole)
    cells = [keep(p, [i, i + 1]) for i in (0, 2, 4)]
    worst = max(worst, sum(2 - entropy(c) for c in cells) - loss)
    for c in cells:
        seen = abs(np.linalg.eigvalsh(c - np.eye(4) / 4)).sum() / 2
        tight = min(tight, (2 - entropy(c)) * np.log(2) / 2 - seen ** 2)
check("What the cells of a room lose adds up to no more than what the room loses", worst < 1e-9)
check("What anyone can notice in a cell is at most the root of half its loss", tight > -1e-9)


def warm(size, T):
    """How far a warm row of cells of a given size is from an empty one, as a loss."""
    k = (np.arange(200000) + .5) / 200000 * np.pi
    e = -np.cos(k)
    f = 1 / (np.exp(np.clip(e / T, -500, 500)) + 1)
    d = np.arange(size)
    hot = np.array([(f * np.cos(k * r)).mean() for r in d])
    cold = np.array([.5 if r == 0 else np.sin(np.pi * r / 2) / (np.pi * r) for r in d])
    at = abs(d[:, None] - d[None])

    def log(M):
        w, V = np.linalg.eigh(M)
        return V @ np.diag(np.log(w)) @ V.T
    H, C, I = hot[at], cold[at], np.eye(size)
    return float(np.trace(H @ (log(H) - log(C)) + (I - H) @ (log(I - H) - log(I - C))))


T = .005
losses = [warm(s, T) for s in (4, 8, 16)]
steps = [losses[i + 1] / losses[i] for i in range(2)]
check("A warm bath is at rest in one way only. In the large this shows. In the small it fades with the fourth power of the size",
      losses[0] > 0 and all(14 < s < 19 for s in steps) and warm(8, .3) > .1, "each doubling: " + ", ".join(f"{s:.1f}" for s in steps) + " times more to notice")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
