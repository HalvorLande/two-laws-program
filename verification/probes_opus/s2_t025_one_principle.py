"""Sprint 2, turn 25. "Nothing is preferred", said once.

Part 1  Two faces of one sentence: "looks the same from here and from there" and "a move takes
        one to the other". And: a short list of equal numbers is not enough.
Part 2  Which bodies have all clear pairs alike.
Part 3  The three things a preference can be: told apart, reached, odds. Each can go wrong alone.
Part 4  Too strict a reading forbids gravity.
Part 5  A settled fact is a ground.
Part 6  "At hand": alike neighbourhoods, though no move of the whole world joins them.

Run:  python -B -X utf8 -W error s2_t025_one_principle.py [seed]
"""
import sys
from itertools import combinations, permutations, product

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 25
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def classes(items, same):
    """Sort items into groups, two in one group if `same` says so."""
    groups = []
    for x in items:
        for g in groups:
            if same(g[0], x):
                g.append(x)
                break
        else:
            groups.append([x])
    return groups


print("--- 1. Two faces of one sentence")
N = 5
PERMS = np.array(list(permutations(range(N))))


def view(rel, settled, x):
    """Everything that can be said about the world from x: the smallest of all its descriptions that start at x."""
    p = PERMS[PERMS[:, 0] == x]
    pictures = np.concatenate([rel[p[:, :, None], p[:, None, :]].reshape(len(p), -1), settled[p]], axis=1)
    return min(map(tuple, pictures))


def moves(rel, settled):
    """All ways to exchange things that keep the relation and what is settled."""
    keep = (rel[PERMS[:, :, None], PERMS[:, None, :]] == rel).all((1, 2)) & (settled[PERMS] == settled).all(1)
    return PERMS[keep]


agree, joined, apart = True, 0, 0
for _ in range(150):
    rel = np.triu(rng.integers(0, 2, (N, N)), 1)
    rel = rel + rel.T
    settled = (rng.random(N) < .3).astype(int)
    views, M = [view(rel, settled, x) for x in range(N)], moves(rel, settled)
    for x, y in combinations(range(N), 2):
        by_move = bool((M[:, x] == y).any())
        agree &= by_move == (views[x] == views[y])
        joined += by_move
        apart += not by_move
check("In 150 small worlds: two things look the same exactly when a move joins them", agree and joined > 100 and apart > 100, f"{joined} pairs joined, {apart} not")


def latin(n):
    """A square with each symbol once in each row and column, drawn at random."""
    rows = []

    def fill(row, r):
        if len(row) == n:
            return row
        for s in rng.permutation(n):
            if s not in row and all(q[len(row)] != s for q in rows[:r]):
                out = fill(row + [int(s)], r)
                if out:
                    return out
        return None

    for r in range(n):
        rows.append(fill([], r))
    return np.array(rows)


def numbers(L):
    """Join cells that share a row, a column or a symbol. Count neighbours of one cell and of two cells."""
    n = len(L)
    cells = [(r, c, L[r, c]) for r in range(n) for c in range(n)]
    A = np.array([[int(a != b and any(p == q for p, q in zip(a, b))) for b in cells] for a in cells])
    A2 = A @ A
    off = ~np.eye(n * n, dtype=bool)
    return set(A.sum(0)), set(A2[(A == 1)]), set(A2[(A == 0) & off])


def small_squares(L):
    """For each cell: how many two by two squares through it use only two symbols."""
    n = len(L)
    return [sum(L[r, c] == L[r2, c2] and L[r, c2] == L[r2, c] for r2 in range(n) for c2 in range(n) if r2 != r and c2 != c) for r in range(n) for c in range(n)]


L = latin(7)
one, near, far = numbers(L)
squares = small_squares(L)
check("49 cells: every number about one cell or two cells is the same, and still three or four cells tell some of them apart",
      (one, near, far) == ({18}, {7}, {6}) and len(set(squares)) > 1,
      f"neighbours {one.pop()}, common {near.pop()} and {far.pop()}, but small squares from {min(squares)} to {max(squares)}")
check("A regular square passes that test too, so it is the lack of moves that shows",
      len(set(small_squares(np.add.outer(np.arange(7), np.arange(7)) % 7))) == 1)

print("--- 2. Clear pairs")


def clear_pairs(n):
    """Pairs of corners of a regular polygon that one question can tell apart for sure."""
    a = 2 * np.pi * np.arange(n) / n
    P = np.stack([np.cos(a), np.sin(a)], 1)
    out = []
    for p, q in permutations(range(n), 2):
        # a direction in which p is highest and q is lowest: test the edges of the cone at p, and its middle
        tests = [a[p] + s * np.pi / n for s in np.linspace(-1, 1, 9)]
        if any(np.ptp(h) > 0 and h[p] > h.max() - 1e-9 and h[q] < h.min() + 1e-9 for h in (P @ [np.cos(t), np.sin(t)] for t in tests)):
            out.append((p, q))
    return out


def kinds(n):
    turns = [[(s * k + t) % n for k in range(n)] for s in (1, -1) for t in range(n)]
    pairs = clear_pairs(n)
    return len(classes(range(n), lambda x, y: any(g[x] == y for g in turns))), len(classes(pairs, lambda p, q: any((g[p[0]], g[p[1]]) == q for g in turns)))


table = {n: kinds(n) for n in range(3, 10)}
check("Polygons: the corners are always alike, the clear pairs only if the number of corners is odd",
      all(v == (1, 1 if n % 2 else 2) for n, v in table.items()), ", ".join(f"{n}: {v[1]}" for n, v in table.items()))


def frame(d, k):
    q, r = np.linalg.qr(rng.normal(size=(d, k)) + 1j * rng.normal(size=(d, k)))
    return q * (np.diag(r) / abs(np.diag(r)))


def one_more(d, fixed, x, y):
    """A change that leaves the answers in `fixed` alone and takes x to y, both orthogonal to them."""
    z = np.vdot(y, x)
    x_ = x * (z.conj() / abs(z)) if abs(z) > 1e-12 else x
    w = x_ - y
    H = np.eye(d) - 2 * np.outer(w, w.conj()) / np.vdot(w, w).real
    return H, np.linalg.norm(H @ fixed - fixed) if fixed.shape[1] else 0.


d, k = 6, 4
X, Y = frame(d, k), frame(d, k)
G, kept = np.eye(d, dtype=complex), 0.
for i in range(k):
    H, e = one_more(d, Y[:, :i], G @ X[:, i], Y[:, i])
    G, kept = H @ G, max(kept, e)
hit = abs(np.einsum("ij,ij->j", Y.conj(), G @ X))
check("Quantum theory: any clear answers can be turned into any others, one at a time, the earlier ones staying",
      kept < 1e-12 and abs(hit - 1).max() < 1e-12 and np.allclose(G @ G.conj().T, np.eye(d)))
a, b = frame(2, 2), frame(2, 2)
over = lambda s, t: tuple(sorted(round(float(abs(np.vdot(u, v)) ** 2), 9) + 0. for u, v in zip(s, t)))
first = (a[:, 0], b[:, 0])
one_changed, both_changed = (a[:, 1], b[:, 0]), (a[:, 1], b[:, 1])
g, h = frame(2, 2), frame(2, 2)
turn = lambda s: (h @ s[1], g @ s[0])
check("Two things that can never be entangled: clear pairs of two kinds, and no change of the parts or exchange joins them",
      over(first, one_changed) == (0., 1.) and over(first, both_changed) == (0., 0.) and over(turn(first), turn(one_changed)) == (0., 1.))

print("--- 3. Three ways to be preferred")


def prefers(world, what, n=4):
    """Is some choice better placed than another with equally many alternatives, as far as `what` goes?"""
    apart, reach, odds = world
    every = [np.array(p) for p in permutations(range(n))]
    keep = {"told apart": lambda p: (apart[np.ix_(p, p)] == apart).all(), "reached": lambda p: (reach[np.ix_(p, p)] == reach).all(),
            "odds": lambda p: np.allclose(odds[p], odds)}[what]
    M = [p for p in every if keep(p)]
    for size in (1, 2):
        choices = [c for c in permutations(range(n), size) if all(apart[x, y] for x, y in combinations(c, 2))]
        if len(classes(choices, lambda c, e: any(tuple(p[list(c)]) == e for p in M))) > 1:
            return True
    return False


full = np.ones((4, 4), int)
square = np.array([[0 if i == j else 2 if (i - j) % 4 == 2 else 1 for j in range(4)] for i in range(4)])
stuck = np.eye(4, dtype=int)
stuck[0, 1] = stuck[1, 0] = 1
even, loaded = np.ones(4) / 4, np.array([.4, .2, .2, .2])
worlds = {"a fair die": (full, full, even), "the square": (square, full, even), "a die that can get stuck": (full, stuck, even), "a loaded die": (full, full, loaded)}
found = {name: [w for w in ("told apart", "reached", "odds") if prefers(world, w)] for name, world in worlds.items()}
for name, bad in found.items():
    print(f"         {name:26s} prefers by: {', '.join(bad) or 'nothing'}")
check("Each of the three can go wrong alone", list(found.values()) == [[], ["told apart"], ["reached"], ["odds"]])

print("--- 4. Too strict a reading")


def groupings(total, top=None):
    top = top or total
    if total == 0:
        yield ()
    for s in range(min(total, top), 0, -1):
        for rest in groupings(total - s, s):
            yield (s, *rest)


D = 6
ALL = np.array(list(permutations(range(D))))
fits = []
for sizes in groupings(D):
    seen = np.repeat(np.arange(len(sizes)), sizes)
    same = seen[:, None] == seen[None, :]
    M = ALL[(same[ALL[:, :, None], ALL[:, None, :]] == same).all((1, 2))]     # moves that must keep what is seen together
    fits.append((sizes, set(M[:, 0]) == set(range(D))))
even_only = all(ok == (len(set(sizes)) == 1) for sizes, ok in fits)
check("If moves had to respect how a viewpoint groups the alternatives, all groups would have equally many",
      even_only and sum(ok for _, ok in fits) == 4, f"{sum(ok for _, ok in fits)} of {len(fits)} ways to group {D} alternatives survive")
sizes = rng.permutation([1, 2, 3, 5, 8, 13])
seen = np.repeat(np.arange(6), sizes)
total = len(seen)


def price(p):
    """Openness of what is seen, plus the average openness of what is hidden: eta times area."""
    q = np.bincount(seen, p)
    return float(-(q * np.log(q)).sum()), float((q * np.log(sizes)).sum())


def answer(p, eps=1e-4):
    """First-order change of what is seen and of the area, for a small change of the odds."""
    b = rng.normal(size=total)
    b -= b @ p
    up, down = price(p * (1 + eps * b)), price(p * (1 - eps * b))
    return tuple((u - v) / (2 * eps) for u, v in zip(up, down))


alike = np.ones(total) / total
uneven = rng.dirichlet(np.ones(total))
got, not_got = [np.array([answer(p) for _ in range(12)]) for p in (alike, uneven)]     # twelve small changes each
check("With single alternatives alike the groups may differ. Then area answers, and pays exactly for what is seen",
      abs(got.sum(1)).max() < 1e-6 < .01 < abs(got[:, 1]).max(), f"for example seen {got[0, 0]:+.4f}, area {got[0, 1]:+.4f}")
check("With single alternatives not alike it does not pay", abs(not_got.sum(1)).max() > .01, f"largest difference {abs(not_got.sum(1)).max():.3f}")

print("--- 5. A settled fact is a ground")
B = frame(5, 5)
E = B @ np.diag([0., 0, 0, 1, 1]) @ B.conj().T
low, low2 = B[:, :3] @ frame(3, 2), B[:, :3] @ frame(3, 2)
G = np.eye(5, dtype=complex)
for i in range(2):
    H, _ = one_more(5, low2[:, :i], G @ low[:, i], low2[:, i])
    G = H @ G
check("With the energy settled, choices at the same energy are still alike, by changes that keep the energy",
      np.allclose(G @ E, E @ G) and np.allclose(abs(np.einsum("ij,ij->j", low2.conj(), G @ low)), 1))
commute = np.kron(E, np.eye(5)) - np.kron(np.eye(5), E.T)          # V -> E V - V E, written as a matrix
_, sv, vh = np.linalg.svd(commute)
keep_energy = [v.conj().reshape(5, 5) for v in vh[(sv < 1e-10)]]
check("Choices at different energies are not: nothing that keeps the energy leads from one to the other",
      len(keep_energy) == 3 ** 2 + 2 ** 2 and max(np.linalg.norm(B[:, 3:].conj().T @ V @ low[:, 0]) for V in keep_energy) < 1e-10
      and max(np.linalg.norm(B[:, :3].conj().T @ V @ low[:, 0]) for V in keep_energy) > .1, f"{len(keep_energy)} independent ones")

print("--- 6. At hand")
ring, stone = 12, 0
whole = [[(s * c + t) % ring for c in range(ring)] for s in (1, -1) for t in range(ring)]
whole = [g for g in whole if g[stone] == stone]
by_whole = classes(range(ring), lambda x, y: any(g[x] == y for g in whole))
near_by = lambda x, r=2: min(tuple(int((x + s * i) % ring == stone) for i in range(-r, r + 1)) for s in (1, -1))
by_hand = classes(range(ring), lambda x, y: near_by(x) == near_by(y))
check("A ring with one stone: moves of the whole world join hardly any cells, moves of neighbourhoods join all that do not touch the stone",
      len(by_whole) == 7 and len(by_hand) == 4 and max(map(len, by_hand)) == ring - 5, f"{len(by_whole)} kinds of cells against {len(by_hand)}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
