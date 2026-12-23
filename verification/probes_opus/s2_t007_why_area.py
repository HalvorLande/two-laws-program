"""Sprint 2, turn 7. Why the price of a cut follows its area (C1), and where the rule of the smallest cut (C2) comes from.

Contact   what does not touch shares nothing, except through what lies between:
          S(A) + S(B) = S(A or B) + S(A and B)  if no part of A outside B touches a part of B outside A
W         the whole is settled: S(A) = S(everything else), S(whole) = 0

1  Contact + W give S(A) = sum over the links that are cut, exactly
2  Real quantum states: where it holds, where it does not
3  No cap on all states
4  C2: what is still shared when everything in between is settled
5  Matter in between, islands
6  What settling does not give

    python -B -X utf8 -W error s2_t007_why_area.py
"""
import itertools
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 1
RNG = np.random.default_rng(SEED)
PASS = []


def check(name, ok, note=""):
    PASS.append(bool(ok))
    print(("  ok   " if ok else "  FAIL ") + name + (f"   [{note}]" if note else ""))


# ================================================================ 1
print("1. Contact and a settled whole")
PRIME = 2_147_483_629


def rank_mod(rows, n):
    """Rank over a large prime field of sparse integer rows {column: value}; exact, no rounding."""
    pivots, rank = {}, 0
    for row in rows:
        row = {k: v % PRIME for k, v in row.items() if v % PRIME}
        while row:
            k = min(row)
            if k not in pivots:
                inv = pow(row[k], -1, PRIME)
                pivots[k] = {j: v * inv % PRIME for j, v in row.items()}
                rank += 1
                break
            f = row[k]
            for j, v in pivots[k].items():
                w = (row.get(j, 0) - f * v) % PRIME
                if w:
                    row[j] = w
                else:
                    row.pop(j, None)
    return rank


def grid(*shape):
    places = list(itertools.product(*map(range, shape)))
    links = [(i, j) for i, j in itertools.combinations(range(len(places)), 2)
             if sum(abs(a - b) for a, b in zip(places[i], places[j])) == 1]
    return len(places), links


def freedom(n, links, contact=True, settled=True):
    """Dimension of the space of all S on the sets of places that satisfy the premises."""
    touch = [0] * n
    for i, j in links:
        touch[i] |= 1 << j
        touch[j] |= 1 << i
    rows = [{0: 1}]
    if contact:                                  # adding one place on each side is enough to give all other cases
        for x, y in itertools.combinations(range(n), 2):
            if not touch[x] >> y & 1:
                for c in range(1 << n):
                    if not c >> x & 1 and not c >> y & 1:
                        rows.append({c | 1 << x: 1, c | 1 << y: 1, c | 1 << x | 1 << y: -1, c: -1})
    if settled:
        full = (1 << n) - 1
        rows += [{a: 1, full ^ a: -1} for a in range(1 << (n - 1))]
    return (1 << n) - rank_mod(rows, n)


worlds = {"line of 6": grid(6), "grid 2x3": grid(2, 3), "grid 3x3": grid(3, 3), "cube": grid(2, 2, 2),
          "ring of 7": (7, [(i, (i + 1) % 7) for i in range(7)]),
          "star": (6, [(0, i) for i in range(1, 6)])}
got = {k: (freedom(n, e), len(e)) for k, (n, e) in worlds.items()}
check("with both premises S has exactly one free number per link", all(a == b for a, b in got.values()),
      ", ".join(f"{k}: {a}" for k, (a, _) in got.items()))


def cut_function(n, links, price):
    s = np.zeros(1 << n)
    for (i, j), p in zip(links, price):
        s += [p * ((a >> i ^ a >> j) & 1) for a in range(1 << n)]
    return s


def contact_gap(n, links, s):
    """Largest violation of contact, over all pairs of sets."""
    touch = np.zeros((n, n), bool)
    for i, j in links:
        touch[i, j] = touch[j, i] = True
    worst = 0
    for a in range(1 << n):
        for b in range(a):
            left, right = [[i for i in range(n) if m >> i & 1] for m in (a & ~b, b & ~a)]
            if left and right and not touch[np.ix_(left, right)].any():
                worst = max(worst, abs(s[a] + s[b] - s[a | b] - s[a & b]))
    return worst


ok = True
for n, links in (worlds["grid 2x3"], worlds["cube"], worlds["star"]):
    s = cut_function(n, links, RNG.random(len(links)))
    ok &= contact_gap(n, links, s) < 1e-12 and np.allclose(s, s[::-1])
check("and 'sum over the links that are cut' satisfies both, with any price per link. So it is the only solution", ok)
n, links = worlds["grid 2x3"]
check("without W a price per place is added: a volume term", freedom(n, links, settled=False) == n + len(links),
      f"{n + len(links)} free numbers")
check("without contact nearly everything is allowed", freedom(n, links, contact=False) == 2 ** (n - 1) - 1,
      f"{2 ** (n - 1) - 1} free numbers")
tri = {"triangle": (3, 3), "four places that all touch": (4, 6)}
extra = {k: freedom(m, list(itertools.combinations(range(m), 2))) - e for k, (m, e) in tri.items()}
check("where many places touch at one point, a term for the point can come in addition", list(extra.values()) == [0, 1],
      str(extra))

# ================================================================ 2
print("2. Real quantum states")


def entropy(p):
    p = p[p > 1e-15]
    return float(-(p * np.log(p)).sum())


def all_entropies(psi, dims):
    n = len(dims)
    s = np.zeros(1 << n)
    for a in range(1, 1 << n):
        inside = [i for i in range(n) if a >> i & 1]
        out = [i for i in range(n) if not a >> i & 1]
        m = psi.transpose(inside + out).reshape(int(np.prod([dims[i] for i in inside])), -1)
        s[a] = entropy(np.linalg.svd(m, compute_uv=False) ** 2)
    return s


def random_state(d):
    v = RNG.normal(size=d) + 1j * RNG.normal(size=d)
    return v / np.linalg.norm(v)


def random_unitary(d):
    q, r = np.linalg.qr(RNG.normal(size=(d, d)) + 1j * RNG.normal(size=(d, d)))
    return q * (np.diag(r) / abs(np.diag(r)))


def link_error(n, links, s):
    """Distance from: half of what the two neighbours share, summed over the links that are cut."""
    price = [(s[1 << i] + s[1 << j] - s[1 << i | 1 << j]) / 2 for i, j in links]
    return np.abs(s - cut_function(n, links, price)).max()


n, links = 5, [(i, (i + 1) % 5) for i in range(5)]
psi = np.ones(1)
for _ in links:
    psi = np.multiply.outer(psi, random_state(4).reshape(2, 2))
psi = psi[0]                                    # axes: link 0 (at place 0, at place 1), link 1 (at 1, at 2), ...
psi = psi.transpose([9, 0, 1, 2, 3, 4, 5, 6, 7, 8]).reshape([4] * 5)
for i in range(5):                              # each place hides its two ends behind a change of its own
    psi = np.moveaxis(np.tensordot(random_unitary(4), psi, (1, i)), 0, i)
s = all_entropies(psi, [4] * 5)
check("a ring where each neighbour pair shares its own pair: contact holds, and so does the sum",
      contact_gap(5, links, s) < 1e-10 and link_error(5, links, s) < 1e-10 and s.max() > .1, f"{link_error(5, links, s):.0e}")
r = all_entropies(random_state(4 ** 5).reshape([4] * 5), [4] * 5)
check("a state chosen at random: neither holds", contact_gap(5, links, r) > .5 and link_error(5, links, r) > .5,
      f"contact fails by {contact_gap(5, links, r):.1f}, the sum by {link_error(5, links, r):.1f}")

X, Z = np.array([[0, 1.], [1, 0]]), np.diag([1., -1])


def ising(n, g):
    h = np.zeros((2 ** n, 2 ** n))
    site = lambda op, i: np.kron(np.kron(np.eye(2 ** i), op), np.eye(2 ** (n - i - 1)))
    for i in range(n):
        h -= site(Z, i) @ site(Z, (i + 1) % n) + g * site(X, i) + .3 * site(Z, i) * .5
    return np.linalg.eigh(h)[1]


n, links = 8, [(i, (i + 1) % 8) for i in range(8)]
res = {}
for g in (24., 6., 1.5):
    vec = ising(8, g)
    s0 = all_entropies(vec[:, 0].reshape([2] * 8), [2] * 8)
    gap = max(abs(s0[1 << i | c] + s0[1 << j | c] - s0[1 << i | 1 << j | c] - s0[c])
              for i, j in itertools.combinations(range(8), 2) if (i - j) % 8 not in (1, 7)
              for c in range(256) if not c >> i & 1 and not c >> j & 1)
    res[g] = (gap / s0.max(), link_error(8, links, s0) / s0.max())
a, b = zip(*res.values())
check("lowest state of a spin chain: the smaller the breach of contact, the closer the sum",
      a[0] < a[1] < a[2] and b[0] < b[1] < b[2] and all(x <= 28 * y for x, y in zip(b, a)),
      "; ".join(f"g={g}: {x:.1%} -> {y:.1%}" for g, (x, y) in res.items()))
mid = all_entropies(vec[:, 128].reshape([2] * 8), [2] * 8)
block = [mid[(1 << k) - 1] for k in range(1, 5)]
check("a state in the middle of the spectrum: the same cut costs more the more lies behind it",
      block[3] > 2 * block[0], ", ".join(f"{b:.2f}" for b in block))
check("   there C2 fails: the whole ring encloses every block at price 0, but the block has entropy",
      mid[255] < 1e-9 and block[3] > 1)

# ================================================================ 3
print("3. No cap on all states")
rows = []
for k in (2, 3, 4, 5):
    d = 2 ** k
    total = np.zeros((d, d), complex)
    for _ in range(d):                          # each term: every place by itself, no entropy at all
        a = np.array([1.])
        b = np.array([1.])
        for _ in range(k):
            a, b = np.kron(a, random_state(2)), np.kron(b, random_state(2))
        total += np.outer(a, b)
    rows.append(entropy((lambda v: v / v.sum())(np.linalg.svd(total, compute_uv=False) ** 2)))
step = np.diff(rows)
check("sums of states without any entropy: the entropy grows with the number of places behind the cut",
      step.min() > .25, "k = 2..5: " + ", ".join(f"{r:.2f}" for r in rows))

# ================================================================ 4
print("4. What is still shared when everything in between is settled")


def settle(shape_links, places, ends, tensor):
    """Links are maximally shared pairs. Each place projects its ends on one state (its outcome).
    Returns the matrix left between the open ends on the side ('s') and outside ('o')."""
    letters = {}
    ops, subs = [], []
    for idx, (a, b, d) in enumerate(shape_links):
        letters[idx] = chr(97 + idx)
    for p in places:
        mine = [i for i, (a, b, d) in enumerate(shape_links) if p in (a, b)]
        ops.append(tensor([shape_links[i][2] for i in mine]))
        subs.append("".join(letters[i] for i in mine))
    left = "".join(letters[i] for i, (a, b, d) in enumerate(shape_links) if a == ends[0])
    right = "".join(letters[i] for i, (a, b, d) in enumerate(shape_links) if b == ends[1])
    m = np.einsum(",".join(subs) + "->" + left + right, *ops, optimize="greedy")
    return m.reshape(int(np.prod([shape_links[i][2] for i in range(len(shape_links)) if letters[i] in left])), -1)


def smallest_cut(shape_links, places, ends):
    best = np.inf
    for size in range(len(places) + 1):
        for inside in itertools.combinations(places, size):
            side = set(inside) | {ends[0]}
            best = min(best, sum(np.log(d) for a, b, d in shape_links if (a in side) != (b in side)))
    return best


def shared(m):
    p = np.linalg.svd(m, compute_uv=False) ** 2
    return entropy(p / p.sum())


def gaussian(dims):
    return RNG.normal(size=dims) + 1j * RNG.normal(size=dims)


def structured(dims):                           # far from random: few entries, small whole numbers
    t = RNG.integers(-1, 2, size=dims) * (RNG.random(dims) < .7)
    t[(0,) * len(dims)] = 1
    return t.astype(complex)


def random_net():
    """Places 0..5 on a 2x3 grid between the side and the outside, links of random size."""
    links = [("s", 0, 0), ("s", 3, 0), (0, 1, 0), (1, 2, 0), (3, 4, 0), (4, 5, 0), (0, 3, 0), (1, 4, 0), (2, 5, 0),
             (2, "o", 0), (5, "o", 0)]
    return [(a, b, int(RNG.integers(1, 5))) for a, b, _ in links]


worst, close = -np.inf, []
for _ in range(60):
    net = random_net()
    cut = smallest_cut(net, range(6), ("s", "o"))
    for kind in (gaussian, structured):
        m = settle(net, range(6), ("s", "o"), kind)
        if np.abs(m).max() > 0:
            worst = max(worst, shared(m) - cut)
            if kind is gaussian:
                close.append(cut - shared(m))
check("never more than the smallest cut, whatever the outcomes are", worst < 1e-9, f"largest excess {worst:.0e}")
check("   and close to it when the outcomes are drawn at random, also for small links", np.mean(close) < .65,
      f"missing on average {np.mean(close):.2f}")

own, thr, rest = [], [], []
for d in (2, 4, 8, 16):
    net = [("s", 0, d ** 2), (0, 1, d), (1, "o", d ** 2)]
    val = np.mean([shared(settle(net, (0, 1), ("s", "o"), gaussian)) for _ in range(5)])
    own.append(2 * np.log(d))
    thr.append(np.log(d))
    rest.append(np.log(d) - val)
check("a wide edge with a narrow throat behind it: for outcomes without coincidences the throat decides",
      all(0 <= x < .5 for x in rest) and rest[-1] < .15 * thr[-1],
      "missing: " + ", ".join(f"{x:.2f}" for x in rest) + f"; edge {own[-1]:.1f}, throat {thr[-1]:.1f}")
ends = [np.eye(d).ravel() / np.sqrt(d) for d in (4, 2, 4)]      # side-0, 0-1, 1-outside, as shared pairs
psi = np.multiply.outer(np.multiply.outer(ends[0], ends[1]), ends[2]).reshape(4, 4, 2, 2, 4, 4)
free = entropy(np.linalg.svd(psi.reshape(4, -1), compute_uv=False) ** 2)
psi = np.einsum("sabcdo,ab,cd->so", psi, gaussian((4, 2)), gaussian((2, 4)))
check("   before the places are settled the edge itself decides, not the throat",
      np.isclose(free, np.log(4)) and shared(psi) <= np.log(2) + 1e-9, f"{free:.2f} before, {shared(psi):.2f} after")


def ladder(n, d, k):
    """n copies side by side. In each, the edge link and the next link outward tie. Neighbours are joined by links of size k."""
    m = None
    for i in range(n):
        t = gaussian((d, d, k, k))              # edge, outward, left, right
        m = t if m is None else np.einsum("abij,cdjk->acbdik", m, t).reshape(m.shape[0] * d, m.shape[1] * d, k, k)
    return np.einsum("abii->ab", m)


miss = {k: [np.mean([n * np.log(4) - shared(ladder(n, 4, k)) for _ in range(6)]) for n in (1, 2, 3, 4)] for k in (1, 6)}
check("ties: without links sideways the missing amount grows with the number of copies, with them it does not",
      miss[1][3] > 3 * miss[1][0] and miss[6][3] < .5 * miss[1][3],
      "; ".join(f"sideways {k}: " + ", ".join(f"{x:.2f}" for x in v) for k, v in miss.items()))

store = 2 ** 5
loose, tight = gaussian((store, 2 ** 3)), gaussian((store, store, 2 ** 3))      # the store shares its contents with a partner
check("the slow warehouse (32 states behind a gate of 8): a settled store shares at most what the gate holds",
      shared(loose) <= np.log(8) + 1e-9 < np.log(store) - 1 and shared(tight.reshape(store, -1)) > np.log(8) + 1,
      f"settled {shared(loose):.2f}, not settled {shared(tight.reshape(store, -1)):.2f}, gate {np.log(8):.2f}")

# ================================================================ 5
print("5. Matter in between, islands")
gate, page = 16, []
for q in (1, 2, 4, 8, 16, 32, 64, 128):         # light outside (dimension q), shared with partners at one place
    val = np.mean([shared(gaussian((q, gate))) for _ in range(6)])
    page.append((np.log(q), val, min(np.log(q), np.log(gate))))
check("light outside whose partners sit at a settled place: first its own entropy, then the area around the island",
      all(-1e-9 <= m - v < .55 for _, v, m in page) and page[-1][1] < page[-1][0] - 1.5,
      ", ".join(f"{a:.1f}:{v:.1f}" for a, v, _ in page))
net_ok = []
for _ in range(12):
    d1, d2, k = (int(v) for v in RNG.integers(6, 14, size=3))
    lam = RNG.random(4) + .2
    lam /= np.linalg.norm(lam)                  # matter shared between place 0 and place 1
    t0, t1 = gaussian((d1, k, 4)), gaussian((k, d2, 4))
    m = np.einsum("akm,kbm,m->ab", t0, t1, lam)
    s_vis = entropy(lam ** 2)
    rule = min(np.log(d1), np.log(k) + s_vis, np.log(d2))
    top = min(np.log(d1), np.log(k) + np.log(4), np.log(d2))
    net_ok.append((shared(m) <= top + 1e-9, abs(shared(m) - rule)))
check("price of the links + entropy of the matter across the cut, smallest over all cuts, up to about one unit",
      all(a for a, _ in net_ok) and max(b for _, b in net_ok) < 1, f"largest difference {max(b for _, b in net_ok):.2f}")

# ================================================================ 6
print("6. What settling does not give")
lam = np.sqrt(np.r_[.97, np.full(31, .03 / 31)])
even = np.diag(1 / lam)                         # an outcome that is a coincidence: it undoes the weights
m = np.diag(lam) @ even
lucky = float((lam ** 2 * (np.diag(even) / np.diag(even).max()) ** 2).sum())
check("a lucky outcome can leave more shared than the entropy of the matter, though never more than its number of states",
      shared(m) > 10 * entropy(lam ** 2) and np.isclose(shared(m), np.log(32)) and lucky < .05,
      f"{entropy(lam ** 2):.2f} -> {shared(m):.2f}, chance {lucky:.2f}")

print(f"{sum(PASS)}/{len(PASS)} checks passed")
sys.exit(0 if all(PASS) else 1)
