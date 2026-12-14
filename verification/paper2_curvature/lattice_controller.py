"""One bounded numerical control on open boxes. Python 3.10+, stdlib.

Post-control sampling. Each tick hides a uniform draw among idle and nine
adjacent-splitting tickets per edge. After seeing the two resulting corner
levels, put as much of their sum as possible at site 0 with probability
3/4, at site 1 otherwise. The choice is independent of the hidden ticket.
The power iteration uses an equivalent stationary equation with less
holding. All reported residuals use the original clock. NumPy is optional.
"""

from collections import Counter
from itertools import product
from math import fsum, log, prod, sqrt

try:
    import numpy as np
except ImportError:
    np = None


def box(shape):
    sites = list(product(*(range(d) for d in shape)))

    def distance(x, y):
        return sum(abs(a-b) for a, b in zip(x, y))

    edges = [(i, j) for j, y in enumerate(sites) for i, x in enumerate(sites[:j])
             if distance(x, y) == 1]
    assert (0, 1) in edges
    return edges, [min(distance(x, a) for a in sites[:2]) for x in sites]


def moves(x, edges):
    # One orientation of each unordered splitting pair. Its reverse has
    # the same weight under the hidden ticket. All unmatched tickets hold.
    for i, j in edges:
        if x[i] < 3 and x[j] > 0:
            y = list(x)
            y[i] += 1
            y[j] -= 1
            yield tuple(y)


def hidden(p, changes, ticks):
    q = list(p)
    for i, j in changes:
        transfer = (p[i]-p[j])/ticks
        q[i] -= transfer
        q[j] += transfer
    return q


def pile(p, targets):
    q = [0.]*len(p)
    for mass, (hi, lo) in zip(p, targets):
        q[hi] += .75*mass
        q[lo] += .25*mass
    return q


def distance(p, q):
    return fsum(abs(a-b) for a, b in zip(p, q))


def solve(uniform, changes, targets, m):
    # Replace 1+9m by 1+2m, still larger than every outgoing degree.
    # On the image of the idempotent controller C, PTC-P scales linearly
    # with the weight of an active ticket since PC=P.
    ticks = 1+2*m
    p = pile(uniform, targets)
    if np is None:
        def step(v):
            return pile(hidden(v, changes, ticks), targets)
    else:
        p = np.array(p)
        left, right = np.array(changes).T
        hi, lo = np.array(targets).T

        def step(v):
            d = (v[left]-v[right])/ticks
            q = v + np.bincount(right, d, len(v)) - np.bincount(left, d, len(v))
            return .75*np.bincount(hi, q, len(v)) + .25*np.bincount(lo, q, len(v))

    for count in range(1, 30001):
        q = step(p)
        if count % 32 == 0 and distance(p, q) < 2e-14:
            return [float(x) for x in q], count
        p = q
    raise RuntimeError("Iteration did not converge")


def marginal(words, p, sites):
    out = Counter()
    for x, mass in zip(words, p):
        out[tuple(x[i] for i in sites)] += mass
    return out


def exterior(words, p, q, edges, depths):
    # J(s) uses the marginal on sites at graph distance >=s. The support
    # includes all shell projections, even those of zero probability.
    result = []
    for s in range(max(depths)+1):
        sites = [i for i, d in enumerate(depths) if d >= s]
        ids = {k: i for i, k in enumerate(sites)}
        sub = [(ids[i], ids[j]) for i, j in edges if i in ids and j in ids]
        law = marginal(words, p, sites)
        J = fsum((sqrt(mass)-sqrt(law[y]))**2
                 for x, mass in law.items() for y in moves(x, sub))
        if s:
            after = marginal(words, q, sites)
            assert fsum(abs(law[x]-after[x]) for x in law) < 1e-11
            cut = sum((i in ids) != (j in ids) for i, j in edges)
            assert J*J <= 64*cut*(result[-1]-J)+1e-10
        result.append(J)
    return result


def audit(shape):
    n = prod(shape)
    edges, depths = box(shape)
    ticks = 1+9*len(edges)
    words = [x for x in product(range(4), repeat=n) if sum(x) == n]
    ids = {x: i for i, x in enumerate(words)}
    changes = [(i, ids[y]) for i, x in enumerate(words) for y in moves(x, edges)]
    targets = []
    for x in words:
        s = x[0]+x[1]
        high, low = min(3, s), max(0, s-3)
        targets.append((ids[(high, low, *x[2:])], ids[(low, high, *x[2:])]))

    u = [1/len(words)]*len(words)
    assert hidden(u, changes, ticks) == u
    assert max(exterior(words, u, u, edges, depths)) < 1e-22
    p, steps = solve(u, changes, targets, len(edges))
    q = hidden(p, changes, ticks)
    residual = distance(p, pile(q, targets))
    assert residual < 1e-12 and min(p) >= 0 and abs(fsum(p)-1) < 1e-11
    means = [fsum(m*x[i] for x, m in zip(words, p)) for i in range(n)]
    assert abs(fsum(means)-n) < 1e-10 and means[0] > means[1]
    J = exterior(words, p, q, edges, depths)
    entropy = lambda v: -fsum(x*log(x) for x in v if x)
    assert 0 < J[0] <= ticks*(entropy(q)-entropy(p))+1e-10

    site = depths.index(max(depths))
    near = marginal(words, p, [site])
    base = marginal(words, u, [site])
    tv = .5*fsum(abs(near[x]-base[x]) for x in near)
    print(f"{shape}: {len(words)} words, {ticks} tickets, {steps} iterations, "
          f"L1 residual {residual:.3g}")
    print("  means:", " ".join(f"{x:.7f}" for x in means))
    print(f"  first farthest site {site}, TV from shell marginal {tv:.7g}")
    print("  J(0), J(1), ...:", " ".join(f"{x:.8g}" for x in J))


if __name__ == "__main__":
    for dims in [(8,), (2, 4), (2, 2, 2)]:
        audit(dims)
