"""Suffix entropy audit for the controlled path. Python 3.10+, stdlib.

Sites are numbered from 1. A controller can alter sites 1,...,K after a
fresh hidden ticket. Probabilities, stationarity and TV are rational.
Irrational comparisons involving sqrt and log use math.fsum and absolute
tolerance 1e-10. These are finite checks, not interval proofs.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import fsum, log, prod, sqrt

from boundary_order import adaptive, shell, tickets


TOL = 1e-10


def levels(h):
    return tuple(b-a for a, b in zip(h, h[1:]))


def suffix(p, b):
    out = Counter()
    for x, mass in p.items():
        out[x[b-1:]] += mass
    return out


def match(x, i, parity):
    """Group disjoint splitting transpositions by the lower first level."""
    a, b = x[i-1:i+1]
    step = 1 if a % 2 == parity else -1
    if 0 <= a+step <= 3 and 0 <= b-step <= 3:
        return x[:i-1]+(a+step, b-step)+x[i+1:]
    return x


def exchange(x, i):
    return x[:i-1]+(x[i], x[i-1])+x[i+1:]


def push(p, op):
    out = Counter()
    for x, mass in p.items():
        y = op(x)
        assert op(y) == x
        out[y] += mass
    return out


def clock(p, n):
    """Compare the two-matching mixture to every original ticket row."""
    scale = 1+9*(n-1)
    after = Counter()
    for x, mass in p.items():
        counts = Counter({x: 1+7*(n-1)})
        for i, bit in product(range(1, n), range(2)):
            counts[match(x, i, bit)] += 1
        assert counts == {levels(h): c for h, c in tickets(x).items()}
        for y, c in counts.items():
            after[y] += mass*c/scale
    assert sum(after.values()) == 1
    return after


def entropy(p):
    return -fsum(float(a)*log(a) for a in p.values() if a)


def root2(p, q):
    return fsum((sqrt(p[x])-sqrt(q[x]))**2 for x in p.keys() | q.keys())


def edge_bounds(p, i):
    """I counts each undirected split once, not once per orientation."""
    I = excess = 0.0
    for bit in range(2):
        q = push(p, lambda x: match(x, i, bit))
        midpoint = Counter({x: (p[x]+q[x])/2 for x in p.keys() | q.keys()})
        delta = 2*(entropy(midpoint)-entropy(p))
        term = root2(p, q)/2
        assert term <= delta+TOL
        I += term
        excess += delta

    # Reversing each finite chain of splittings is the whole-cell swap.
    # Enumerate the chain edges used by each path for Cauchy-Schwarz.
    other = push(p, lambda x: exchange(x, i))
    tv = sum(abs(p[x]-other[x]) for x in p.keys() | other.keys())/2
    distance = root2(p, other)
    assert float(tv)**2 <= distance+TOL and distance <= 8*I+TOL
    assert float(tv) <= 2*sqrt(2*I)+TOL
    return I, excess


def reverse_paths():
    # A path of length L contributes coefficient L to each traversed
    # edge. Summing over BOTH directions gives maximal load 8.
    worst = 0
    for total in range(7):
        chain = [i for i in range(4) if 0 <= total-i <= 3]
        load = Counter()
        for a in chain:
            b = total-a
            for j in range(min(a, b), max(a, b)):
                load[j] += abs(a-b)
        worst = max(worst, max(load.values(), default=0))
    assert worst == 8


def audit(p, n, k):
    after = clock(p, n)
    assert suffix(after, k+1) == suffix(p, k+1)
    # The clock has at least one idle partner for each matching. Pair
    # every internal matching in the entropy comparison simultaneously.
    assert 1+7*(n-1) >= 2*(n-1)
    cost = (entropy(after)-entropy(p))*(1+9*(n-1))/9
    previous = first = None
    tested = 0
    for b in range(1, n+1):
        pb = suffix(p, b)
        components = [edge_bounds(pb, i) for i in range(1, n-b+1)]
        J = fsum(c[0] for c in components)
        gain = fsum(c[1] for c in components)
        assert J <= gain+TOL
        tested += len(components)
        if b == 1:
            assert gain <= 9*cost+TOL
        if b > 1:
            assert J+prev_edge <= previous+TOL
        if b > k:
            assert suffix(after, b) == pb
            loss = 0.0
            for bit in range(2):
                # Only the first level of this suffix changes; the rest
                # has the very same law before and after a crossing gate.
                parent = suffix(p, b-1)
                moved = push(parent, lambda x: match(x, 1, bit))
                out = suffix(moved, 2)
                assert suffix(out, 2) == suffix(pb, 2)
                h = entropy(pb)-entropy(out)
                assert abs(h) <= log(4)+TOL
                assert abs(h) <= 4*sqrt(root2(pb, out))+TOL
                assert root2(pb, out) <= root2(parent, moved)+TOL
                loss += h
            assert gain <= loss+TOL and loss <= 2*log(4)+TOL
            assert loss <= 8*sqrt(prev_edge)+TOL
            assert J**2 <= 64*(previous-J)+TOL
            assert J <= 128/(b-k)+TOL
            if b == k+1:
                first = J
        previous = J
        prev_edge = components[0][0] if components else 0
    return cost, first, tested


def tilted(n, rates):
    """a_i=1 at K and beyond. Refill prefix by its own conditional law."""
    k = len(rates)+1
    rows = Counter()
    for h in shell(n):
        x = levels(h)
        rows[x] = prod((a**i for a, i in zip(rates, x)), start=F(1))
    z = sum(rows.values())
    p = Counter({x: a/z for x, a in rows.items()})
    after = clock(p, n)
    # Reissue using ONLY the prefix sum, which is unchanged by the refill.
    budget, norms = Counter(), Counter()
    for x, a in after.items():
        budget[x[k:]] += a
    for prefix in product(range(4), repeat=k):
        norms[sum(prefix)] += prod((a**i for a, i in zip(rates, prefix)), start=F(1))
    assert all(p[x] == budget[x[k:]]*a/norms[sum(x[:k])] for x, a in rows.items())
    return p


def check():
    reverse_paths()
    tested = cases = 0
    for n in range(3, 7):
        for rates in ((), (F(3, 2),), (F(2, 3),), (F(2, 3), F(5, 2))):
            k = len(rates)+1
            if k >= n:
                continue
            cost, first, edges = audit(tilted(n, rates), n, k)
            assert abs(first) < TOL
            assert cost > TOL if rates else abs(cost) < TOL
            tested += edges
            cases += 1
    for n in (4, 5):
        p = Counter({levels(h): mass for h, mass in adaptive(n, verbose=False).items()})
        cost, first, edges = audit(p, n, 2)
        assert cost > 0 and first > TOL
        tested += edges
        cases += 1
        print(f"Adaptive n={n}: Phi={cost:.9g}, J_3={first:.9g}")
    print(f"{cases} stationary laws, {tested} suffix-edge checks. "
          "Whole-level swap path load 8.")


if __name__ == "__main__":
    check()
