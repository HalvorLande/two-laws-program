"""Prefix order for the nongradient path clock. Python 3.10+, stdlib.

One tick is a fresh environmental ticket, then any controller operation
preserving the total in the first K sites. H_i is the sum of the first i
levels. In a different realization of the SAME TRANSITION KERNEL one
directed attempt updates just H_i. The old individual swap tickets are
not monotone maps. Nothing here identifies histories of ticket labels.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import accumulate, product


def heights(x):
    return tuple(accumulate(x, initial=0))


def tickets(x):
    """Multiplicities for the original idle and nine tickets per edge."""
    counts = Counter({heights(x): 1})
    for i in range(1, len(x)):
        pair = x[i-1:i+1]
        for a, b in product(range(3), range(1, 4)):
            left, right = (a, b), (a+1, b-1)
            new = right if pair == left else left if pair == right else pair
            counts[heights(x[:i-1]+new+x[i+1:])] += 1
    return counts


def attempt(h, i, sign):
    a, b, c = h[i-1:i+2]
    if max(a, c-3) <= b+sign <= min(a+3, c):
        return h[:i]+(b+sign,)+h[i+1:]
    return h


def directed(h, frozen=0):
    # Both directions have one ticket each. Keep blocked tickets as holds.
    counts = Counter({h: 1+7*(len(h)-2)+2*frozen})
    for i in range(frozen+1, len(h)-1):
        for sign in (-1, 1):
            counts[attempt(h, i, sign)] += 1
    return counts


def check_local():
    # Every possible tied middle height translated to zero. Untied integer
    # heights cannot cross in a common one-sided update.
    triples = [(-a, 0, b) for a, b in product(range(4), repeat=2)]
    checks = 0
    for h, g in product(triples, repeat=2):
        if h[0] <= g[0] and h[2] <= g[2]:
            for s in (-1, 1):
                assert attempt(h, 1, s)[1] <= attempt(g, 1, s)[1]
                checks += 1
    # The original transposition for (0,1)<->(1,0) reverses this order.
    assert heights((0, 1))[1] < heights((1, 0))[1]
    for n in range(2, 7):
        for x in product(range(4), repeat=n):
            row = directed(heights(x))
            assert tickets(x) == row
            assert sum(row.values()) == 1+9*(n-1)
    print(f"Original and directed kernels agree for all 2..6-site words. "
          f"{checks} tied local updates ordered.")


def shell(n):
    return [heights(x) for x in product(range(4), repeat=n) if sum(x) == n]


def check_clamps(n, k):
    """Check the invariant bracket for both clamps and a free path.

    On i>=K-1 the lower and upper chains have frozen H_(K-1)=0 or
    3(K-1). On i>=K they share all directed attempts with the actual
    process. Separately, translating every height of a free copy by
    +/-3(K-1) brackets an initially identical controlled path forever.
    """
    d, width = k-1, 3*(k-1)
    assert n >= width
    states = shell(n)
    low = tuple(max(0, n-3*(n-i)) for i in range(n+1))
    high = tuple(min(3*i, n) for i in range(n+1))
    for h in states:
        assert all(a <= b <= c for a, b, c in zip(low, h, high))
        assert 0 <= h[d] <= width
    # A controller can replace its entire prefix with any compatible word.
    # All heights from K onward stay unchanged. The first d coordinates
    # always lie in [0,width], even for different prefixes.
    for h in states:
        for prefix in product(range(4), repeat=k):
            if sum(prefix) == h[k]:
                new = heights(prefix)+h[k+1:]
                assert new[k:] == h[k:] and 0 <= new[d] <= width

    for h, g in product(states, repeat=2):
        # Comparison to the uncontrolled reference, including translations.
        near = max(abs(a-b) for a, b in zip(h, g)) <= width
        low_ok = h[d] == 0 and all(a <= b for a, b in zip(h[d:], g[d:]))
        high_ok = g[d] == width and all(a <= b for a, b in zip(h[d:], g[d:]))
        if not (near or low_ok or high_ok):
            continue
        # For i<K the entire foreground is bounded by [0,width] anyway.
        for i in range(k, n):
            if h[i] != g[i] and abs(h[i]-g[i]) != width:
                continue
            for s in (-1, 1):
                a, b = attempt(h, i, s)[i], attempt(g, i, s)[i]
                assert not near or abs(a-b) <= width
                assert not (low_ok or high_ok) or a <= b
    print(f"n={n}, K={k}: clamps and free-copy distance checked "
          f"on {len(states)**2} ordered pairs.")


def stationary(states, rows):
    """Solve the integer balance equations with fraction-free elimination."""
    n = len(states)
    scale, = {sum(row.values()) for row in rows.values()}
    a = [[rows[x][y]-scale*(x == y) for x in states]+[0] for y in states[:-1]]
    a.append([1]*(n+1))
    last = 1
    for j in range(n-1):
        pivot = a[j][j]
        assert pivot
        for row in a[j+1:]:
            for l in range(j+1, n+1):
                row[l], rem = divmod(pivot*row[l]-row[j]*a[j][l], last)
                assert not rem
            row[j] = 0
        last = pivot
    p = [F(0)]*n
    for j in reversed(range(n)):
        p[j] = (F(a[j][-1])-sum(a[j][l]*p[l] for l in range(j+1, n)))/a[j][j]
    assert sum(p) == 1 and min(p) > 0
    law = dict(zip(states, p))
    for y in states:
        assert sum(law[x]*rows[x][y] for x in states) == scale*law[y]
    return law


def pile(h, mode):
    """After reading the first two levels put as much as possible on one side."""
    x1 = min(3, h[2]) if mode else max(0, h[2]-3)
    return (0, x1)+h[2:]


def adaptive(n, verbose=True):
    # At small prefix total favor emptying site 1, at large total favor
    # filling it. Otherwise keep the last mode. Reverse the favored mode
    # on one independent ticket out of four to allow both directions.
    words = shell(n)
    states = [(h, m) for h in words for m in (0, 1) if pile(h, m) == h]
    rows = {}
    for h, m in states:
        row = Counter()
        for after, weight in directed(h).items():
            favored = 0 if after[2] <= 1 else 1 if after[2] >= 4 else m
            for bit in (0, 1):
                row[pile(after, bit), bit] += weight*(3 if bit == favored else 1)
        rows[h, m] = row
    actual = Counter()
    for (h, _), p in stationary(states, rows).items():
        actual[h] += p

    def uniform(boundary):
        block = [h for h in words if h[1] == boundary]
        column = Counter()
        for h in block:
            column.update(directed(h, frozen=1))
        assert set(column) == set(block)
        assert all(column[h] == 1+9*(n-1) for h in block)
        return {h: F(1, len(block)) for h in block}

    low, high = uniform(0), uniform(3)
    for i in range(1, n+1):
        for t in range(n+1):
            a, b, c = [sum(p for h, p in law.items() if h[i] >= t)
                       for law in (low, actual, high)]
            assert a <= b <= c
        for boundary, shell_law in ((0, low), (3, high)):
            assert sum(p*h[i] for h, p in shell_law.items()) == (
                i+F((boundary-1)*(n-i), n-1))
        square = sum(p*(h[i]-i)**2 for h, p in actual.items())
        assert square <= F(9*(i-1)*(n-i), 2*(n-2))+5*F(n-i, n-1)**2

    # No mass flows across any edge outside the controlled prefix.
    # The attempted one-transfer current need not be a difference of levels.
    means = [sum(p*(h[i]-h[i-1]) for h, p in actual.items())
             for i in range(1, n+1)]
    assert means[1] != means[2]
    for i in range(2, n):
        assert sum(p*(attempt(h, i, 1)[i]+attempt(h, i, -1)[i]-2*h[i])
                   for h, p in actual.items()) == 0
    if verbose:
        print(f"Adaptive K=2, n={n}, {len(states)} states: every prefix tail "
              "bracketed, every exterior mean current zero.")
        print("  Level means (display only):", ", ".join(f"{float(a):.6f}" for a in means))
    return actual


if __name__ == "__main__":
    check_local()
    check_clamps(5, 2)
    check_clamps(6, 3)
    adaptive(5)
