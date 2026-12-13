"""Reversible routing over a fixed odd ring. See routing.md.

The selector sees exact hop deadlines, inherited calls and equal call prices.
Volumes and lattice relations are diagnostics and certificates, never rewards.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb


def volume(k, r):
    """Integer points of the l1 ball, including its centre."""
    return sum(2**j * comb(k, j) * comb(r, j) for j in range(min(k, r) + 1))


@cache
def radius_floor(n, k):
    r = 0
    while volume(k, r) < n:
        r += 1
    return r


def reach(n, calls):
    """Cumulative BFS from any site, using parallel cyclic bit shifts."""
    full = (1 << n) - 1
    seen = 1
    yield seen
    while seen != full:
        old = seen
        for s in calls:
            seen |= (old << s) | (old >> (n-s)) | (old >> s) | (old << (n-s))
        seen &= full
        assert old != seen
        yield seen


def diameter(n, calls):
    return sum(1 for _ in reach(n, calls)) - 1


def candidates(n, calls):
    return [s for s in range(2, n//2+1) if s not in calls]


def best_single(n, calls):
    results = [(diameter(n, calls + (s,)), s) for s in candidates(n, calls)]
    best = min(results)[0]
    return best, [s for d, s in results if best == d]


def bundle_bound(n, k, d):
    """Upper bound on gain per command for every bundle of size >= 2."""
    bound = Fraction()
    for size in range(2, n//2-k+1):
        if Fraction(d-1, size) <= bound:
            break
        bound = max(bound, Fraction(d-radius_floor(n, k+size), size))
    return bound


def relation_length(n, calls):
    """Reduce the first coordinate modulo n, enumerate the remaining ones."""
    upper = 2 * radius_floor(n+1, len(calls))  # pigeonhole
    best = n
    for rest in product(range(-upper, upper+1), repeat=len(calls)-1):
        if any(rest):
            x = sum(a*s for a, s in zip(rest, calls[1:])) % n
            best = min(best, min(x, n-x) + sum(map(abs, rest)))
    assert best <= upper
    return best


def check_lattice(n, calls, d):
    k = len(calls)
    sizes = [b.bit_count() for b in reach(n, calls)]
    s = relation_length(n, calls)
    assert len(sizes) == d+1 and s * volume(k-1, d) >= n
    for i, size in enumerate(sizes):
        assert size <= volume(k, i)
        assert (size == volume(k, i)) == (2*i < s)
    return s


def check_extension(n, calls, d):
    """Construct one new shift by rounding the relation vectors in the proof."""
    k = len(calls)
    zero = (0,)*k
    words = {0: zero}
    queue = [0]
    for x in queue:
        for i, s in enumerate(calls):
            for sign in (-1, 1):
                y = (x + sign*s) % n
                if y not in words:
                    v = list(words[x])
                    v[i] += sign
                    words[y] = tuple(v)
                    queue.append(y)
    assert len(words) == n and max(sum(map(abs, v)) for v in words.values()) == d
    relations = []
    for i, s in enumerate(calls):
        b = words[(d+1)*s % n]
        row = [(d+1)*(i == j) - a for j, a in enumerate(b)]
        assert sum(a*c for a, c in zip(row, calls)) % n == 0
        assert 2*row[i] > sum(map(abs, row))
        relations.append(row)
    def construct(m):
        real = [sum(Fraction(a, m**j) for j, a in enumerate(col, 1))
                for col in zip(*relations)]
        step = [round(a) for a in real]
        t = sum(a*s for a, s in zip(step, calls)) % n
        scale = m**k
        error = [(a-b)*scale for a, b in zip(step, real)]
        assert all(a.denominator == 1 for a in error)
        assert (scale*t - sum(a*s for a, s in zip(error, calls))) % n == 0
        length = scale + sum(map(abs, error))
        assert 2*length <= (2+k)*scale
        after = diameter(n, calls+(t,))
        assert 2*m*after <= (2+k)*(scale//2)*m + k*(2*d+1)
        return after, length

    for m in range(2, 10):
        construct(m)
    # Use the constructive branch of the deadline bound where applicable.
    count = 0
    for h in range(1, d):
        m = (k*(2*d+1)+h-1)//h
        if (2+k)*(m**k//2) <= h:
            after, length = construct(m)
            assert after <= h and length*volume(k, h) >= n
            count += 1
    return count


def sweep(n):
    states = [(1,)]
    transitions = []
    for k in range(1, 4):
        next_states = []
        data = Counter()
        lengths = Counter()
        for calls in states:
            d = diameter(n, calls)
            lengths[check_lattice(n, calls, d)] += 1
            if k < 3 or n == 1009:
                check_extension(n, calls, d)
            after, choices = best_single(n, calls)
            multi = bundle_bound(n, k, d)
            # A tie at n=625, k=3 concerns only the bound at the stopping test.
            assert d-after > multi or (n == 625 and k == 3 and d-after == multi == 2)
            data[d, after] += 1
            next_states.extend(calls+(s,) for s in choices)
        print(f"n={n} k={k}   histories by (D, best next D) {dict(data)}  "
              f"shortest relations {dict(sorted(lengths.items()))}")
        transitions.append(data)
        states = next_states
    return transitions


def check_prices():
    assert sweep(1009) == [{(504, 22): 1}, {(22, 10): 2}, {(10, 7): 10}]
    assert sweep(625) == [{(312, 18): 1}, {(18, 8): 4, (18, 9): 10},
                          {(8, 6): 4, (9, 6): 435}]
    for s, d in ((29, 8), (43, 9)):
        assert diameter(625, (1, s)) == 18
        assert best_single(625, (1, s))[0] == d


def check_hard_deadlines():
    # Independent comparison from the ring, with two new calls allowed at once.
    for n, best, ties in ((625, 8, 34), (1009, 10, 1302)):
        times = Counter(diameter(n, (1, s, t))
                        for s, t in combinations(candidates(n, (1,)), 2))
        assert min(times) == best and times[best] == ties
        print(f"n={n}   all {sum(times.values())} two-addition repairs: "
              f"minimum D={best} on {ties} pairs.")
    assert diameter(1009, (1, 2)) == 252
    assert diameter(1009, (1, 320)) == 22
    assert diameter(1009, (1, 320, 2)) == 17
    assert relation_length(1009, (1, 320, 2)) == 3
    # A larger two-call example exercises the thin extension construction.
    assert diameter(31501, (1, 251)) == 125
    tests = check_extension(31501, (1, 251), 125)
    assert tests > 0
    print(f"Thin third call constructed within {tests} tighter deadlines on 31501 sites.")


def check_bundles():
    # At small sizes, directly check the universal multi-command bound.
    count = 0
    for n in range(5, 20, 2):
        shifts = candidates(n, (1,))
        for k in range(1, n//2):
            for old in combinations(shifts, k-1):
                calls = (1,) + old
                d = diameter(n, calls)
                upper = bundle_bound(n, k, d)
                for size in range(2, n//2-k+1):
                    for extra in combinations(candidates(n, calls), size):
                        assert d-diameter(n, calls+extra) <= size*upper
                        count += 1
    print(f"Multi-command efficiency bound checked directly on {count} offers.")


def check_order_control():
    n = 625
    f = [(6*x+2) % n for x in range(n)]
    back = [0]*n
    for x, y in enumerate(f):
        back[y] = x
    assert len(set(f)) == n and f[1] != f[0]+1
    neighbors = [{(x-1) % n, (x+1) % n, f[x], back[x]} for x in range(n)]
    assert all(len(row) == 4 and x not in row for x, row in enumerate(neighbors))
    worst = 0
    for x in range(n):
        frontier = seen = {x}
        depth = 0
        while len(seen) < n:
            frontier = {z for y in frontier for z in neighbors[y]} - seen
            assert frontier
            seen = seen | frontier
            depth += 1
        worst = max(worst, depth)
    assert worst == 8 < best_single(n, (1,))[0] == 18
    print("625 stations, four neighbors: order-sensitive diameter 8, commuting optimum 18.")


def adjacency(n, edges):
    rows = [0]*n
    for x, y in edges:
        rows[x] |= 1 << y
        rows[y] |= 1 << x
    return rows


def lost_sets(n, q):
    for count in range(q+1):
        for subset in combinations(range(n), count):
            yield sum(1 << i for i in subset)


def component(rows, live, u):
    found = pending = 1 << u
    while pending:
        bit = pending & -pending
        pending ^= bit
        add = rows[bit.bit_length()-1] & live & ~found
        found |= add
        pending |= add
    return found


def guaranteed(n, edges, q):
    rows = adjacency(n, edges)
    full = (1 << n)-1
    answer = [full ^ (1 << u) for u in range(n)]
    for lost in lost_sets(n, q):
        live = full ^ lost
        for u in range(n):
            if (live >> u) & 1:
                connected = component(rows, live, u)
                held = connected
                for v in range(n):
                    if (connected >> v) & 1:
                        held |= rows[v]  # direct copies made before losses
                answer[u] &= held
    return sum(row << (u*n) for u, row in enumerate(answer))


def product_edges(m, q, square=False):
    # C_m times the q-clique, or C_m times C_q.
    edges = set()
    for i, j in product(range(m), range(q)):
        u = q*i+j
        edges.add(tuple(sorted((u, q*((i+1) % m)+j))))
        for r in ([(j+1) % q] if square else range(j+1, q)):
            edges.add(tuple(sorted((u, q*i+r))))
    return edges


def check_losses():
    # Every outage, even at equal population and cost for the two q=3 shapes.
    for m, width, square in ((4, 2, False), (12, 3, False), (6, 6, True), (4, 5, False)):
        n = m*width
        q = 3 if square else width
        graph = product_edges(m, width, square)
        rows = adjacency(n, graph)
        assert all(row.bit_count() == q+1 for row in rows)
        full = (1 << n)-1
        for lost in lost_sets(n, q):
            live = full ^ lost
            assert component(rows, live, (live & -live).bit_length()-1) == live
            assert all(mask & live for mask in rows)
        print(f"{n} stations, {q} failures, reserve {2*len(graph)}, "
              f"diameter {m//2 + (width//2 if square else 1)}.")
    # Explicit prime single-edge comparisons, including links outside the target.
    n = 8
    at = set()
    for edge in sorted(product_edges(4, 2)):
        before = guaranteed(n, at, 2)
        delta = guaranteed(n, at | {edge}, 2) & ~before
        assert delta.bit_count() >= 2
        for rival in set(combinations(range(n), 2)) - at - {edge}:
            assert delta & ~guaranteed(n, at | {rival}, 2)
        at.add(edge)
    assert guaranteed(n, at, 2).bit_count() == n*(n-1)


if __name__ == "__main__":
    check_losses()
    check_order_control()
    check_bundles()
    check_prices()
    check_hard_deadlines()
