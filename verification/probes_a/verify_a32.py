"""A32. Finite, deterministic tests. No Monte Carlo, no external packages."""
from fractions import Fraction as F
from itertools import product
from math import lcm

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def flat_tests():
    # Actual lamp traces, rather than queries about possible continuations.
    def lamp(bits):
        head = 0
        for n, fresh in enumerate(bits):
            yield bits[head-1] & fresh if head else 0
            head = head-1 if head else n+1

    for n in range(2, 13):
        meanings = {}
        for bits in product(range(2), repeat=n):
            key = tuple(lamp(bits))
            meanings.setdefault(key, set()).add(bits[0] ^ bits[1])
        assert meanings[(0,)*n] == {0, 1}
    # Cursor rank, in number of entries up to and including the current one.
    pos, visits = 0, []
    for t in range(1 << 16):
        if pos == 1:
            visits.append(t)
        pos = pos-1 if pos else t+1
    assert visits == [2**i - 3 for i in range(2, 17)]
    print("Flat lamp ambiguous through depth 12. Oldest visits", visits[:5], "...", visits[-1])


def deadline_tests():
    # 3 pending states. Any can immediately emit a correct answer and exit.
    # The mask specifies which still-pending transitions are also permitted.
    ranked = []
    for mask in range(512):
        adj = [[j for j in range(3) if mask & (1 << (3*i+j))] for i in range(3)]
        # Eliminate terminal pending states, computing longest waits backwards.
        rank = {}
        for _ in range(3):
            for x, ys in enumerate(adj):
                if all(y in rank for y in ys):
                    rank[x] = max([0] + [rank[y]+1 for y in ys])
        # Independent check by enumerating possible three-step delays.
        paths = [p for p in product(range(3), repeat=4)
                 if all(y in adj[x] for x, y in zip(p, p[1:]))]
        assert (len(rank) == 3) == (not paths)
        if not paths:
            assert all(rank[x] > rank[y] for x in range(3) for y in adj[x])
            ranked.append(max(rank.values()))
    assert len(ranked) == 25 and max(ranked) == 2
    # An exact post-cut decoder exists iff all fibres are homogeneous.
    solved = []
    for code in product((0, 1), repeat=4):
        if any(all(decoder[code[2*x+y]] == x ^ y for x,y in product(range(2), repeat=2))
               for decoder in product((0, 1), repeat=2)):
            solved.append(code)
    assert solved == [(0, 1, 1, 0), (1, 0, 0, 1)]
    print("Pending DAGs 25/512, longest wait 2. One-bit comparison codes 2/16.")


def transition_tests():
    # Both states possible starts. A shared binary input chooses a transition.
    # Each label encodes the pair of clicks in the two configurations.
    pointwise = balanced = total = 0
    for targets in product(range(2), repeat=4):
        for labels in product(range(4), repeat=4):
            delta = [(p >> 1) - (p & 1) for p in labels]
            total += 1
            pointwise += not any(delta)
            # Every simple cycle is a loop or a length-two return.
            ok = all(delta[i] == 0 for i,t in enumerate(targets) if i//2 == t)
            ok &= all(delta[i]+delta[j] == 0 for i in (0, 1) for j in (2, 3)
                      if targets[i] == 1 and targets[j] == 0)
            # On two states a cycle-balanced walk differs by at most one.
            # A bad loop or two-cycle violates that bound within four steps.
            frontier = {(0, 0), (1, 0)}
            bounded = True
            for _ in range(4):
                frontier = {(targets[2*x+a], s+delta[2*x+a]) for x,s in frontier for a in (0,1)}
                if any(abs(s) > 1 for _,s in frontier):
                    bounded = False
                    break
            assert ok == bounded
            balanced += ok
    assert pointwise == 256 < balanced < total == 4096
    print("Two-state labelled graphs:", pointwise, "pointwise equal,", balanced,
          "balanced,", total-balanced, "with drift.")


def panel(n):
    return [(a, b, n-a-b) for a in range(n+1) for b in range(n+1-a)]


def cycles():
    # Solve for possible whole-cycle counts from triples only, by
    # enumerating w(1), extending via (i-1,1,n-i) and (i,0,n-i).
    for n in range(2, 25):
        triples = panel(n)
        for length in range(1, 3*n+1):
            valid = []
            for unit in range(length+1):
                w = [0, unit]
                for i in range(2, n+1):
                    other = length-w[i-1]-w[1]
                    w.append(length-w[0]-other)
                if all(0 <= x <= length for x in w) and all(
                        sum(w[x] for x in t) == length for t in triples):
                    valid.append(w)
            assert valid == ([] if length % n else [[i*(length//n) for i in range(n+1)]])
        # Tight construction. Shared phase, contiguous intervals of widths a,b,c.
        # Different locations for the same width give unequal instantaneous outputs.
        for a, b, c in triples:
            word = [int(t >= a) + int(t >= a+b) for t in range(n)]
            assert [word.count(i) for i in range(3)] == [a, b, c]
    print("Grids N=2..24, cycle lengths 1..3N: feasible exactly at multiples of N.")


def detector_controls():
    # Exact quartic counts for triples of squared levels, N=4.
    q = {t: [F(x*x, sum(y*y for y in t)) for x in t] for t in panel(4)}
    period = lcm(*(p.denominator for row in q.values() for p in row))
    assert period == 30
    assert all(sum(row) == 1 and all(bool(x) == bool(p) for x,p in zip(t,row))
               for t,row in q.items())
    assert all(q[(b,c,a)] == row[1:]+row[:1] and q[(b,a,c)] == [row[1],row[0],row[2]]
               for (a,b,c),row in q.items())
    def word(t):
        return [i for i,p in enumerate(q[t]) for _ in range(int(period*p))]
    left, right = word((2,2,0)), word((2,1,1))
    assert len(left) == len(right) == period
    assert (left.count(0), right.count(0)) == (15, 20)
    # Both binary outcomes remain possible at the level of the response table.
    assert {x == 0 for x in left} == {x == 0 for x in right} == {False, True}
    print("Quartic same-signal witness: 15 vs 20 clicks per 30. Balanced rates 1/2 vs 1/2.")


if __name__ == "__main__":
    flat_tests()
    deadline_tests()
    transition_tests()
    cycles()
    detector_controls()
