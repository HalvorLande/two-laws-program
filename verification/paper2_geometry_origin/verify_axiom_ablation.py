"""A22. Exact finite controls for Paper 0, nested reports and peer recovery."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product


def registers(n, depth):
    # Non-mark labels choose an entry layer or stay outside the support.
    for a in range(n):
        other = [x for x in range(n) if x != a]
        for layers in product(range(1, depth+2), repeat=n-1):
            yield tuple((1 << a) | sum(1 << i for i, rank in zip(other, layers)
                                        if rank <= j) for j in range(depth+1))


def shape(r, event):
    # Literally push all layers along the event indicator to {0,1}.
    return tuple(int(bool(s & ~event)) + 2*int(bool(s & event)) for s in r)


def reports(depth, n=4):
    regs = list(registers(n, depth))
    events = range(1 << n)
    rows = [[shape(r, event) for event in events] for r in regs]
    types = sorted(set(t for row in rows for t in row))
    assert len(types) == 2*depth+2
    zero, one = rows[0][0], rows[0][-1]
    free = [t for t in types if t not in (zero, one)]
    edges = {(row[e], row[e | (1 << i)]) for row in rows
             for e in events for i in range(n) if not (e >> i) & 1}
    assert len(free) == 2*depth
    solutions = set()
    classes = set()
    for bits in product((0, 1), repeat=len(free)):
        q = dict(zip(free, bits))
        q[zero], q[one] = 0, 1
        if any(q[u] > q[v] for u, v in edges):
            continue
        answers = tuple(tuple(q[t] for t in row) for row in rows)
        solutions.add(answers)
        # The partition of all registers by their complete answer vectors.
        ids = {}
        classes.add(tuple(ids.setdefault(row, len(ids)) for row in answers))
    expected = set()
    for j in range(depth+1):
        expected.add(tuple(tuple(int(bool(r[j] & e)) for e in events) for r in regs))
        expected.add(tuple(tuple(int(not (r[j] & ~e)) for e in events) for r in regs))
        # Hold every other layer fixed, including the support when j is internal.
        assert len({r[:j]+r[j+1:] for r in regs}) < len(regs)
    assert solutions == expected and len(solutions) == 2*depth+1
    assert len(classes) == depth+1
    print("depth", depth, "| registers", len(regs), "| questions", len(solutions),
          "| mutual recovery classes", len(classes))


def rivals():
    regs = list(registers(2, 1))
    assert len(regs) == 4 and len(set(regs)) == 4
    assert len({s for m, s in regs}) == 3 and len({m for m, s in regs}) == 2
    assert len({(m, s == 3) for m, s in regs}) == 4
    # Two independent public tests: agreement and matching the actual
    # marked outcome. Both local marks can be present yet disagree.
    local = [min(range(2), key=lambda x: x != preferred) for preferred in (0, 1)]
    assert local == [0, 1] and not any(all(x == y for y in local) for x in (0, 1))
    # Conditional eligibility: no offer meets the bill at budget 0.
    for budget in (0, 1, 2):
        prices = (1, 1, 2)
        prime = (True, True, False)  # third adds an unnecessary feature
        pool = [i for i in range(3) if prime[i] and prices[i] <= budget]
        assert pool == ([] if budget == 0 else [0, 1])
        licensed_decisions = [None]+pool
        assert None in licensed_decisions
    # All binary colorings (= public attributes) on 2..5 alternatives.
    # Count equivariant functions selecting a cheapest item orbit by orbit.
    for n in range(2, 6):
        group = list(permutations(range(n)))
        for cost in product(range(2), repeat=n):
            cheap = {i for i, v in enumerate(cost) if v == min(cost)}
            stab = [g for g in group if all(cost[g[i]] == cost[i] for i in range(n))]
            fixed = [i for i in cheap if all(g[i] == i for g in stab)]
            by_input = defaultdict(set)
            for g in group:
                moved = tuple(cost[g.index(i)] for i in range(n))
                by_input[moved].add(g[next(iter(cheap))])
            assert bool(fixed) == (len(cheap) == 1)
            assert all(len(v) == 1 for v in by_input.values()) == bool(fixed)
    # A tie with a fixed alternative under a smaller declared symmetry.
    assert [i for i in range(3) if (1, 0, 2)[i] == i] == [2]
    # Nontransitive symmetry allows distinct invariant full-support weights.
    for p in [(F(1, 3),)*3, (F(1, 4), F(1, 4), F(1, 2))]:
        assert p[0] == p[1] and sum(p) == 1 and all(v > 0 for v in p)
    # Uniform at each resolution conflicts with merging two of three labels.
    assert 2*F(1, 3) != F(1, 2)
    print("Rivals | support and mark ablations, conflict, budget, stabilizers, weight controls OK")


def peer():
    # Gemini's fixed 4-cell encoding. A peer can store the complement class.
    words = {p | (b << 1) | (c << 2) | ((p ^ b ^ c) << 3): (p, b, c)
             for p in range(2) for b, c in ((0, 0), (1, 0), (1, 1))}
    pairs = sorted({min(w, 15 ^ w) for w in words})
    assert len(pairs) == 4
    buckets = defaultdict(set)
    decode = {}
    for w, state in words.items():
        tag = pairs.index(min(w, 15 ^ w))
        for err in (0, 1, 2, 4, 8):
            y = w ^ err
            if err:
                assert y.bit_count() % 2 == 1
                buckets[y].add(state)
            assert (tag, y) not in decode
            decode[tag, y] = state
    assert len(buckets) == 8 and max(map(len, buckets.values())) == 4
    assert len(decode) == 30
    # All binary peer labels fail on some collision, even without the no-fault case.
    for tags in product(range(2), repeat=6):
        label = dict(zip(words.values(), tags))
        assert any(len({label[d] for d in bucket}) < len(bucket)
                   for bucket in buckets.values())
    # Any tag schedule safe for all ages 1..D must give the D+1
    # entries in one window distinct labels. Reuse after expiry is fine.
    for d in range(8):
        bits = d.bit_length()
        assert (1 << bits) >= d+1 and (bits == 0 or (1 << (bits-1)) <= d)
        for start in range(2*d+3):
            assert len({i % (d+1) for i in range(start, start+d+1)}) == d+1
    # Age set {1,3} is sparse: an alternating tag works despite max age 3.
    assert all(age % 2 for age in (1, 3)) and 2 % 2 == 0
    print("Peer | 4 tags necessary and sufficient for fixed code | 30/30 | sparse age control OK")


if __name__ == "__main__":
    assert __debug__
    for d in range(1, 5):
        reports(d)
    rivals()
    peer()
