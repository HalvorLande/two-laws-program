"""Finite controls for pending.md, using only the Python standard library."""

from itertools import combinations, permutations


def check_registration(d=4):
    # Even bits are private deposits, odd bits are public routing controls.
    # At most one deposit and one route per name. All subsets are offered.
    parts = [1 << (2*i) for i in range(d)]
    universe = (1 << (2*d))-1

    def gains(bundle, bound):
        return {i for i, p in enumerate(parts)
                if bundle & (p << 1) and (not bound or bundle & p)}

    for bound in (False, True):
        sufficient = {x: gains(x, bound) for x in range(1, universe+1)
                      if x.bit_count() <= 2*len(gains(x, bound))}
        prime = {x: g for x, g in sufficient.items()
                 if not any(y != x and y & x == y for y in sufficient)}
        eligible = {x for x, g in prime.items() if not any(
            g <= h and y.bit_count() <= x.bit_count() and
            (g != h or y.bit_count() < x.bit_count()) for y, h in prime.items())}
        assert eligible == {p * (3 if bound else 2) for p in parts}

    # A common closing result is withheld until every named bit is in.
    # The publicly writable routing configuration is payload independent.
    for order in permutations(range(d)):
        for routes in range(1 << d):
            outcomes = set()
            for word in range(1 << d):
                active = saved = public = 0
                for i in order:
                    bit = 1 << i
                    assert not active & bit
                    saved |= word & bit
                    active |= bit
                    for c in (0, 1):
                        written = (public & ~bit) | (c << i)
                        assert int(bool(written & bit)) == c
                        assert written & ~bit == public & ~bit
                    public |= routes & bit
                    assert public == routes & active
                result = saved.bit_count() % 2
                for i in range(d):
                    assert result != (word ^ (1 << i)).bit_count() % 2
                outcomes.add((public, result))
            assert outcomes == {(routes, 0), (routes, 1)}
    print("Registration: bare routing selects the placeholder; bound routing "
          "selects the complete pair. Every order, word and destination checked.")


def components(d, allowed):
    groups = [{i} for i in range(d)]
    for i, j in allowed:
        a = next(group for group in groups if i in group)
        b = next(group for group in groups if j in group)
        if a != b:
            groups.remove(b)
            a.update(b)
    return groups


def check_exercise_graphs(d):
    # For each possible class of words producing the same receipt, record
    # exactly which pairs can be served with one response bit.
    edges = list(combinations(range(d), 2))
    tests = [(1 << i) | (1 << j) for i, j in edges]
    maximum = [[0]*(1 << len(edges)) for _ in range(2)]
    words = range(1 << d)
    for mask in range(1, 1 << len(words)):
        rows = [x for x in words if mask & (1 << x)]
        rights = sum(1 << j for j, pair in enumerate(tests)
                     if len({x & pair for x in rows}) <= 2)
        ambiguous = all(len({(x >> i) & 1 for x in rows}) == 2 for i in range(d))
        for k in range(1 + int(ambiguous)):
            maximum[k][rights] = max(maximum[k][rights], len(rows))
    for table in maximum:
        for j in range(len(edges)):
            for h in range(len(table)):
                table[h] = max(table[h], table[h | (1 << j)])

    for h in range(len(maximum[0])):
        chosen = [j for j in range(len(edges)) if h & (1 << j)]
        groups = components(d, [edges[j] for j in chosen])
        cover = min((c for c in words if all(c & tests[j] for j in chosen)),
                    key=int.bit_count)
        assert maximum[0][h] == 1 << (d - cover.bit_count())
        assert maximum[1][h] == 1 << len(groups)

        # Explicit optimal encoders. A reply can index the requested
        # projection in the receiver's attainable list of at most two.
        for private in (False, True):
            classes = {}
            for x in words:
                code = x & cover
                if private:
                    code = tuple(((x >> v) ^ (x >> min(group))) & 1
                                 for group in groups for v in sorted(group))
                classes.setdefault(code, []).append(x)
            assert len(classes) * maximum[int(private)][h] == 1 << d
            for rows in classes.values():
                assert all(len({x & tests[j] for x in rows}) <= 2 for j in chosen)
                if private:
                    assert all(len({x & (1 << i) for x in rows}) == 2
                               for i in range(d))
                    assert all(len({(x & tests[j]).bit_count() % 2 for x in rows}) == 1
                               for j in chosen)
    print(f"d={d}: all {(1 << len(words))-1} nonempty receipt classes, "
          f"{1 << len(edges)} pair menus, both exact bounds checked.")


def check_pair_and_audit():
    # Fixed pair 0,1. An anchor comparison plus the normalized parity of
    # all remaining positions supports the full relative audit for any d.
    for d in range(3, 9):
        def receipt(x):
            relative = x ^ (((1 << d)-1) if x & 1 else 0)
            return (relative >> 1) & 1, (relative >> 2).bit_count() % 2

        words = range(1 << d)
        assert len({receipt(x) for x in words}) == 4
        for x in words:
            pair, _ = receipt(x)
            late = x & 1
            assert late | ((pair ^ late) << 1) == x & 3
            for claim in words:
                dist = (x ^ claim).bit_count()
                error = min(dist, d-dist)
                if error <= 1:
                    assert (receipt(x) == receipt(claim)) == (error == 0)
        # Three independent input bits, including one unrequested bit,
        # require four local states by the receipt-pair incidence count.
        for pair in range(4):
            assert receipt(pair) != receipt(pair ^ 4)
    print("Fixed pair plus full audit: four receipt states suffice for d=3..8.")


def check_switch():
    # For every coordinate that might be absent from a local question,
    # flipping that coordinate links every parity-zero label to every
    # parity-one label. No nonconstant output can ignore that coordinate.
    for d in (4, 6, 8):
        def receipt(x):
            p = x.bit_count() % 2
            return p, (x >> p) & 1

        words = range(1 << d)
        for x in words:
            p, bit = receipt(x)
            late = (x & 3).bit_count() % 2
            assert (bit << p) | ((bit ^ late) << (1-p)) == x & 3
            for claim in words:
                dist = (claim ^ x).bit_count()
                if min(dist, d-dist) <= 1:
                    assert (p == claim.bit_count() % 2) == (dist in (0, d))
        for i in range(d):
            joins = {(receipt(x)[1], receipt(x ^ (1 << i))[1])
                     for x in words if receipt(x)[0] == 0}
            assert joins == {(0, 0), (0, 1), (1, 0), (1, 1)}
    print("Switched receipt: joint delivery succeeds but no proper subset "
          "admits a nonconstant local function for d=4,6,8.")


if __name__ == "__main__":
    check_registration()
    for size in range(2, 5):
        check_exercise_graphs(size)
    check_pair_and_audit()
    check_switch()
