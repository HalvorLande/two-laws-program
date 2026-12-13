"""Read ports, recover events from cuts, test interpolation. Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product


# A port is a partition of the four possible inputs, up to swapping outputs.
# The row order is 00, 01, 10, 11. The first output is normalized to zero.
def port(row):
    return tuple(x ^ row[0] for x in row)


TABLES = tuple(product((0, 1), repeat=4))
CONST, X, Y = (0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 0, 1)
PARITY = (0, 1, 1, 0)
ROOTS = frozenset((X, Y))
GOALS = frozenset(map(port, TABLES)) - ROOTS - {CONST}
assert len(GOALS) == 5


@lru_cache(None)
def outputs(u, v):
    return frozenset(port(tuple(op[2*a+b] for a, b in zip(u, v)))
                     for op in TABLES) - {CONST, u, v}


@lru_cache(None)
def offers(visible):
    # Enumerate every binary map on every pair. Zero- and one-input maps
    # only give existing ports. A larger bundle has a sufficient first gate.
    return tuple((z, u, v) for u, v in combinations(sorted(visible), 2)
                 for z in sorted(outputs(u, v)-visible))


def eligible(depths, cached):
    # Gain is one new service class. Lower cost dominates for the same gain.
    best = {}
    proposals = []
    for z, u, v in offers(frozenset(depths)):
        depth = 1+max(depths[u], depths[v])
        cost = 1 if cached else depth
        best[z] = min(cost, best.get(z, cost))
        proposals.append((z, u, v, cost, depth))
    return [(z, u, v, depth) for z, u, v, cost, depth in proposals if cost == best[z]]


def cuts(parents):
    # Physical input to this step: one committed archive with binding uses.
    events = frozenset(parents)
    return frozenset(c for k in range(len(events)+1)
                     for c in map(frozenset, combinations(events, k))
                     if all(parents[e] <= c for e in c))


def irreducibles(records):
    # No port labels needed: in this finite lattice test for one lower cover.
    out = set()
    for a in records:
        below = [b for b in records if b < a]
        if sum(not any(b < c for c in below) for b in below) == 1:
            out.add(a)
    return frozenset(out)


def violation(points):
    # Inclusion is weak. Test every incomparable pair at each end.
    pairs = [(a, b) for a, b in combinations(points, 2) if a-b and b-a]
    for a, b in pairs:
        for c, d in pairs:
            if a|b <= c&d and not any(a|b <= z <= c&d for z in points):
                return a, b, c, d
    return None


def recover(parents):
    archive = cuts(parents)
    points = irreducibles(archive)
    # Cross-check against the transitive closure of the actual build order.
    past = {}
    for z, inputs in parents.items():
        past[z] = frozenset((z,)).union(*(past[i] for i in inputs))
    assert points == frozenset(past.values())
    assert all(a|b in archive and a&b in archive for a, b in combinations(archive, 2))
    assert violation(archive) is None
    return bool(violation(points))


def histories(cached):
    """All gates up to within-port relabelling. Count schedules, not weights."""
    seen = set()
    count = Counter()

    def explore(depths, parents):
        k = len(parents)-2
        key = frozenset(parents.items())
        # Two build orders can describe one and the same labelled wiring.
        if key not in seen:
            seen.add(key)
            count[k, 'wirings', recover(parents)] += 1
        candidates = eligible(depths, cached)
        assert {z for z, *_ in candidates} == GOALS-depths.keys()
        if not candidates:
            assert k == 5
        for z, u, v, depth in candidates:
            assert cached or (depth == 1 and {u, v} == ROOTS)
            explore({**depths, z: depth}, {**parents, z: frozenset((u, v))})
        count[k, 'schedules'] += 1

    explore({X: 0, Y: 0}, {X: frozenset(), Y: frozenset()})
    print("cached" if cached else "replayed from inputs")
    for k in range(2, 6):
        obstructed = count[k, 'wirings', True]
        total = obstructed+count[k, 'wirings', False]
        assert 0 < obstructed <= total
        assert (obstructed < total) == cached
        print(f"  {k} additions: {obstructed}/{total} labelled wirings fail "
              f"interpolation; {count[k, 'schedules']} schedules")
    return count


def controls():
    # Direct and serially factored implementations of the same two services.
    first = {X: frozenset(), Y: frozenset(), PARITY: ROOTS}
    both = port((0, 0, 0, 1))
    assert both in outputs(X, PARITY)
    assert recover({**first, both: ROOTS})
    assert not recover({**first, both: frozenset((X, PARITY))})
    # AND and OR cannot use one another with only one raw input.
    either = port((0, 1, 1, 1))
    for f, g in ((both, either), (either, both)):
        assert all(g not in outputs(f, raw) for raw in ROOTS)
    ordered = [(f, g) for f, g in product(GOALS, repeat=2) if f != g]
    direct_only = [(f, g) for f, g in ordered if all(g not in outputs(f, raw)
                                                     for raw in ROOTS)]
    assert len(direct_only) == 8 and len(ordered) == 20
    # Independence of the presentation of the two raw input bits.
    for reverse, xflip, yflip in product((0, 1), repeat=3):
        def rename(f):
            return port(tuple(f[2*(x ^ xflip)+(y ^ yflip)]
                              for x, y in zip(*((Y, X) if reverse else (X, Y)))))
        assert set(map(rename, ROOTS)) == ROOTS and set(map(rename, GOALS)) == GOALS
        for u, v in combinations(ROOTS|GOALS, 2):
            assert set(map(rename, outputs(u, v))) == outputs(rename(u), rename(v))
    print("8/20 ordered service pairs force direct reads even with cached inputs.")


def all_orders(n):
    # Every finite poset has a labelling by a linear extension. Generate
    # every such order exactly once on this fixed extension, recursively.
    if n == 0:
        yield {}
        return
    for p in all_orders(n-1):
        for down in cuts(p):
            yield {**p, n-1: down}


def time_controls():
    # Integer cone example and a conservative margin for perturbations.
    # If every point is within delta in |time|+Euclidean distance,
    # the cone slack changes by at most 2 delta.
    delta, error = F(1, 10), F(1, 4)
    assert (5-2*delta-error)**2 > 18  # strict cross gaps force inclusion
    assert 5 + 2*(delta+error) < 6   # no approximate intermediate
    # Four isolated points of a 1+1 Minkowski sample can also fail
    # interpolation. The full 1+1 diamond adds its missing middle point.
    p = [(0, -1), (0, 1), (3, -1), (3, 1)]
    def le(a, b):
        return b[0]-a[0] >= abs(b[1]-a[1])
    def middle(q):
        return all(le(z, q) for z in p[:2]) and all(le(q, z) for z in p[2:])
    assert all(le(a, b) for a in p[:2] for b in p[2:])
    assert not any(map(middle, p)) and middle((1, 0))
    # With alternative witnesses (one of a,b suffices for c), the
    # intersection of ac and bc is not restorable. Causal reconstruction
    # by the above principal-cut argument needs a fixed support.
    choices = set(map(frozenset, ("", "a", "b", "ab", "ac", "bc", "abc")))
    assert frozenset("ac") & frozenset("bc") not in choices
    assert len(irreducibles(choices)) == 4
    print("Cone margin, sparse-sample and disjunctive support controls passed.")


if __name__ == "__main__":
    controls()
    cold, hot = histories(False), histories(True)
    assert cold[5, 'schedules'] == 120
    for n in range(1, 6):
        flags = list(map(recover, all_orders(n)))
        assert len(flags) == (1, 2, 7, 40, 357)[n-1]
        print(f"{n} tokens: {sum(flags)}/{len(flags)} orders fail interpolation")
    time_controls()
