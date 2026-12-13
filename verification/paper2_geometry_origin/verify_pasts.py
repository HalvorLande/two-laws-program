"""Generate a dependency order from XOR offers. No coordinates in the selector.

Python 3.10+ standard library. Two cost models. The finite checks exercise
different legal tie resolutions. The all-schedules proof is in README.md.
"""
from itertools import combinations
from math import comb
from random import Random


def grow(k, policy, seed):
    """An output truth function is canonically identified by its parity mask.
    Masks encode observable functions, not necessarily actual input ancestry.
    """
    rng = Random(seed)
    sources = [1 << i for i in range(k)]
    # Distinguish registered gates, reconstructed raw pasts and critical paths.
    gates = {s: set() for s in sources}
    past = {s: s for s in sources}
    depth = {s: 0 for s in sources}
    parents = {s: () for s in sources}
    ready = {}
    schedule = []

    def propose(i, j):
        out = i ^ j
        if out not in parents:
            cost = 1+max(depth[i], depth[j]) if policy == "depth" else 1+len(gates[i] | gates[j])
            ready.setdefault(cost, []).append((i, j))

    for u, v in combinations(sources, 2):
        propose(u, v)
    while ready:
        cost = min(ready)
        batch = ready[cost]
        pos = rng.randrange(len(batch))
        batch[pos], batch[-1] = batch[-1], batch[pos]
        u, v = batch.pop()
        if not batch:
            del ready[cost]
        z = u ^ v
        if z in parents:  # a rival already opened this readout
            continue
        parents[z] = (u, v)
        gates[z] = gates[u] | gates[v] | {z}
        past[z] = past[u] | past[v]
        depth[z] = 1+max(depth[u], depth[v])
        schedule.append(cost)
        for i in parents:
            if i != z:
                propose(i, z)

    assert len(parents) == (1 << k)-1 and schedule == sorted(schedule)
    for z in parents:
        s = z.bit_count()
        assert z & past[z] == z
        assert len(gates[z]) >= past[z].bit_count()-1
        if policy == "work":
            assert len(gates[z]) == s-1 and past[z] == z
        else:
            assert depth[z] == (s-1).bit_length()
            if s & (s-1) == 0:  # all leaf slots are needed
                assert past[z] == z
    return parents, past


def signatures(past, k, width):
    traces = set()
    for subset in combinations(range(k), width):
        use = sum(1 << i for i in subset)
        # The source itself lies in its own weak past. Also count the empty
        # trace (always obtainable before all marked events in Minkowski).
        seen = {mask & use for mask in past.values()} | {0}
        assert len(seen) == 1 << width
        traces.add(len(seen))
    return traces


def bound(k, D):
    return sum(comb(k, i) for i in range(D+2))


def one_physical_posting_order(parents):
    # The same dependencies can be assigned events on one timelike line if
    # the only requirement is that uses arrive after all prerequisites.
    posting = {z: n for n, z in enumerate(parents)}
    assert all(posting[u] < posting[z] for z, pair in parents.items() for u in pair)


def controls():
    # Six slots. A transparent equal-price code can use a cancelling input
    # even though its response doesn't need it. The parent wires are public.
    x, y, z = 1, 2, 4
    u, v = x ^ y, y ^ z
    assert u ^ v == x ^ z and u | v == x | y | z
    # Every two-input parity is forced to have exactly the two raw ancestors
    # by cold work. Verify all schedules via all unordered offers
    # at each step in the tiny k=3 control instead of any random tie rule.
    def visit(state):
        if len(state) == 7:
            return 1
        offers = [(1+len(state[i] | state[j]), i, j) for i, j in combinations(state, 2)
                  if i ^ j not in state]
        low = min(c for c, i, j in offers)
        branches = 0
        for cost, i, j in offers:
            if cost == low:
                output = i ^ j
                assert cost == output.bit_count()-1
                branches += visit({**state, output: state[i] | state[j] | {output}})
        return branches
    assert visit({x: set(), y: set(), z: set()}) == 18


def charged_extra_sources(k, D):
    """Necessary slack for embedding uses into possible pasts, integer bounds."""
    m = bound(k, D)
    lower, witness = 0, 0
    for size in range(1, k+1):
        target = comb(k, size)
        lo, hi = 0, k-size
        while lo < hi:
            mid = (lo+hi)//2
            if m*comb(size+mid, size) < target:
                lo = mid+1
            else:
                hi = mid
        assert m*comb(size+lo, size) >= target
        assert lo == 0 or m*comb(size+lo-1, size) < target
        if lo > lower:
            lower, witness = lo, size
    return lower, witness


def flat_sanity():
    # Weak causal past on a finite spatial 3D grid. This check only
    # illustrates the bound. No grid search proves the continuum result.
    from itertools import product
    sources = [(0, *p) for p in ((1, 0, 0), (-1, 0, 0), (0, 1, 0),
                                (0, -1, 0), (0, 0, 1), (0, 0, -1))]

    def slack(q, p):
        return (q[0]-p[0])**2 - sum((x-y)**2 for x, y in zip(q[1:], p[1:]))

    found = {}
    for q in product(range(-1, 5), *[range(-3, 4)]*3):
        past = sum(1 << i for i, p in enumerate(sources)
                   if q[0] >= p[0] and slack(q, p) >= 0)
        found[past] = q
    assert 0 in found and 63 in found and len(found) <= bound(6, 4)
    # Opposite x and opposite y pairs share the same midpoint.
    # Having both complementary separations would contradict affinity.
    assert not (3 in found and 60 in found)
    for q in found.values():
        for r in found.values():
            sep = [slack(q, p)-slack(r, p) for p in sources]
            assert sum(sep[:2]) == sum(sep[2:4]) == sum(sep[4:])
    print(f"Sampled weak pasts for the octahedral control: {len(found)} / 64.")

if __name__ == "__main__":
    controls()
    for k, policy in ((6, "work"), (9, "depth")):
        for seed in range(16):
            parents, past = grow(k, policy, seed)
            assert signatures(past, k, 6) == {64}
            one_physical_posting_order(parents)
        print(f"{policy}: {k} sources, {len(past)} events, all 64 past traces "
              "on each six-source subset (empty included), 16 schedules")
    assert bound(6, 4) == 63 and bound(30, 4) == 174437
    print("Minkowski D=4 ceilings including empty:", bound(6, 4), "and", bound(30, 4),
          "for 6 and 30 sources.")
    flat_sanity()
    for k, expected in ((30, 4), (100, 33), (1000, 685)):
        lower, size = charged_extra_sources(k, 4)
        assert lower == expected
        print(f"k={k}: some output using {size} sources must have at least "
              f"{lower} additional source events in its Minkowski past.")
