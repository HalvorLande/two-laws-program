"""A31. Independent finite controls. Run with python -B -X utf8."""
from fractions import Fraction as F
from itertools import permutations, product
from math import prod

if not __debug__:
    raise RuntimeError("Assertions required")


def commutes(g):
    mask = len(g) - 1
    return all(g[x ^ mask] == (g[x] ^ mask) for x in range(len(g)))


def depends(g, out, bit):
    return any((g[x] ^ g[x ^ (1 << bit)]) & (1 << out) for x in range(len(g)))


def compose(g, h):
    return tuple(g[i] for i in h)


def closure(gens):
    start = tuple(range(len(gens[0])))
    todo, seen = [start], {start}
    while todo:
        g = todo.pop()
        for h in gens:
            q = compose(g, h)
            if q not in seen:
                seen.add(q)
                todo.append(q)
    return seen


def ports():
    # Only constraints: reversible, some raw binary output depends on both inputs.
    gates = list(permutations(range(4)))
    joint = [g for g in gates if any(all(depends(g, i, j) for j in (0, 1))
                                      for i in (0, 1))]
    keep = {g for g in joint if any(all((g[x] ^ x) & b == 0 for x in range(4))
                                    for b in (1, 2))}
    assert len(joint) == 16 and all(not commutes(g) for g in joint)
    assert keep == {g for g in gates if sum(i != j for i, j in enumerate(g)) == 2
                    and all(i ^ j in (0, 1, 2) for i, j in enumerate(g))}
    assert len(keep) == 4
    for h in filter(commutes, gates):
        inv = tuple(h.index(i) for i in range(4))
        assert {compose(h, compose(g, inv)) for g in keep} == keep
    # With three bits, joint dependence alone admits a self-dual parity of three.
    triples = [g for g in permutations(range(8)) if commutes(g)]
    assert len(triples) == 384
    assert sum(any(all(depends(g, i, j) for j in range(3))
                   for i in range(3)) for g in triples) > 0
    ref = tuple(x ^ ((x >> 1) & 1) ^ (x >> 2) for x in range(8))
    assert ref in triples and compose(ref, ref) == tuple(range(8))
    assert all((ref[x] & 1) == ((x & 1) ^ (x >> 1)) for x in range(4))
    # Lift every two-bit winner with spectator. Even all lifts together
    # plus signed coordinate changes need not generate arbitrary permutations.
    signed = [tuple(x ^ b for x in range(8)) for b in (1, 2, 4)]
    signed += [tuple(sum(((x >> j) & 1) << i for i, j in enumerate(p))
                     for x in range(8)) for p in ((1, 0, 2), (0, 2, 1))]
    lifts = [tuple((x & 4) | g[x & 3] for x in range(8)) for g in keep]
    sizes = {len(closure(signed + [g])) for g in lifts}
    assert sizes == {1344} and len(closure(signed + lifts)) == 1344
    print("K=2 joint 16/24, keep 4, commuting 0. K=3 all lifts + B3: 1344/40320.")


def contention():
    # For two nonconstant answers one raw bit fails, two succeed.
    counts = []
    for width in (1, 2):
        mask = (1 << width) - 1
        codes = (w for w in product(range(mask + 1), repeat=4)
                 if all(w[3-x] == w[x] ^ mask for x in range(4)))
        counts.append(sum({w[0], w[3]}.isdisjoint({w[1], w[2]}) for w in codes))
    assert counts == [0, 8]
    for k in range(1, 11):
        # x = (anchor, k data bits). Decoder compares each to the anchor.
        answers = [x ^ (((1 << k) - 1) if r else 0)
                   for r in (0, 1) for x in range(1 << k)]
        assert answers == answers[::-1] and len(set(answers)) == 1 << k
    # Exhaustive feasible schedules for one deadline. Each unit job writes a
    # fresh internal slot. Old history stays readable and grows at each tick.
    seen = set()
    for cap in range(1, 10):
        for b in range(cap):
            for demand in range(0, 12):
                def best(reserved):
                    return max(sum(bits) for bits in product((0, 1), repeat=cap)
                               if not any(bits[:reserved]) and sum(bits) <= demand)
                loss = best(b) - best(b+1)
                assert loss == int(demand >= cap-b)
                seen.add(loss)
    assert seen == {0, 1}
    print("Equivariant comparison codes, widths 1/2:", counts,
          "| per-batch overhead 1 | marginal jobs lost under slack/load: 0/1")


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(F, row))
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in basis:
                basis[i] = [x / v[i] for x in v]
                break
            v = [x - v[i]*y for x, y in zip(v, basis[i])]
    return len(basis)


def weights():
    # Grid labels are squared coordinates AFTER the geometric argument.
    # Unknown weights f_i. Only normalization of each triple and dark ports.
    for n in range(2, 33):
        dark = [1] + [0]*n
        rows = [[(i, j, n-i-j).count(t) for t in range(n+1)]
                for i in range(n+1) for j in range(n+1-i)]
        assert all(sum(t*a for t, a in enumerate(row)) == n for row in rows)
        assert rank(rows + [dark]) == n+1 and rank(rows) == n
        binary = [[(i, n-i).count(t) for t in range(n+1)] for i in range(n+1)]
        if n >= 3:
            assert rank(binary + [dark]) < n+1
    # A rotation on the last two real modes leaves the first amplitude alone.
    def first(v, p):
        return F(abs(v[0])**p, sum(abs(x)**p for x in v))
    before, after = (5, 5, 0), (5, 3, 4)
    assert first(before, 2) == first(after, 2) == F(1, 2)
    assert (first(before, 4), first(after, 4)) == (F(1, 2), F(625, 962))
    # The same unequal split passes under matching p geometry (coarse
    # amplitudes 1 and m, refined into 1 and m**p unit subports).
    for p, m in product((1, 2, 3, 4), range(2, 6)):
        assert first((1, m), p) == first([1]*(1+m**p), p)
        assert (first((1, m), p) == first([1]*(1+m**2), p)) == (p == 2)
    print("Three-port grids N=2..32 unique, binary N>=3 nonunique.",
          "Quartic spectator: 1/2 -> 625/962. Matched splits pass p=1..4.")


def controls():
    # Deterministic per-context values, with a differing bottom-right entry.
    signs = (1, 1, 1, 1, 1, -1)
    contexts = [(1, 1, s) for s in signs]
    assert tuple(map(prod, contexts)) == signs and contexts[2][2] != contexts[5][2]
    # Same marginals at both times, different joint diagonals.
    pairs = list(product(range(2), repeat=2))
    laws = [[F(1, 4)]*4, [F(i == j, 2) for i, j in pairs]]
    assert all(sum(p for x, p in zip(pairs, law) if x[t] == 0) == F(1, 2)
               for t in range(2) for law in laws)
    assert [law[0]+law[-1] for law in laws] == [F(1, 2), 1]
    print("Context-indexed parity 6/6. Same marginals, repeat chance 1/2 vs 1.")


if __name__ == "__main__":
    ports()
    contention()
    weights()
    controls()
