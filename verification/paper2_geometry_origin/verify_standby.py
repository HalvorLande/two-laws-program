"""Zero-error standby controls. The source learns the query only after writing B bits.

A pre-code fiber F is usable iff each allowed query S has at most 2**c
distinct projections of F. Necessity is pigeonhole. For sufficiency send
the rank of the projection in the ordered list for (pre-code, S).
"""
from collections import defaultdict
from itertools import combinations


def max_fibers(k):
    """Check every nonempty subset of the k-cube, without assuming linear codes."""
    cube = range(1 << k)
    best = defaultdict(int)
    for f in range(1, 1 << len(cube)):
        rows = [x for x in cube if f >> x & 1]
        worst = [0] * (k + 1)
        for mask in range(1, 1 << k):
            r = mask.bit_count()
            worst[r] = max(worst[r], len({x & mask for x in rows}))
        for r in range(1, k + 1):
            c = (worst[r] - 1).bit_length()
            best[r, c] = max(best[r, c], len(rows))
    for r in range(1, k + 1):
        for c in range(k + 1):
            if c:
                best[r, c] = max(best[r, c], best[r, c-1])
            if r <= c:
                assert best[r, c] == 1 << k
            elif r >= 1 << c:
                assert best[r, c] == 1 << c
            elif (r, c) == (3, 2):
                assert best[r, c] == k + 1
    return best


def project(x, indices):
    return sum(((x >> i) & 1) << j for j, i in enumerate(indices))


def protocol(k, r, c):
    """Return B, pre(x), reply(x, S), decode(pre, S, reply) in the solved cases."""
    if r <= c:
        return 0, lambda x: 0, project, lambda b, s, a: a
    if r >= 1 << c:
        return (k - c, lambda x: x >> c, lambda x, s: x % (1 << c),
                lambda b, s, a: project((b << c) | a, s))
    if r != (1 << c) - 1:
        raise ValueError("outside the tested regimes")

    m = (k + 1).bit_length() - 1
    n = (1 << m) - 1
    parity = [(1 << j) - 1 for j in range(m)]
    data = [i for i in range(k) if i not in parity]  # includes copied suffix

    def syndrome(x):
        value = 0
        for i in range(n):
            if x >> i & 1:
                value ^= i + 1
        return value

    def pre(x):
        j = syndrome(x)
        center = x ^ (1 << (j - 1)) if j else x
        assert syndrome(center) == 0
        return project(center, data)

    def reply(x, s):
        i = syndrome(x) - 1
        return s.index(i) + 1 if i in s else 0

    def decode(b, s, a):
        center = sum(((b >> j) & 1) << i for j, i in enumerate(data))
        p = syndrome(center)
        center |= sum(((p >> j) & 1) << i for j, i in enumerate(parity))
        assert syndrome(center) == 0
        return project(center, s) ^ (1 << (a - 1) if a else 0)

    return k - m, pre, reply, decode


def check(k, r, c):
    bits, pre, reply, decode = protocol(k, r, c)
    queries = [s for t in range(r + 1) for s in combinations(range(k), t)]
    patterns = defaultdict(set)
    for x in range(1 << k):
        b = pre(x)
        assert 0 <= b < 1 << bits
        for s in queries:
            a = reply(x, s)
            assert 0 <= a < 1 << c
            answer = project(x, s)
            assert decode(b, s, a) == answer
            patterns[b, s].add(answer)
    assert max(map(len, patterns.values())) <= 1 << c
    return bits


def cached_bits(rows, cache):
    """Full query, c=0, cache known to both sides. Reuse indices across cache values."""
    fibers = defaultdict(set)
    for x in rows:
        fibers[cache(x)].add(x)
    return (max(map(len, fibers.values())) - 1).bit_length()


def main():
    for k in range(1, 5):
        best = max_fibers(k)
        for (r, c), size in sorted(best.items()):
            if r <= c or r >= (1 << c) - 1:
                assert check(k, r, c) == k - (size.bit_length() - 1)
    print("All fibers k=1..4 checked. k=4, c=2 maxima:", [best[r, 2] for r in range(1, 5)])
    for k in range(3, 9):
        assert check(k, 3, 2) == k - ((k + 1).bit_length() - 1)
    for c, expected in [(1, [0, 6, 6, 6]), (2, [0, 0, 4, 5])]:
        result = [check(7, r, c) for r in range(1, 5)]
        assert result == expected
        print(f"k=7, c={c}, r=1..4 standby bits:", result)
    cube = range(128)
    results = [cached_bits(cube, lambda x: x % (1 << t)) for t in (0, 3, 7)]
    results.append(cached_bits((0, 127), lambda x: 0))
    assert results == [7, 4, 0, 1]
    print("Full query c=0, cached 0/3/7 bits and all seven equal uncached:", results)


if __name__ == "__main__":
    main()
