"""A28. Exact one-message costs, audit witnesses and B24 sensitivity tests."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

from verify_obligation_repair import DUTIES, read, save


def dot(mask, q):
    return (mask & q).bit_count() % 2


def delegate():
    for k in range(1, 9):
        n = 1 << k
        rows = [tuple(dot(m, q) for q in range(n)) for m in range(n)]
        # A table-index decoder and a program that scans the mask agree.
        assert len(set(rows)) == n
        assert all(sum(r[1 << j] << j for j in range(k)) == m
                   for m, r in enumerate(rows))
        fibers = Counter()
        for x, y in product(range(n), repeat=2):
            m = x ^ y
            fibers[m] += 1
            # Check the public rule as two parity queries, not an encoded mask.
            assert all((rows[x][q] ^ rows[y][q]) == rows[m][q] for q in range(n))
        assert set(fibers.values()) == {n} and len(fibers) == n
        # Adding a public x-recall task restores all hidden distinctions.
        assert len({(x, x ^ y) for x, y in product(range(n), repeat=2)}) == n*n
        # Raw instruction format (flag, mask) has one policy-sensitive bit.
        for flag, m in product(range(2), range(n)):
            def run(q, tag):
                return dot(m, q) ^ (flag & tag)
            assert (flag == 0) == all(run(q, 0) == run(q, 1) for q in range(n))
        print(f"K={k}: {n} behaviors, {n} states each, {k} message bits, {n} literal bits")
    # Loss of distinctions does not always save one fixed-width bit.
    widths = lambda count: (count-1).bit_length()
    assert widths(3) == widths(4) == 2
    assert len(set([0, 0, 1, 2])) == 3
    # B24 variant: every one of eight input bits matters, but 3 outputs suffice.
    columns = (1, 2, 4, 3, 5, 6, 7, 1)
    def report(h):
        ans = 0
        for j, value in enumerate(columns):
            if (h >> j) & 1:
                ans ^= value
        return ans
    assert Counter(map(report, range(256))) == Counter({j: 32 for j in range(8)})
    assert all(report(x) != report(x ^ (1 << i)) for x in range(256) for i in range(8))
    # Anonymous tasks can still need more than three bits (the weight task).
    assert len({x.bit_count() for x in range(256)}) == 9
    print("8-bit controls: three summary bits can involve every input; weight needs four")


def audits():
    # Each pair of table cells presents one task twice. Any single changed
    # entry of an accepted constant-on-pairs table is a rejecting neighbor.
    for k in range(4):
        n = 1 << k
        cells = 2*n
        def valid(word):
            return all(((word >> (2*i)) & 3) in (0, 3) for i in range(n))
        good = [w for w in range(1 << cells) if valid(w)]
        assert len(good) == 1 << n
        assert all(not valid(w ^ (1 << i)) for w in good for i in range(cells))
        print("paired table cells", cells, "passing tables", len(good),
              "all one-cell corruptions rejected")
    # Compression is possible even for a mere lookup decoder at fixed K.
    # For all K=2 protocols with 4 masks and 4 message slots count correct
    # encoders. Every injection can use the inverse table with no grammar.
    rows = [tuple(dot(m, q) for q in range(4)) for m in range(4)]
    for slots, count in [(2, 0), (3, 0), (4, 24)]:
        viable = 0
        for code in product(range(slots), repeat=4):
            lookup = dict(zip(code, rows))
            viable += all(lookup[code[m]] == rows[m] for m in range(4))
        assert viable == count
    print("K=2: 0 encoders in 2 or 3 slots, 24 in 4 slots")


def timing():
    # Both directions have dedicated lanes, tagged by source and batch.
    # Propagate all snapshots one hop per tick and stop forwarding at d.
    for d in (2, 4, 8, 16):
        n = 2*d
        have = [set() for _ in range(n)]
        for tick in range(2*d + 2):
            for node in range(n):
                have[node].add((tick, node))
            for node in range(n):
                row = Counter(batch for batch, _ in have[node])
                assert row[tick] == 1
                if tick:
                    assert row[tick-1] == 3
                assert {b for b in row if row[b] == n} == set(range(tick-d+1))
            old = have
            have = [old[j] | old[(j-1) % n] | old[(j+1) % n] for j in range(n)]
        print("ring", n, "snapshot latency", d, "steady throughput 1 snapshot/tick")
    # No geometric premise: at most one operation per slot per lane.
    for jobs in range(1, 9):
        for ticks in range(1, 5):
            lanes = (jobs+ticks-1)//ticks
            schedule = [(j//ticks, j % ticks) for j in range(jobs)]
            assert len(set(schedule)) == jobs and max(j for j, _ in schedule) < lanes
            assert (lanes-1)*ticks < jobs <= lanes*ticks


def bath():
    # Distinguish never exceeding the correction guarantee from recovering
    # the exact original stored triple at every visit under the actual decoder.
    p = F(1, 20)
    previous = None
    for w in range(1, 7):
        guaranteed = ((1-p)**w + w*p*(1-p)**(w-1))**100
        if previous is not None:
            assert guaranteed < previous
        previous = guaranteed
        survival = set()
        for exposed in combinations(range(6), w):
            for duty in DUTIES:
                one = F(0)
                for subset in range(1 << w):
                    error = sum(1 << i for j, i in enumerate(exposed) if (subset >> j) & 1)
                    flips = subset.bit_count()
                    if read(save(duty) ^ error) == duty:
                        one += p**flips*(1-p)**(w-flips)
                survival.add(one**100)
        assert min(survival) >= guaranteed
        print(f"w={w} guarantee={float(guaranteed):.9f} exact triple survival "
              f"{float(min(survival)):.9f}..{float(max(survival)):.9f}")
    # All six flips preserve both XOR witnesses for each majority vote.
    for d in DUTIES:
        correct = {e for e in range(64) if read(save(d) ^ e) == d}
        assert correct == {0, 1, 2, 4, 8, 16, 32, 63}
    assert survival == {((1-p)**6 + 6*p*(1-p)**5 + p**6)**100}
    assert min(survival) > previous


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    delegate()
    audits()
    timing()
    bath()

