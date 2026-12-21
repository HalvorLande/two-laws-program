"""A21.1. Exact finite observation, storage and communication controls."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product


def rotate(x, n):
    return (x >> 1) | ((x & 1) << (n-1))


def regimes():
    # All fibers are equal and all splits equiprobable in these four cases.
    for name, n, step, gains in [
        ("inc6", 6, lambda x: (x+1) % 64, 0),
        ("swap6", 6, lambda x: (x & 30) | (x >> 5) | ((x & 1) << 5), 1),
        ("shift8", 8, lambda x: rotate(x, 8), 3),
        ("hidden x shift7", 8, lambda x: (x & 128) | rotate(x & 127, 7), 2),
    ]:
        assert sorted(map(step, range(1 << n))) == list(range(1 << n))
        for length in range(1, 10):
            fibers = defaultdict(Counter)
            for x in range(1 << n):
                reports = []
                for _ in range(length):
                    reports.append(x & 31)
                    x = step(x)
                fibers[tuple(reports)][x & 31] += 1
            unknown = n-5-min(gains, length-1)
            branch = int(length <= gains)
            for counts in fibers.values():
                assert len(counts) == 1 << branch
                assert set(counts.values()) == {1 << (unknown-branch)}
        print(name, "| verified equal fibers and branching L=1..9")


def streaming():
    for length, m in product(range(1, 13), range(9)):
        after = live = 0
        for x0 in range(256):
            x, kept, history = x0, 0, 0
            for i in range(length):
                y = x & 31
                # Fixed sampling schedule. After the first report, append
                # its successors' high bits up to the storage cap.
                if i == 0:
                    kept = y & ((1 << m)-1)
                elif i+4 < m:
                    kept |= (y >> 4) << (i+4)
                if i == length-1:
                    after += (kept == x0)
                    # The previous three outgoing low bits in order
                    # complete the current live window. Guess missing bits 0.
                    live += ((y | (history << 5)) == x)
                # Retain most recent min(3,m) departing bits, aligned at top.
                history = ((history >> 1) | ((y & 1) << 2)) & (7 << max(0, 3-m))
                x = rotate(x, 8)
        assert after == 1 << min(8, m, length+4)
        assert live == 1 << min(8, 5+m, length+4)
    # A one-bit running parity answers a prescribed whole-word predicate.
    # A single delayed bit also suffices for a designated fourth-slot forecast.
    futures = defaultdict(set)
    for x0 in range(256):
        x, parity = x0, 0
        for i in range(4):
            y = x & 31
            if i == 0:
                first = y & 1
            if i == 3:
                assert (parity ^ (y.bit_count() % 2)) == x0.bit_count() % 2
                assert (y >> 1 | first << 4) == rotate(x, 8) & 31
                suffix = []
                for _ in range(3):
                    x = rotate(x, 8)
                    suffix.append(x & 31)
                futures[y].add(tuple(suffix))
            else:
                parity ^= y & 1
                x = rotate(x, 8)
    assert len(futures) == 32 and {len(v) for v in futures.values()} == {8}
    print("shift8 | all M=0..8, L=1..12 | 3 live vs 8 offline bits for perfect tracking")


def traffic():
    # Incoming and outgoing are different cuts. Pair coding uses recipient
    # side information on the outgoing broadcast only.
    for x, y in product(range(32), repeat=2):
        z = x ^ y
        assert z ^ x == y and z ^ y == x
    for n in range(65):
        for s in range(32):
            assert (s+n) % 32 == (s+n % 32) % 32
    assert Fraction(2*64, 10) == Fraction(64, 5)
    assert Fraction(64+5, 10) == Fraction(69, 10)
    # Exact baseline with a fresh unknown polarity and a fixed independent
    # sensor. For noisy retained polarity, compare every decoder output.
    for g, a in product(range(32), repeat=2):
        assert sum((a ^ g ^ mask).bit_count() for mask in (0, 31)) == 5
    for wrong in range(11):
        # Only the four observed bits matter to the optimization. Conditional
        # on retained p=0 and observed top bits=0; symmetry covers the rest.
        costs = [sum((10-wrong)*(a ^ low).bit_count() +
                     wrong*(a ^ low ^ 31).bit_count() for low in (0, 1))
                 for a in range(32)]
        assert min(costs) == 10 + 8*min(wrong, 10-wrong)
    print("traffic | pair broadcasts 1024/1024 | matched decision return 6.9x | noisy split checked")


if __name__ == "__main__":
    assert __debug__
    regimes()
    streaming()
    traffic()
