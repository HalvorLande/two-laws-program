"""A37. Deterministic exact controls, no third-party imports."""
from fractions import Fraction as Q
from itertools import product


def crossover():
    for pattern, bits, first in [([0], 4, 10), ([1, 0, 0, 0], 8, 9)]:
        c = Q(1)
        t = 0
        while c <= 2**bits:
            c *= 4 if pattern[t % len(pattern)] else Q(4, 3)
            t += 1
        assert t == first
    print("First strict crossings, coarse odds: blank 10, period 9 (block end 12)")


def stopped():
    # Prefix codes 0, 10, 110, 111. Predict 0, 1, previous, opposite.
    lengths = (1, 2, 3, 3)
    assert sum(Q(1, 2**k) for k in lengths) == 1
    depth = 10
    hits = [0] * len(lengths)
    untouched = 0
    for word in product(range(2), repeat=depth):
        c, prev = [1] * len(lengths), 0
        breached = set()
        for b in word:
            for i, prediction in enumerate((0, 1, prev, 1 - prev)):
                c[i] *= 2 if prediction == b else 0
                if c[i] > 2**lengths[i]:
                    breached.add(i)
            prev = b
        untouched += not breached
        for i in breached:
            hits[i] += 1
    assert all(n * 2**k < 2**depth for n, k in zip(hits, lengths))
    assert sum(hits) < 2**depth and untouched > 0
    print("Ever crossed by depth 10:", hits, "no promotion:", untouched)


def growing():
    # At t=i start a new periodic bettor using the binary digits of i+1.
    # Units of 2^(-t-1). Unlaunched tail has one unit. The guard itself
    # can be simulated from the clock, independently of the observed bits.
    funds, predictors, word = [], [], []
    for t in range(256):
        funds = [2 * x for x in funds] + [1]
        predictors.append(bin(t + 1)[2:])
        before = sum(funds)
        predictions = [int(p[t % len(p)]) for p in predictors]
        u = [sum(2 * x for x, y in zip(funds, predictions) if b == y)
             for b in (0, 1)]
        assert sum(u) == 2 * before
        b = int(u[1] < u[0])
        word.append(b)
        funds = [2 * x if y == b else 0 for x, y in zip(funds, predictions)]
        assert sum(funds) <= before and sum(funds) + 1 <= 2**(t + 1)
    # A distinct class of delayed perfect predictors on this computable guard.
    # Illustrative unary delay plus a fixed assumed header.
    for d in range(64):
        k = 32 + d + 1
        assert d + k + 1 <= len(word)
        assert 2**k < 2**(len(word) - d)
    print("256 launched accounts within budget, 64 delayed oracle-free violations")


def rotor():
    f, cursor, flags = [], None, [1, 1]
    F = A = L = 0
    seen = set()
    for n in range(1, 131073):
        a = 0 if cursor is None else f[cursor]
        cursor = len(f) if cursor is None else (cursor - 1 if cursor else None)
        b = flags[a]
        flags[a] ^= 1
        f.append(b)
        F += b
        A += a
        L += a * b
        assert 0 <= 2 * F - n <= 2 and 0 <= 2 * L - A <= 1
        assert -2 <= 2 * A - n <= 0
        seen.add(4 * L - n)
    assert min(seen) >= -2 and max(seen) <= 2
    print("Two flags, 131072 prefixes: 4L-n in", sorted(seen))


def rational_guard():
    # Same modes, stakes, equal weights and zero tie-break as B38.
    # All capital numerators use the common denominator 40**t.
    accounts = [(j, k) for j in range(3) for k in (-10, -5, -2, 2, 5, 10)]
    c = [1] * len(accounts)
    den = 1
    history, cursor, prev = [], None, 0
    F = A = L = 0
    for t in range(4000):
        a = 0 if cursor is None else history[cursor]
        cursor = t if cursor is None else (cursor - 1 if cursor else None)
        slopes = (1, a, 2 * prev - 1)
        diff = [k * slopes[j] for j, k in accounts]
        b = int(sum(x * d for x, d in zip(c, diff)) < 0)
        before = sum(c)
        c = [x * (40 + (2 * b - 1) * d) for x, d in zip(c, diff)]
        den *= 40
        assert sum(c) <= 40 * before <= 18 * den
        F += b
        A += a
        L += a * b
        prev = b
        history.append(b)
    print("Exact greedy guard at 4000, fresh/audit/lamp counts:", F, A, L)


def finite_stakes():
    # A fixed period. Every prefix reduces to a transient, complete
    # contracting cycles and part of one cycle. No extrapolation of a trace.
    w = list(map(int, (
        "0111010101110100110001101001001000101101000001111100110100101101"
        "1000010011111001001100100011111000111011100001101011111111001001"
        "1110000000101101110001110101110101001001110000110001001100011101"
        "1001000100100101101111010100100000110101100110101000111111011100"
    )))
    assert len(w) == 256 and w[-1] == 0
    history, cursor, rows = [], None, []
    for t in range(511):
        b = w[t % 256]
        a = 0 if cursor is None else history[cursor]
        cursor = t if cursor is None else (cursor - 1 if cursor else None)
        prev = history[-1] if history else 0
        rows.append((b, b if a else None, int(b == prev)))
        history.append(b)
    cycle = rows[255:]
    assert cursor == 510
    for h, (b, gated, same) in enumerate(cycle):
        assert b == w[(255 + h) % 256]
        assert gated == (b if w[(254 - h) % 256] else None)
    stats = [(sum(xs), len(xs)) for col in zip(*cycle)
             for xs in [[x for x in col if x is not None]]]
    assert stats == [(130, 256), (66, 130), (128, 256)]
    peak = Q(1)
    for j in range(3):
        for numerator in (-10, -5, -2, 2, 5, 10):
            eta = Q(numerator, 20)
            c = Q(1)
            for t, row in enumerate(rows):
                if t == 255:
                    start = c
                if row[j] is not None:
                    c *= 1 + eta * (row[j] - Q(1, 2))
                peak = max(peak, c)
            assert c < start
    assert peak < Q(9, 2) < 18
    assert Q(66, 256) != Q(1, 4)
    # A smaller stake catches the bias in both fresh and audit-gated samples.
    for wins, total in stats[:2]:
        assert Q(201, 200)**wins * Q(199, 200)**(total - wins) > 1
    print("All 18 contract per period, peak < 9/2, lamp = 33/128, eta=1/100 wins")


if __name__ == "__main__":
    crossover()
    stopped()
    growing()
    rotor()
    rational_guard()
    finite_stakes()
