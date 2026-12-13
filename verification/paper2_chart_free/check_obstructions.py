"""Finite checks for obstructions.md. All comparisons and probabilities are exact."""

from fractions import Fraction as F
from itertools import product


def check_rotation():
    # B's origin is at x=1/4 in A's frame in both worlds.
    x = (F(1, 4), F(1, 8), F(1, 4), F(1, 8))
    y = (F(5, 8), F(1, 8), F(1, 4), F(1, 8))
    dt = y[0] - x[0]
    distances2 = []
    for sign in (1, -1):
        delta = (F(1, 4) + y[1] - x[1], sign * y[2] - x[2], sign * y[3] - x[3])
        distances2.append(sum(z * z for z in delta))
    assert distances2 == [F(1, 16), F(3, 8)]
    # On all eight local coordinates use radius 1/64. Bound sqrt(3) by 2.
    margin = 6 * F(1, 64)
    assert dt > margin
    assert distances2[0] < (dt - margin) ** 2
    assert distances2[1] > (dt + margin) ** 2
    print(f"Central clocks: squared distances {distances2[0]}, {distances2[1]}, "
          f"squared time gap {dt ** 2}. Ambiguous probability >= {F(1, 32) ** 8}.")


def check_pulses():
    # A's worldline in B's chart. No assertion of simultaneous emission.
    emission = -2
    ticks = [F(i, 8) for i in range(5)]
    for a, b in product(ticks, repeat=2):
        offset, separation = (a - b) / 2, (a + b) / 2
        assert emission + offset + separation == emission + a
        assert emission + separation - offset == emission + b
        for u, v in product(ticks, repeat=2):
            t, x = (u + v) / 2 + offset, (u - v) / 2 + separation
            assert (t + x, t - x) == (u + a, v - b)
    print("Pulse and null-coordinate signs checked for 25 relative placements.")


def check_network():
    # In units of one calibration tick, cyclic offsets from three clocks.
    offset = (F(0), F(2, 5), F(4, 5))
    time = (F(0), F(1, 100), F(2, 100))
    local = tuple(t + c for t, c in zip(time, offset))
    inferred = []
    for i, j in ((0, 1), (1, 2), (2, 0)):
        gap = local[j] - local[i] - round(offset[j] - offset[i])
        assert abs(gap - (time[j] - time[i])) <= F(1, 2)
        inferred.append(gap)
    assert inferred == [F(41, 100), F(41, 100), F(18, 100)]
    assert all(0 < gap < F(1, 2) for gap in inferred)
    print("Three clocks: midpoint cycle, three interval abstentions.")


def check_delay():
    # Relative rest. Each world has (B offset, A->B delay, B->A delay).
    for eta in (F(1, 64), F(1, 32), F(1, 16)):
        worlds = [(0, eta, 0), (eta, 0, eta)]
        for distance in (0, F(1, 4), F(5, 8)):
            signals = [(distance+c+ab, distance-c+ba) for c, ab, ba in worlds]
            assert signals[0] == signals[1]
        # Coincident spatial positions, Y later by eta/2 in local readings.
        gaps = [eta/2-c for c, _, _ in worlds]
        assert gaps[0] > 0 > gaps[1]
    print("Asymmetric delays hide a relative clock shift in both directions.")


def relation_masks(n, row, col):
    """Possible frames by label, at a fixed difference stratum.

    Each bit is a positive-area threshold cell in the n-by-n grid. The
    difference can lie below the cell, above it, or within it. In the last
    case both strict signs occur for a positive area of threshold values.
    """
    future = past = space = 0
    for i, j in product(range(n), repeat=2):
        bit = 1 << (n * i + j)
        if row >= i and col <= j:
            future |= bit
        if row <= i and col >= j:
            past |= bit
        if (row >= i and col >= j) or (row <= i and col <= j):
            space |= bit
    return future, past, space


def check_supports(n=4):
    # h=1/2, F(h)=3/8. Each transformed difference lies below the grid with
    # probability 1/2, in each bin with 3/(8n), or above the grid with 1/8.
    weights = {-1: 4 * n, **dict.fromkeys(range(n), 3), n: n}
    denominator = (8 * n) ** 2
    strata = [
        (*relation_masks(n, row, col), weights[row] * weights[col])
        for row, col in product(weights, repeat=2)
    ]
    assert sum(mass for _, _, _, mass in strata) == denominator
    full = (1 << (n * n)) - 1
    assert all((f | p | s) == full for f, p, s, _ in strata)
    tight = set()
    for support in range(1, full + 1):
        unknown = sum(
            mass for f, p, s, mass in strata
            if bool(f & support) + bool(p & support) + bool(s & support) > 1
        )
        # U >= 2 H sqrt(m) - H^2 m, where H=3/8 and m=area fraction.
        k = support.bit_count()
        lhs = (unknown + 9 * k) ** 2
        rhs = (48 * n) ** 2 * k
        assert lhs >= rhs, (support, unknown)
        if lhs == rhs:
            tight.add(support)
        if k == 1:
            assert F(unknown, denominator) == 1 - (1 - F(3, 8 * n)) ** 2
    squares = {
        sum(1 << (n * i + j)
            for i in range(row, row + width) for j in range(col, col + width))
        for width in range(1, n + 1)
        for row, col in product(range(n + 1 - width), repeat=2)
    }
    assert tight == squares
    print(f"Checked {full:,} nonempty supports, {len(tight)} tight (all squares).")
    print(f"{n} bins per reception: worst-case unknown {1 - (1 - F(3, 8*n)) ** 2}.")


if __name__ == "__main__":
    check_rotation()
    check_pulses()
    check_network()
    check_delay()
    check_supports()
