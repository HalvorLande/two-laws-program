"""Exploratory finite controls. No finite check proves the eventual statements."""
import itertools
import json
from fractions import Fraction


def readouts(order, cap):
    address = 0
    for t, turn in enumerate(order):
        assert 0 <= address < cap(t) and address <= t
        if turn and address:
            yield t, address - 1
        candidate = address + turn
        address = candidate if candidate < cap(t + 1) else 0


def checks():
    # On a tail with capacity above k+2, k+2 further visits suffice
    # if the cursor has not already passed k+1 and sent k.
    cases = 0
    for caps in itertools.product(range(1, 5), repeat=4):
        def cap(t):
            return caps[t] if t < len(caps) else 6
        for prefix in itertools.product((0, 1), repeat=9):
            order = prefix + (1, 0) * 5
            got = dict(readouts(order, cap))
            visits = [i for i, w in enumerate(order) if i >= 4 and w]
            for k in range(4):
                assert any(j == k and t <= visits[k+1] for t, j in got.items())
            cases += 1

    # Two profiles with the very same peaks. At a recurring reset, a
    # twice-spaced receiver never transmits even the first extra bit.
    s = tuple(int(t % 2 == 0) for t in range(4096))
    low = list(readouts(s, lambda t: 1 if t % 2 == 0 else t+1))
    high = list(readouts(s, lambda t: 1+t.bit_length() if t % 2 == 0 else t+1))
    assert not low and set(range(10)) <= {j for _, j in high}
    # Only checks this cursor. The impossibility for *all* reporters uses
    # another schedule chosen by the proof, and includes the mandatory quotes.

    # Exact test of the independent public random address construction.
    for t in range(1, 11):
        samples = list(itertools.product((0, 1), repeat=t))
        addresses = [bits.index(1) if 1 in bits else None for bits in samples]
        for n in range(t):
            assert Fraction(addresses.count(n), len(samples)) == Fraction(1, 2**(n+1))

    # Recompute the strict wins by scanning all integer holder counts.
    # These inputs are the published bounds in order_replay.md section 4.
    n = 1228
    winners = {}
    for c in (11, 21, 84, 85):
        good = [h for h in range(n+1) if
                all(589*(c*n+bits*h) > gain*c*n
                    for bits, gain in [(1,596), (4,601), (9,608)])]
        assert good == list(range(7*c*n//589+1, n+1))
        winners[c] = min(good, default=None)
    assert winners == {11:161, 21:307, 84:1226, 85:None}
    return dict(cursor_prefix_cases=cases, alternating_steps=len(s),
                repeated_return_extra_addresses=sorted({j for _, j in low}),
                rising_floor_extra_addresses=sorted({j for _, j in high}),
                public_bit_blocks_checked=sum(2**t for t in range(1,11)),
                strict_minimum_holders=winners)


if __name__ == '__main__':
    print(json.dumps(checks(), indent=2, sort_keys=True))
