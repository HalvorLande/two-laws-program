"""Exact old-answer recovery and common sensor failures on the same clock.

A ticket is public. The only physical measurement during maintenance of
the optimum code is the one-bit sign at the named cell. We separately
charge one ticket-dependent binary measurement during setup. The final
decoder is allowed the word and memory, not the history.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product

from refresh_feedback import ENV, ERROR, LEVELS, RHO, bit, sign
from refresh_tracking import blind_bounds


Z = tuple(map(sign, LEVELS))
HALF = (1, 1, -1, -1)


def canon(m):
    return tuple(x*m[0] for x in m)


def correction(m, n, g):
    return tuple(m[i]*n[g[i]] for i in LEVELS)


def mask_clock():
    # Up to complement there are seven nonconstant binary partitions.
    masks = [m for m in product((1, -1), repeat=4)
             if m[0] == 1 and min(m) < 0]
    weights = {}
    for m, n in product(masks, repeat=2):
        blind = 0
        for g in ENV:
            delta = correction(m, n, g)
            free = len(set(delta)) == 1
            assert free == (m == canon(tuple(n[g[i]] for i in LEVELS)))
            # Test both memory states, both possible output bits and
            # every word for the same incoming memory and ticket.
            for r in (-1, 1):
                feasible = any(all(r*m[i] == y*n[g[i]] for i in LEVELS)
                               for y in (-1, 1))
                assert feasible == free
            blind += free
        weights[m, n] = F(blind, len(ENV))
    assert len(weights) == 49
    assert all(weights[m, n] == weights[n, m] for m, n in weights)
    assert all(sum(weights[m, n] for n in masks) == 1 for m in masks)
    assert max(weights.values()) == weights[HALF, HALF] == F(3, 4)
    assert weights[Z, Z] == F(1, 2)
    for j, g in enumerate(ENV):
        assert correction(HALF, HALF, g) == (Z if j == 2 else (1,)*4)
    print("49 ordered mask transitions checked. Minimum exact rate without "
          "a memory-only copy = 1/4, fixed outer mask rate = 1/2.")


def setup():
    # B is the initial outer sign. Only the current level and the
    # involutive ticket are needed to read the one setup bit.
    p = defaultdict(F)
    for i, g in product(LEVELS, ENV):
        b, j = sign(i), g[i]
        r = sign(g[j])*HALF[j]
        p[b, j, r] += F(1, 16)
    assert len(p) == 8
    assert all((b, i, b*HALF[i]) in p for b, i in product((-1, 1), LEVELS))
    assert all(r*HALF[i] == b for b, i, r in p)
    return p


def step(p, error):
    out = defaultdict(F)
    charge = F(0)
    for (b, i, r), mass in p.items():
        for k, g in enumerate(ENV):
            j = g[i]
            if k == 2:
                charge += mass/4
                for wrong, prob in bit(error):
                    out[b, j, r*sign(j)*(-1)**wrong] += mass*prob/4
            else:
                out[b, j, r] += mass/4
    assert charge == F(1, 4) and sum(out.values()) == 1
    return out


def guess(p, keep):
    """Bayes guess of the initial answer, with the retained variables."""
    rows = defaultdict(lambda: defaultdict(F))
    for (b, i, r), mass in p.items():
        rows[keep(i, r)][b] += mass
    return sum(max(row.values()) for row in rows.values())


def chain(error):
    p = setup()
    for t in range(1, 66):
        g = guess(p, lambda i, r: (i, r))
        h = guess(p, lambda i, r: r)
        x = guess(p, lambda i, r: i)
        # Check that the proposed noisy decoder is still optimal against
        # *all* decoding rules, including ones that ignore the memory.
        actual = sum(m for (b, i, r), m in p.items() if r*HALF[i] == b)
        assert g == actual == (1+(1-error/2)**(t-1))/2
        assert h == F(1, 2) and x == (1+RHO**t)/2
        assert all(sum(m for (b, i, r), m in p.items() if i == j) == F(1, 4)
                   for j in LEVELS)
        if not error:
            # Guessing B stays perfect while the current physical word
            # becomes indistinguishable from U even given the pointer.
            tv = sum(abs(p.get((r*HALF[i], i, r), F(0))-F(1, 8))
                     for i, r in product(LEVELS, (-1, 1)))/2
            assert tv == RHO**t/2
        p = step(p, error)
    print(f"After 64 maintenance ticks with error {error}, "
          f"Pguess(B|word,memory)={float(g):.8f}, Pguess(B|memory)={h}.")


def noisy_bound():
    # A binary symmetric channel is a mixture of perfect and fair output.
    delta = 2*ERROR
    for actual, report in product((-1, 1), repeat=2):
        assert (1-ERROR if actual == report else ERROR) == (
            (1-delta)*(actual == report) + delta/2)
    q = blind_bounds()[2]
    factor = delta**3*(1-q)
    assert factor == F(1, 2048)
    area = F(3, 2)/factor
    assert area == 3072
    # In the simple imperfect mask protocol, the exact infinite sum
    # starts after the setup read and is much smaller.
    assert 1/ERROR == 8 < area
    print(f"Universal cumulative extra guessing advantage <= {area} "
          "after setup. Noisy half-mask protocol gives 8.")


if __name__ == "__main__":
    mask_clock()
    chain(F(0))
    chain(ERROR)
    noisy_bound()
