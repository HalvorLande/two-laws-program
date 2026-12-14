"""Exact checks for one-bit monitoring and the adaptive access bound.

Run from this directory or by filename. ENV, sign, and the instrument
noise are shared with refresh_feedback.py. The recorder can observe a
ticket after the delayed prediction has been scored. No feedback pulse.
All rates are per attempted exchange, including idle tickets.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product

from refresh_feedback import (DISTURB, ENV, ERROR, FLIP, LEVELS, RHO, TARGET,
                              bit, law, sign)


def blind_bounds():
    """Overgrant the final bit access to the entire block transcript.

    Each initial point-pair has the SAME memory. The two possible words
    follow the same permutations. For each final acceptance set and pair
    of final words, let the encoder choose its more favorable output bit.
    This maximizes TV over all such block encoders for that input pair.
    """
    pairs = tuple(permutations(LEVELS, 2))
    action = [[pairs.index((g[i], g[j])) for g in ENV] for i, j in pairs]
    tests = list(product((0, 1), repeat=4))
    scores = {tuple(max(a[i]-a[j], b[i]-b[j]) for i, j in pairs)
              for a, b in product(tests, repeat=2)}
    assert len(tests)**2 == 256 and len(scores) == 120
    rows = [[int(i == j) for j in pairs] for i in pairs]
    bounds = []
    for h in range(1, 10):
        # Every ticket here is its own inverse.
        rows = [[sum(v[k] for k in src) for src in action] for v in rows]
        den = len(ENV)**h
        assert all(sum(v) == den for v in rows)
        best = max(sum(x*y for x, y in zip(v, f, strict=True))
                   for v, f in product(rows, scores))
        bounds.append(F(best, den))
    assert bounds[:3] == [1, 1, F(31, 32)]
    assert bounds[-1] == F(11539, 16384)
    print("Blind TV bounds over 12 point-pairs and 256 tests, h=1..9:",
          " ".join(map(str, bounds)))
    assert 9/(1-bounds[-1]) < 31
    return bounds


def joint(a):
    """Uniform physical levels, balanced pointer, correlation a."""
    return {(i, r): (1+r*sign(i)*a)/8 for i, r in product(LEVELS, (-1, 1))}


def score(p):
    """Check fixed mean in each slice, even after the independent delay."""
    a = sum(m*r*sign(i) for (i, r), m in p.items())
    assert all(p[k] == v for k, v in joint(a).items())
    for r in (-1, 1):
        pop = tuple(2*p[i, r] for i in LEVELS)
        assert pop == law(r*a) and sum(pop) == 1
        assert sum(i*pop[i] for i in LEVELS) == F(3, 2)
    assert sum(abs(m-F(1, 8)) for m in p.values())/2 == abs(a)/2
    return a


def step(p, policy, wrong, disturb):
    """Apply a ticket, score the old bit, then decide on a measurement.

    policy[g] is the probability of using the meter on that ticket.
    A measurement overwrites the old bit. FLIP occurs after sensing.
    """
    delayed, new = defaultdict(F), defaultdict(F)
    for (i, r), m in p.items():
        for g, rate in zip(ENV, policy, strict=True):
            j = g[i]
            delayed[j, r] += m/4
            new[j, r] += m*(1-rate)/4
            for (err, w), (hit, d) in product(bit(wrong), bit(disturb)):
                y = (-1)**err*sign(j)
                new[FLIP[j] if hit else j, y] += m*rate*w*d/4
    return delayed, new


def monitoring():
    # The end transpositions take sign to complementary, orthogonal
    # partitions. On either such ticket an old sign is uninformative.
    crosses = tuple(any(sign(i) != sign(g[i]) for i in LEVELS) for g in ENV)
    assert crosses == (False, True, False, True)
    for g, cross in zip(ENV, crosses, strict=True):
        assert sum(sign(i)*sign(g[i]) for i in LEVELS) == (0 if cross else 4)

    for wrong, disturb in ((F(0), F(0)), (ERROR, DISTURB), (ERROR, F(0))):
        c = (1-2*wrong)*(1-2*disturb)
        for j, selective in product(range(33), (False, True)):
            rate = F(j, 64 if selective else 32)
            policy = (tuple(2*rate*int(b) for b in crosses) if selective
                      else (rate,)*4)
            assert sum(policy)/4 == rate
            keep = RHO if selective else RHO*(1-rate)
            stationary = c*rate/(1-keep)
            for a in (F(0), F(1), F(-1, 3), stationary):
                delayed, new = step(joint(a), policy, wrong, disturb)
                assert score(delayed) == RHO*a
                assert score(new) == keep*a+c*rate
            assert (stationary > 0) == (rate > 0)
            if selective:
                assert RHO*stationary == c*rate
            else:
                assert RHO*stationary == c*rate/(1+rate)
        iid = TARGET/(c-TARGET)
        aimed = TARGET/c
        assert aimed <= F(1, 2)
        print(f"Meter fidelity factor {c}, delayed target {TARGET}, "
              f"iid rate {iid}, crossing-only rate {aimed}")

    p = joint(F(1))
    for h in range(1, 17):
        _, p = step(p, (F(0),)*4, ERROR, DISTURB)
        assert score(p) == RHO**h


def perfect():
    """Minimum *current* perfect tracking cost, given perfect prior bit.

    A code that has zero previous error is the sign up to relabeling.
    For the ideal symmetric slice, enumerate deterministic read decisions
    on (ticket, old bit), allowing the optimal no-read guess on each cell.
    """
    costs = []
    for g, old in product(ENV, (-1, 1)):
        p = sum(sign(g[i]) == 1 for i in LEVELS if sign(i) == old)
        costs.append(F(min(p, 2-p), 2))
    assert sorted(costs) == [0]*4 + [F(1, 2)]*4
    decisions = list(product((0, 1), repeat=8))
    assert min(F(sum(d), 8) for d in decisions
               if all(active or not loss for active, loss in zip(d, costs))) == F(1, 2)
    # Fixed injected fidelity c makes conditional predictor correlation
    # after sensing at most c on a crossing. Here we test the ideal case.
    for d in decisions:
        rate = F(sum(d), 8)
        error = sum((1-b)*p for b, p in zip(d, costs))/8
        assert error >= (F(1, 2)-rate)/2
    print("Minimum ideal read rate for exact current sign = 1/2.")


if __name__ == "__main__":
    blind_bounds()
    monitoring()
    perfect()
    print("One-bit predictions checked before any fresh access, including washout.")
