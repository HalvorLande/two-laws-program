"""Stationary boundary controller of growing reach, on the exact energy shell.

Both endpoint means of the branches, the mixing weight and the feedback
kernel are rational. Physical entropy costs are enclosed via algebraic
bounds on KL, with floating-point displays as independent checks.
Run by filename with Python 3.10+, standard library.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import fsum, log, prod

from history_mixing import local_gates


def ramp(n, k):
    assert 2 <= k <= n
    return [F(2*k-1-i, k-1) if i < k else F(1) for i in range(1, n+1)]


def endpoint(fields):
    """Return the four unnormalized endpoint probabilities without words.

    For field u/v the four integer coefficients are v^3,u v^2,u^2 v,u^3.
    The common denominator cancels in the normalized law.
    """
    n = len(fields)
    dp = [1]+[0]*n
    for field in fields[1:]:
        u, v = field.as_integer_ratio()
        weights = [u**i * v**(3-i) for i in range(4)]
        dp = [sum(dp[j-i]*weights[i] for i in range(min(3, j)+1))
              for j in range(n+1)]
    raw = [fields[0]**i*dp[n-i] for i in range(4)]
    return [x/sum(raw) for x in raw]


def mean(row):
    return sum(i*p for i, p in enumerate(row))


def mix(n, k):
    fields = ramp(n, k)
    up = endpoint(fields)
    down = endpoint([1/f for f in fields])
    assert mean(down) < 1 < mean(up)
    weight = (1-mean(down))/(mean(up)-mean(down))
    p = [weight*x+(1-weight)*y for x, y in zip(up, down)]
    assert sum(p) == mean(p) == 1
    return weight, p


def ceiling(k):
    # Each state has at most 2(k-1) changing neighbors, none outside
    # the controlled segment. The sum of both end masses counts degrees.
    return F(2, 9*(2*k-1))


def local_meter(words, fields, law, gates, k):
    """An alternative controller with a persistent sign selecting a branch.

    Draw a candidate action, read one adjacent pair if needed, and retry
    a rejected candidate. Verify the accepted distribution analytically.
    No infinite loop is simulated. Retries cost time and fresh randomness.
    """
    n = len(fields)
    ids = {x: i for i, x in enumerate(words)}
    w = F(1, len(gates))
    moves = []
    for i in range(k-1):
        for step in (-1, 1):
            ratio = (fields[i]/fields[i+1])**step
            moves.append((i, step, ratio-1))
    pos = sum(d for _, _, d in moves if d > 0)
    neg = sum(-d for _, _, d in moves if d < 0)
    assert 0 < pos <= 1 and 0 < neg <= 1
    new = [F(0)]*len(words)
    for j, x in enumerate(words):
        after = w*sum(law[g[j]] for g in gates)
        accept = 1-w*neg  # no read, no pulse
        for i, step, d in moves:
            a, b = x[i]+step, x[i+1]-step
            possible = 0 <= a <= 3 and 0 <= b <= 3
            if possible and d > 0:
                y = x[:i]+(a, b)+x[i+2:]
                assert law[ids[y]] == law[j]*(1+d)
                new[ids[y]] += law[j]*w*d
                accept += w*d
            elif not possible and d < 0:
                accept -= w*d
        assert accept == after/law[j]
        assert (1-w)/(1+w) <= accept/(1+w*pos) <= 1
        assert w*(pos+neg)/accept <= 2*w/(1-w)
        new[j] += after-sum(w*(law[g[j]]-law[j]) for g in gates
                            if law[g[j]] > law[j])
    assert new == law


def verify(n, k):
    words = [x for x in product(range(4), repeat=n) if sum(x) == n]
    gates = local_gates(words)
    w = F(1, len(gates))
    q = 9*w
    trigger = 2*w/(1-2*w)
    a = ramp(n, k)
    weight, target = mix(n, k)
    up = [prod(t**i for i, t in zip(x, a)) for x in words]
    down = [1/t for t in up]
    u, d = sum(up), sum(down)
    local_meter(words, a, [x/u for x in up], gates, k)
    local_meter(words, [1/t for t in a], [x/d for x in down], gates, k)
    p = [weight*x/u+(1-weight)*y/d for x, y in zip(up, down)]
    assert sum(p) == 1 and min(p) > 0
    assert [sum(y for x, y in zip(words, p) if x[0] == i)
            for i in range(4)] == target
    pt = [w*sum(p[g[i]] for g in gates) for i in range(len(words))]

    # At a charged tick the same observed prefix must give the same
    # distribution over corrections, for EVERY hidden suffix.
    control = {}
    moved = [F(0)]*len(words)
    gross = upper = lower = F(0)
    for i, x in enumerate(words):
        assert pt[i] >= (1-2*w)*p[i]
        choices = {}
        for g in gates:
            j = g[i]
            if p[i] == p[j]:
                continue
            y = words[j]
            assert x[k:] == y[k:] and sum(x[:k]) == sum(y[:k])
            assert abs(p[i]-p[j])*(k-1) <= min(p[i], p[j])
            if p[j] < p[i]:
                continue
            # Correct one edge from its lower to its higher mass.
            flux = w*(p[j]-p[i])
            assert y[:k] not in choices
            choices[y[:k]] = flux/(pt[i]*trigger)
            gross += flux
            moved[j] += flux
            # KL for a transposition is (p_j-p_i) log(p_j/p_i).
            upper += (p[j]-p[i])**2/p[i]
            lower += 2*(p[j]-p[i])**2/(p[i]+p[j])
        assert sum(choices.values()) <= 1
        assert control.setdefault(x[:k], choices) == choices
        moved[i] += pt[i]*(1-trigger*sum(choices.values()))
    assert moved == p
    assert gross/q <= F(2*(k-1), 9*(2*k-1)) < F(1, 9)
    # Full Phi = (sum of transposition KLs - KL(PT||P)/w)/9.
    lower -= sum((x-y)**2/y for x, y in zip(pt, p))/w
    assert 0 < lower <= upper <= 9*ceiling(k)

    def entropy(law):
        return -fsum(float(x)*log(float(x)) for x in law)

    phi = (entropy(pt)-entropy(p))/float(q)
    assert float(lower/9) <= phi <= float(upper/9)
    print(f"  n={n}, k={k}, {len(words)} words, {len(control)} prefixes, "
          f"Phi={phi:.8f}, transfers/local={float(gross/q):.7f}")


def scaling():
    print("   n   k   up weight    mean   p0*p3/(p1*p2)  Phi ceiling")
    for n in (16, 32, 64, 128, 256):
        for k in (n//4, n):
            weight, p = mix(n, k)
            odds = p[0]*p[3]/(p[1]*p[2])
            if n >= 64:
                assert odds > 1
            print(f"{n:4} {k:3} {float(weight):11.7f} {mean(p)!s:>6} "
                  f"{float(odds):15.7f} {float(ceiling(k)):12.8f}")


if __name__ == "__main__":
    for n in range(3, 7):
        for k in range(2, n+1):
            verify(n, k)
    scaling()
