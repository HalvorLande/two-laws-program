"""Which swaps test a Gibbs law? Exact iid controls for three levels.

Python 3.10+, standard library. Probabilities here are those of individual
ordered words, not of the union of words with given occupation numbers.
Swaps are required to leave the reference probabilities unchanged. Simply
permitting a reversible move would not impose that requirement.

An extra condition closes the irrational gap. Fix a positive energy window
and require the absolute log probability ratio of any two equal-length
words in that window to stay bounded independently of length. Partition
the fractional parts of j*alpha into bins narrower than the window. In
one bin there are indices arbitrarily far apart. Their differences b give
integers a with |a-b*alpha| inside the window. Comparing a unit energies
to b high ones, padded with zeroes, bounds

    |a log(p1/p0) - b log(p2/p0)|.

Divide by b and take b to infinity to get the Gibbs relation. Conversely
Gibbs weights satisfy the bound for either sign of inverse temperature.
This argument assumes strictly positive probabilities. It imposes a new
constraint on near exchanges, separate from exact swap invariance.
"""

from fractions import Fraction as F
from itertools import combinations
from math import gcd


def counts(n):
    """Represent all words by counts of the unit and high energy entries."""
    for i in range(n+1):
        for j in range(n+1-i):
            yield i, j


def weight(n, i, j, w):
    # The common denominator sum(w)**n cancels in comparisons.
    return w[0]**(n-i-j) * w[1]**i * w[2]**j


P = (6, 3, 2)


def invariant(n, a, b, w):
    """Check every equal-energy transposition on n copies, E=(0,1,a/b)."""
    shells = {}
    for i, j in counts(n):
        e = b*i+a*j
        value = weight(n, i, j, w)
        if shells.setdefault(e, value) != value:
            return False
    return True


def rational():
    # A count change must be a multiple of (a-b,-a,b). The first
    # nontrivial test compares a unit entries to b high and a-b zeroes.
    tested = 0
    for a in range(2, 19):
        for b in range(1, a):
            if gcd(a, b) != 1:
                continue
            assert P[1]**a != P[0]**(a-b)*P[2]**b
            for n in range(1, 2*a+1):
                assert invariant(n, a, b, P) == (n < a)
                # Both signs of inverse temperature pass the same tests.
                assert invariant(n, a, b, (2**a, 2**(a-b), 1))
                assert invariant(n, a, b, (1, 2**b, 2**a))
            tested += 1
    print(f"{tested} reduced high energies a/b through a=18, "
          "first nontrivial swap at a copies (at m for integer m).")


def sign(a, b):
    """Exact sign of a + b sqrt(2) over the rationals."""
    if a < 0:
        return -sign(-a, -b)
    if b >= 0:
        return int(a+b > 0)
    assert a*a != 2*b*b
    return 1 if a*a > 2*b*b else -1


def irrational():
    # At E=(0,1,sqrt(2)), resonance would require a^2=2 b^2 for
    # nonzero integer count differences. No number of copies supplies it.
    assert all(sign(i, j) != 0 for i in range(-64, 65)
               for j in range(-64, 65) if i or j)
    # P is non-Gibbs: 2^sqrt(2) < 2^(3/2) < 3.
    assert sign(3, -2) > 0 and 2**3 < 3**2

    # Stronger control. Distinct word probabilities for P are 1-Lipschitz
    # in total energy at every copy number. Below n=4 check directly.
    for n in range(1, 4):
        for (i, j), (k, l) in combinations(counts(n), 2):
            a, b = i-k, j-l
            s = sign(a, b)
            delta = F(abs(weight(n, i, j, P)-weight(n, k, l, P)), sum(P)**n)
            assert sign(s*a-delta, s*b) >= 0
    # |a+b sqrt(2)| >= 1/|a-b sqrt(2)| > 2/(5n) by integer norm.
    # n*max(P/sum(P))**n decreases from n=4 onward by the ratio bound.
    peak = F(max(P), sum(P))
    assert 4*peak**4 < F(2, 5) and F(5, 4)*peak < 1
    print("Irrational spectrum: non-Gibbs P passes every exact swap "
          "and absolute probability continuity.")


def near_exchange():
    # (1 + sqrt(2))^k = a + b sqrt(2). Even k gives
    # 0 < a-b sqrt(2) = 1/(a+b sqrt(2)) < 1/a.
    # Compare a ones against b high entries padded with a-b zeroes.
    a, b = 1, 0
    # At every even step a/b <= 3/2, hence ratio >= (9/8)^(b/2).
    # Meanwhile b grows unboundedly by the recurrence below.
    assert 3**2 > 2**3
    print("  copies   high entries   energy gap   probability ratio lower bound")
    for k in range(1, 9):
        a, b = a+2*b, a+b
        assert a*a-2*b*b == (-1)**k
        if k % 2:
            continue
        assert 0 < sign(a, -b) and sign(F(1, a)-a, b) > 0
        hi, lo = weight(a, a, 0, P), weight(a, 0, b, P)
        assert 2*a <= 3*b
        assert hi > lo and F(hi, lo) == F(3**b, 2**a)
        # Swapping these two word weights strictly lowers mean energy.
        # The absolute change is small although their ratio diverges.
        assert sign(a-F(hi-lo, sum(P)**a), -b) > 0
        power = (3**b).bit_length()-1-a
        assert hi > lo*2**power
        print(f"  {a:6}   {b:12}   < 1/{a:<6}    > 2^{power}")
    # A Gibbs state with beta=log(2) instead has ratio 2^(-energy gap),
    # strictly between 1/2 and 1. No equality is imposed off resonance.
    assert sign(1-a, b) > 0


if __name__ == "__main__":
    rational()
    irrational()
    near_exchange()
