"""Integer-amplitude echo and reset controls. Python 3.10+, standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt


def circuit(x, t, inverse=False):
    # Omit one factor 1/sqrt(2) per tick. System occupies the top bit.
    n = 1 << t
    y = list(x)
    for j in (range(t) if inverse else reversed(range(t))):
        def cnot(v):
            return v[:n] + [v[n+(i ^ (1 << j))] for i in range(n)]

        if inverse:
            y = cnot(y)
        y = ([y[i]+y[n+i] for i in range(n)] +
             [y[i]-y[n+i] for i in range(n)])
        if not inverse:
            y = cnot(y)
    return y


def check(t, summary):
    n = 1 << t
    psi = circuit([1]+[0]*(2*n-1), t)
    assert sum(a*a for a in psi) == n
    counts = Counter(summary)
    assert sum(counts.values()) == n
    numerator = 0
    for c, size in counts.items():
        branch = [amp if summary[i % n] == c else 0 for i, amp in enumerate(psi)]
        assert sum(v*v for v in branch) == size
        back = circuit(branch, t, inverse=True)
        assert back[0] == size and sum(v*v for v in back) == n*size
        numerator += back[0]**2
        # No reset: applying U again simply restores the original branch.
        assert circuit(back, t) == [n*v for v in branch]
        # Controlled reflection on work maps this normalized branch to blank.
        # For non-square size use the analytic Householder construction in the note.
        m = isqrt(size)
        if m*m == size:
            target = [m]+[0]*(2*n-1)
            u = [x-y for x, y in zip(branch, target)]
            if any(u):
                den = sum(v*v for v in u)
                def reflect(x):
                    coef = F(2*sum(v*w for v, w in zip(x, u)), den)
                    return [v-coef*w for v, w in zip(x, u)]
                assert reflect(branch) == target and reflect(target) == branch
    assert numerator == sum(v*v for v in counts.values())
    r = len(counts)
    assert numerator*r >= n*n
    assert (numerator*r == n*n) == (len(set(counts.values())) == 1)
    return F(numerator, n*n)


def coarse():
    cases = 0
    for t in range(1, 9):
        n = 1 << t
        for k in range(t+1):
            result = check(t, [x >> (t-k) for x in range(n)])
            assert result == F(1, 2**k)
        assert check(t, [x.bit_count() % 2 for x in range(n)]) == F(1, 2)
    for t, width in [(1, 2), (2, 4), (3, 2)]:
        for f in product(range(width), repeat=2**t):
            check(t, f)
            cases += 1
    rare = check(6, [0]*63 + [1])
    assert rare == F(1985, 2048)
    print(cases, "maps | balanced prefixes and parity through T=8 | rare bit", rare)


def access():
    t, n = 6, 64
    # Work basis (s,r) on full-copy branch c equals (c mod 2,c).
    # For each fixed c, XOR is a permutation of the whole work basis.
    for c in range(n):
        mask = n*(c & 1)+c
        outputs = [w ^ mask for w in range(2*n)]
        assert outputs[mask] == 0 and sorted(outputs) == list(range(2*n))
        assert all(outputs[outputs[i]] == i for i in range(2*n))
    # With access to only the high bits the rest must go to garbage.
    for b in range(t+1):
        m = 1 << (t-b)
        pairs = {(x // m, x % m) for x in range(n)}
        assert len(pairs) == n
        assert max(Counter(v for v, _ in pairs).values()) == m
        if m > 1:
            assert len({(v, w % (m-1)) for v, w in pairs}) < n
    # Exact reset followed by U puts n equal-probability leaves under every c.
    # The first copy was allocated, but no extra blank is used for work reset.
    psi = circuit([1]+[0]*(2*n-1), t)
    weights = [psi[r]**2 + psi[n+r]**2 for r in range(n)]
    joint = Counter()
    for c in range(n):
        for r, w in enumerate(weights):
            joint[c, r] += F(w, n*n)
    assert set(joint.values()) == {F(1, n*n)}
    assert sum(joint[c, c] for c in range(n)) == F(1, n)
    print("full-copy XOR | work reset 1 | fresh measured match 1/64 | inverse then forward match 1")


def seeds():
    tape = "00010111"*3
    first = [tape[i:i+6] for i in range(8)]
    for second in [first, [tape[i+6:i+12] for i in range(8)]]:
        counts = Counter(zip(first, second))
        tv = 1-sum(min(F(v, 8), F(1, 4096)) for v in counts.values())
        assert tv == F(511, 512)
        assert sum(x == y for x, y in counts) == (8 if second == first else 0)
    # A finite seed containing two independent blocks matches the entire two-run law.
    pairs = {(s >> 6, s & 63) for s in range(4096)}
    assert len(pairs) == 4096 and sum(a == b for a, b in pairs) == 64
    print("8 phases TV 511/512 | 4096 preloaded pairs TV 0")


if __name__ == "__main__":
    assert __debug__
    coarse()
    access()
    seeds()
