"""A16.2. Exhaustive finite controls for finite_return.md. Python 3.10+."""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import permutations, product
from math import lcm


def cycles():
    count = 0
    for n in range(1, 9):
        biggest = 0
        for perm in permutations(range(n)):
            count += 1
            order = 1
            for start in range(n):
                x = start
                for t in range(1, n+1):
                    x = perm[x]
                    if x == start:
                        order = lcm(order, t)
                        break
                else:
                    raise AssertionError("no return")
            assert lcm(*range(1, n+1)) % order == 0
            biggest = max(biggest, order)
        if n == 8:
            assert biggest == 15
    print(count, "permutations through N=8; largest N=8 order", biggest)


def phase_control():
    # Cyclic 00010111 hits all length-three windows, but the fourth bit is fixed.
    tape = "00010111"
    for n in range(1, 13):
        counts = Counter((tape*3)[i:i+n] for i in range(8))
        tv = 1-sum(min(F(v, 8), F(1, 2**n)) for v in counts.values())
        assert tv == max(0, 1-F(8, 2**n))
    print("8 phases | TV to fair bits: T<=3 zero, T=12", tv)


def stream(last):
    # Folded delay line in order of arrival. A marker precedes every word.
    ring = deque([(0, True), (0, False)])
    carry = 0
    while len(ring) <= last:
        bit, first = ring.popleft()
        if first and carry:
            # Overflow. The just-written word is zero. The marker takes a
            # longer trip around the enlarged line before normal service.
            assert bit == 0 and not any(x for x, _ in ring)
            length = len(ring)+3
            yield from [0]*length
            ring = deque([(0, True)]+[(0, False)]*(length-1))
            carry = 0
            continue
        carry |= first
        yield bit
        ring.append((bit ^ carry, first))
        carry &= bit


def frontier():
    # A reversible lift on initialized blanks keeps the old inputs.
    # Verify the local XOR gate on EVERY target, including dirty targets.
    def write(x, c, marker, y, z):
        return (x, c, marker, y ^ x ^ (c | marker), z ^ (x & (c | marker)))
    for args in product(range(2), repeat=5):
        assert write(*write(*args)) == args
    data = list(stream(14))
    pos = 0
    for n in range(2, 15, 2):
        for word in range(1 << n):
            assert sum(data[pos+i] << i for i in range(n)) == word
            pos += n
        assert data[pos:pos+n+2] == [0]*(n+2)
        pos += n+2
    assert pos == len(data)
    print("delay line through width 14 | emitted", pos, "bits incl. turnaround zeros")


def predictors():
    # Score +1 for correct, -1 for wrong. Take the worst starting state
    # separately per word. Cauchy bound holds even on arbitrary word subsets.
    n = 10
    words = list(product(range(2), repeat=n))
    total = 0
    for transition in product(range(2), repeat=4):
        for prediction in product(range(2), repeat=2):
            total += 1
            squares = [0, 0]
            envelope = 0
            for w in words:
                scores = []
                for start in (0, 1):
                    q, score = start, 0
                    for bit in w:
                        score += 1 if bit == prediction[q] else -1
                        q = transition[2*q+bit]
                    squares[start] += score*score
                    scores.append(abs(score))
                envelope += max(scores)
            assert squares == [n*(1 << n)]*2
            assert envelope**2 <= 2*n*(1 << (2*n))
    print(total, "two-state predictors | exact score moments at width", n)


def echo():
    # One two-level patch, t coherent copy interactions into clean record bits.
    # Every path has real amplitude +/- 2^(-t/2) from Hadamards.
    # The matrix element for the reverse path is the same real amplitude.
    for t in range(1, 11):
        denom = 1 << t
        signed_paths = {}
        for w in product(range(2), repeat=t):
            sign = (-1)**sum(x*y for x, y in zip(w, w[1:]))
            signed_paths[w] = sign
        assert len(signed_paths) == denom
        assert sum(v*v for w, v in signed_paths.items() if w[-1]) == denom//2
        coherent = sum(F(v*v, denom) for v in signed_paths.values())**2
        erased = sum(F(v**4, denom**2) for v in signed_paths.values())
        assert coherent == 1 and erased == F(1, denom)
    print("full inverse at t=10 | coherent", coherent, "dephased", erased)


if __name__ == "__main__":
    assert __debug__
    cycles()
    phase_control()
    frontier()
    predictors()
    echo()
