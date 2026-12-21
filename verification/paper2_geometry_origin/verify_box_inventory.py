"""A8.1. Exact controls for the B7 billing, RAC and GHZ claims. Standard library."""
from fractions import Fraction as F
from itertools import product

BITS = (0, 1)


def equality(n):
    count = 0
    for x, y in product(product(BITS, repeat=n), repeat=2):
        for masks in product(BITS, repeat=2*(n-1)):
            # Fresh fair Alice outputs, independent of inputs and one another.
            stream = iter(masks)
            shares = [(1 ^ a, b) for a, b in zip(x, y)]
            while len(shares) > 1:
                after = []
                for i in range(0, len(shares)-1, 2):
                    (a, b), (c, d) = shares[i:i+2]
                    p, q = next(stream), next(stream)
                    after.append(((a & c) ^ p ^ q,
                                  (b & d) ^ (p ^ (a & d)) ^ (q ^ (c & b))))
                if len(shares) % 2:
                    after.append(shares[-1])
                shares = after
            assert next(stream, None) is None
            a, b = shares[0]
            assert a ^ b == int(x == y)
            count += 1
    assert count == 2**(4*n-2)
    return count


def entropy_drop(z, terms=10):
    # Natural units. F(z) = ln(2) - h((1+z)/2).
    # Positive series with a geometric majorant on the omitted tail.
    assert 0 <= z < 1
    s = sum(z**(2*j)/(2*j*(2*j-1)) for j in range(1, terms+1))
    return s, s+z**(2*terms+2)/((2*terms+2)*(2*terms+1)*(1-z*z))


def log_two(m=16):
    t = F(1, 3)
    s = sum(2*t**(2*j+1)/(2*j+1) for j in range(m))
    return s, s+2*t**(2*m+1)/((2*m+1)*(1-t*t))


def first_tree(e, limit):
    low, high = log_two()
    for k in range(1, limit+1):
        a, b = entropy_drop(e**k)
        if 2**k*a > high:
            return k
        assert 2**k*b < low, "increase interval precision"
    return None


def rac():
    for e, depth in ((F(4, 5), 1), (F(3, 4), 3), (F(18, 25), 10),
                     (F(71, 100), 40), (F(177, 250), None)):
        k = first_tree(e, 40)
        print("tree", e, "first through depth 40:", k)
        assert k == depth
    e = F(177, 250)
    assert 2*e**2 > 1
    k = first_tree(e, 200)
    assert k and k > 40
    print("tree", e, "certified first depth", k, "boxes", 2**k-1)
    # The weaker link changes the capacity benchmark. One noisy PR box.
    # Inputs (u,v), choice y. Alice sends u xor p. Decode with Bob's q.
    for e in (F(18, 25), F(177, 250)):
        delta = F(1, 16)
        for u, v, y in product(BITS, repeat=3):
            bias = 0
            for p, error, flip in product(BITS, repeat=3):
                q = p ^ ((u ^ v) & y) ^ error
                answer = u ^ p ^ flip ^ q
                prob = (1+(-1)**error*e)*(1+(-1)**flip*delta)/8
                bias += prob*(-1)**(answer ^ (u, v)[y])
            assert bias == e*delta
        lo, _ = entropy_drop(e*delta)
        _, hi = entropy_drop(delta)
        assert 2*lo > hi
        print("one noisy channel, one box", e, "positive IC excess (nats) >", float(2*lo-hi)*0.999)


def ghz():
    # Integer numerator of a real, normalized three-rebit state (divide by 2).
    state = (1, 0, 0, -1, 0, -1, -1, 0)
    assert sum(v*v for v in state) == 4
    for a, b in product(BITS, repeat=2):
        c = a ^ b
        target = a | b
        flip = 4*a+2*b+c  # setting zero measures Z, setting one measures X
        for basis in range(8):
            parity = (basis & (7 ^ flip)).bit_count() % 2
            assert (-1)**parity*state[basis] == (-1)**target*state[basis ^ flip]
        # One classical bit A -> B, Carol silent. Or a single PR box.
        message = a
        assert (0 ^ (message | b) ^ 0) == target
        for p in BITS:
            q = p ^ (a & b)
            assert ((a ^ p) ^ (b ^ q) ^ 0) == target
    print("GHZ 4/4 separately: real Z/X, one directed bit, one PR box")


if __name__ == "__main__":
    print("EQ input/mask paths", [equality(n) for n in (2, 3, 4)])
    rac()
    ghz()
