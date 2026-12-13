"""Order tariffs and routing optima from order_replay.md. Standard library."""
from fractions import Fraction
from itertools import permutations
from math import gcd

from verify_routing import radius_floor, volume


def compose(f, g):
    return tuple(f[i] for i in g)


def inverse(f):
    back = [-1]*len(f)
    for x, y in enumerate(f):
        back[y] = x
    assert min(back) >= 0
    return tuple(back)


def cyclic(n):
    return tuple((i+1) % n for i in range(n))


def commutator(f, g):
    return compose(compose(f, g), inverse(compose(g, f)))


def derived(f, g):
    """Normal closure of the one commutator in the two-generator group."""
    c = commutator(f, g)
    conjugates = [c]
    for p in conjugates:
        for y in f, g:
            z = compose(compose(y, p), inverse(y))
            if z not in conjugates:
                conjugates.append(z)
    subgroup = {tuple(range(len(f)))}
    todo = list(subgroup)
    for x in todo:
        for y in conjugates:
            z = compose(x, y)
            if z not in subgroup:
                subgroup.add(z)
                todo.append(z)
    return subgroup


def delivery_and_repair(f, quotient):
    """All-pairs diameter and the largest within-orbit distance."""
    n = len(f)
    back = inverse(f)
    nbr = [((x-1) % n, (x+1) % n, f[x], back[x]) for x in range(n)]
    assert n % quotient == 0
    worst = repair = 0
    for start in range(n):
        seen = [start]
        d = [-1]*n
        d[start] = 0
        for x in seen:
            for y in nbr[x]:
                if d[y] == -1:
                    d[y] = d[x]+1
                    seen.append(y)
        assert len(seen) == n
        worst = max(worst, d[seen[-1]])
        repair = max(repair, max(d[start % quotient::quotient]))
    return worst, repair


def all_source_diameter(f):
    return delivery_and_repair(f, 1)[0]


def crt_diameter(p, perm, a):
    """s adds one on both factors. f acts by perm on four rows and adds a.

    Translations of the p-coordinate are graph symmetries. Search from
    column zero of each of the four rows, using bitsets of reached columns.
    """
    mask = (1 << p)-1

    def shift(m, d):
        return ((m << d) & mask) | (m >> (p-d))

    worst = 0
    for x in range(4):
        rows = [0]*4
        rows[x] = 1
        depth = 0
        while any(m != mask for m in rows):
            nxt = rows.copy()
            for i, m in enumerate(rows):
                nxt[(i+1) % 4] |= shift(m, 1)
                nxt[(i-1) % 4] |= shift(m, p-1)
                nxt[perm[i]] |= shift(m, a)
                nxt[i] |= shift(rows[perm[i]], p-a)
            rows = nxt
            depth += 1
        worst = max(worst, depth)
    return worst


def lift(p, perm, a):
    index = {(x % 4, x % p): x for x in range(4*p)}
    return tuple(index[perm[x % 4], (x+a) % p] for x in range(4*p))


def low_storage(p):
    """All calls with |G'| < p, via the reduction proved in the note."""
    assert p > 12 and all(p % j for j in range(2, p))
    cycle = cyclic(4)
    optimal = {}
    for perm in permutations(range(4)):
        group = derived(perm, cycle)
        c = commutator(perm, cycle)
        central = all(compose(h, c) == compose(c, h) for h in (cycle, perm))
        assert len(group) in (1, 2, 12) and central == (len(group) <= 2)
        # No symmetry pruning. The complete family has 24*p calls.
        for a in range(p):
            d = crt_diameter(p, perm, a)
            k = len(group)
            if k not in optimal or d < optimal[k][0]:
                optimal[k] = d, perm, a
    for d, perm, a in optimal.values():
        assert all_source_diameter(lift(p, perm, a)) == d
    print(f"n={4*p}, {24*p} low-storage calls; best (D, permutation, shift) "
          f"by derived order: {optimal}")
    return {k: entry[0] for k, entry in optimal.items()}


def test_prices():
    assert low_storage(241) == {1: 22, 2: 16, 12: 12}
    assert low_storage(307) == {1: 25, 2: 18, 12: 13}
    assert 2*3**5-1 < 964 < 1228  # any four-neighbor diameter is at least six

    # Score = gain / (calls + price * extra bits). At least two calls
    # give at most (D0-1)/2, less than the zero-bit single in both cases.
    def score(gain, bits, price):
        return gain / (1 + bits*price)

    price = Fraction(1, 100)
    assert score(466, 1, price) > max(460, score(470, 4, price),
                                      score(476, 8, price), Fraction(481, 2))
    left, right = Fraction(5, 1783), Fraction(7, 589)
    assert score(596, 1, left) == score(601, 4, left) > score(608, 9, left)
    assert score(596, 1, right) == 589 > score(601, 4, right)
    assert 589 > Fraction(613, 2) and 32 > 25
    four = Fraction(7, 2977)
    assert four < left < right
    assert score(601, 4, four) == score(608, 9, four)
    cheap = Fraction(3, 2993)
    assert cheap < four and score(604, 9, cheap) == score(601, 4, cheap)
    # Endpoint pricing permits a noncentral tie at the same one-bit charge.
    price = Fraction(1, 90)
    assert radius_floor(307, 2) == 12
    assert score(596, 1, price) > max(589, score(602, 2, price), score(608, 9, price))
    assert right > price > Fraction(1, 100) > left > Fraction(1, 400) > four
    assert Fraction(1, 50) > right and Fraction(1, 2000) < cheap
    for p, expected in ((241, 9), (307, 10)):
        n = 4*p
        fast = tuple((5*x+2) % n for x in range(n))
        assert all_source_diameter(fast) == expected
        assert n//gcd(n, 5-1) == p and 4**2 % n != 0
    print(f"n=1228, one-bit phase strictly optimal for {left} < price < {right}.")

def rank_of_rotations(mask, n):
    pivots = {}
    for _ in range(n):
        row = mask
        while row:
            j = row.bit_length()-1
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
        mask = (mask >> 1) | ((mask & 1) << (n-1))
    return len(pivots)


def central_call(r):
    half = 2*(r*r-r+1)
    return tuple(((1+half)*x+r*r) % (2*half) for x in range(2*half))


def test_central():
    for r in range(4, 22, 2):
        f = central_call(r)
        n, half = len(f), len(f)//2
        s = cyclic(n)
        z = commutator(f, s)
        assert all(y == (x+half) % n for x, y in enumerate(z))
        assert compose(f, z) == compose(z, f)
        assert all(len({x, y, s[x], prev, rev}) == 5
                   for x, (y, prev, rev) in enumerate(zip(f, inverse(s), inverse(f))))
        assert volume(2, r-1) == half-1
        assert radius_floor(half, 2) == r == all_source_diameter(f)

    # Identical endpoint bill, large separation on an arbitrary late site.
    f = central_call(18)
    n, half = len(f), len(f)//2
    perturbed = tuple((y + half*(x % half == 0)) % n for x, y in enumerate(f))
    z = commutator(perturbed, cyclic(n))
    assert all((y-x) % half == 0 for x, y in enumerate(z))
    assert compose(z, cyclic(n)) != compose(cyclic(n), z)
    assert all_source_diameter(perturbed) == 18
    flips = sum(1 << i for i in range(half) if z[i] != i)
    assert flips.bit_count() == half-2
    assert rank_of_rotations(flips, half) == 612
    print("Central diameter family R=4,6,...,20 passed. "
          "Perturbed call on 1228: D=18, endpoint 1 bit, late site 612 bits.")


def test_correction():
    # Quotients follow respectively from commutation, central half-turn,
    # transitive derived row group, and the shift-by-four commutator.
    p = 307
    n = 4*p
    perm = (0, 2, 3, 1)
    assert len({w[0] for w in derived(perm, cyclic(4))}) == 4
    offers = [(lift(p, (0, 1, 2, 3), 85), n),
              (central_call(18), 2*p),
              (lift(p, perm, 21), p),
              (tuple((5*x+2) % n for x in range(n)), 4)]
    costs = [delivery_and_repair(f, g) for f, g in offers]
    assert costs == [(25, 0), (18, 4), (13, 4), (10, 9)]
    assert 2*3**3-1 < p and 3*volume(1, 25) < p
    # At four hops, even an unpriced arbitrary permutation has at most
    # four sites in a derived orbit since that orbit divides 4*p.
    assert 2*3**4-1 < p and radius_floor(p, 2) == 12
    print(f"(Delivery, live correction) on {n}: {costs}")


def test_replay():
    # All words on two positive letters, grouping by their public counts.
    for n, u, v in ((9, 4, 1), (16, 5, 3), (25, 6, 2), (52, 27, 16)):
        s = cyclic(n)
        f = tuple((u*x+v) % n for x in range(n))
        order = n // gcd(u-1, n)
        assert (u-1)**2 % n == 0 and len(derived(f, s)) == order
        layer = {0: {tuple(range(n))}}
        for total in range(13):
            new = {}
            for a, effects in layer.items():
                assert len(effects) == min(order, a*(total-a)+1)
                for w in effects:
                    new.setdefault(a, set()).add(compose(f, w))
                    new.setdefault(a+1, set()).add(compose(s, w))
            layer = new

    # All second calls on four sites. Saturate the derived subgroup with a
    # single common signed histogram, and check one-origin orbit collapse.
    s = cyclic(4)
    for f in permutations(range(4)):
        k = derived(f, s)
        letters = (s, inverse(s), f, inverse(f))
        layer = {(0, 0, 0, 0): {tuple(range(4))}}
        attained = False
        for _ in range(17):
            new = {}
            for counts, effects in layer.items():
                assert len(effects) <= len(k)
                if len(effects) == len(k):
                    assert len({w[0] for w in effects}) == len({w[0] for w in k})
                    attained = True
                    break
                for i, gen in enumerate(letters):
                    updated = tuple(a+(i == j) for j, a in enumerate(counts))
                    new.setdefault(updated, set()).update(compose(gen, w) for w in effects)
            if attained:
                break
            layer = new
        assert attained
    print("Central inversion formula and 24 signed replay saturation checks passed.")


if __name__ == "__main__":
    test_replay()
    test_central()
    test_correction()
    test_prices()
