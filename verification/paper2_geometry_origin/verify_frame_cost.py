"""Exact zero-error message and frame costs. No prior on histories."""
from itertools import permutations, product
from math import comb, factorial


def words(n):
    return tuple(product((0,1),repeat=n))


def audit(n,signed):
    domain = words(n)
    frames = {}
    preimages = {y:set() for y in domain}
    for order in permutations(range(n)):
        for mask in domain if signed else [(0,)*n]:
            outputs = tuple(tuple(x[j]^b for j,b in zip(order,mask))
                            for x in domain)
            assert len(set(outputs)) == len(domain)
            inverse = dict(zip(outputs,domain))
            for y,x in inverse.items():
                assert x == domain[outputs.index(y)]
                preimages[y].add(x)
            key = tuple(inverse[y] for y in domain)
            assert key not in frames
            frames[key] = order,mask
    count = factorial(n)*(2**n if signed else 1)
    assert len(frames) == count
    assert len({frozenset(v) for v in preimages.values()}) == (1 if signed else n+1)
    size = max(map(len,preimages.values()))
    assert size == (2**n if signed else comb(n,n//2))
    for y,xs in preimages.items():
        for x in xs:
            msg = sorted(xs).index(x)
            assert sorted(preimages[y])[msg] == x
    print('signed' if signed else 'plain',n,'bits for one payload / reusable frame:',
          (size-1).bit_length(),(count-1).bit_length())


def histories():
    # One bit at a time, even a three-history system has collisions
    # at every instant but a lossless observation transcript.
    h = ((0,0),(0,1),(1,0))
    assert all(len({x[t] for x in h}) < len(h) for t in (0,1))
    assert len(set(h)) == len(h)
    # Three pairwise compatible histories. When observations split
    # them across both labels there is no operational obstruction.
    menus = ({0,1},{0,2},{1,2})
    blocked = 0
    for obs in words(3):
        works = any(all(ans[y] in m for y,m in zip(obs,menus))
                    for ans in product(range(3),repeat=2))
        assert works == (len(set(obs)) == 2)
        blocked += int(not works)
    assert blocked == 2
    print('All 8 maps collide, only 2 block the triple. Two ticks reveal all histories.')


if __name__ == '__main__':
    histories()
    for n in range(2,6):
        for signed in (False,True):
            audit(n,signed)
