"""Finite controls for live_tape.md. No timeouts used as Boolean verdicts."""
from itertools import product, permutations
from math import prod
from collections import Counter


def words(n):
    return product((0,1), repeat=n)


def raw(menu, tape):
    return tuple(m[(tape[i] if i < len(tape) else 0) % len(m)]
                 for i,m in enumerate(menu))


def pull(f, row):
    return tuple(row[i] for i in f)


def finite_tables():
    count = 0
    for n in range(6):
        for m in product(((0,), (1,), (0,1)), repeat=n):
            sections = set(product(*m))
            assert {raw(m,w) for w in words(n)} == sections
            assert len(sections) == prod(map(len,m))
            for s in sections:
                assert raw(m,s) == s
            for length in (0, n+1):
                assert all(raw(m,w) in sections for w in words(length))
            count += 1
    assert count == 364
    # Named slots allow copying and dropping. Raw code must move too.
    squares = 0
    for m in product(((0,), (1,), (0,1)), repeat=3):
        for w in words(3):
            for k in range(4):
                for f in product(range(3),repeat=k):
                    assert raw(pull(f,m),pull(f,w)) == pull(f,raw(m,w))
                    squares += 1
    assert squares == 8640
    print('Binary menus:',count,'reindexing checks:',squares)


def fixed_codes():
    # Full symmetric group moving n slots. Outputs of invariant payloads
    # must be fixed under every permutation.
    for n in range(1,7):
        invariant = [w for w in words(n)
                     if all(pull(f,w) == w for f in permutations(range(n)))]
        assert invariant == [(0,)*n,(1,)*n]
        # Independent label swaps give a free orbit at each bit vector.
        w = (0,)*n
        assert len({tuple(x^y for x,y in zip(w,g)) for g in words(n)}) == 2**n
    # No globally chosen default survives even one unobservable flip.
    assert all(b != b^1 for b in (0,1))
    print('Inert codes give only constant sections under all slot permutations.')


def delay_tree():
    # Finite illustrative machines: output constant, parity or one
    # input bit after a specified delay. None of these tests proves
    # noncomputability. Infinite argument in the accompanying note.
    def run(e, i, fuel):
        if fuel < 2*e+3:
            return None
        return (0,1,i%2,i.bit_count()%2,(i>>1)&1)[e%5]
    def allowed(n):
        return tuple((0,1) if (b := run(i,i,n)) is None else (1-b,)
                     for i in range(n))
    old = {()}
    counts = []
    for n in range(1,14):
        m = allowed(n)
        now = set(product(*m))
        assert now and raw(m,()) in now and all(w[:-1] in old for w in now)
        if n == 3:
            assert (0,0) in old
            assert not any(w[:2] == (0,0) for w in now)
        counts.append(len(now))
        old = now
    for e in range(20):
        n = 2*e+3
        assert run(e,e,n) in allowed(n-1)[e]
        assert run(e,e,n) not in allowed(n)[e]
    print('Delayed menus, live candidates per finite stage:',counts)


def opacity():
    # Every finite information partition on four histories, all menus.
    tests = 0
    for labels in product(range(4), repeat=4):
        if set(labels) != set(range(max(labels)+1)):
            continue
        k = max(labels)+1
        for m in product(((0,), (1,), (0,1)), repeat=4):
            shared = all(set.intersection(*(set(m[i]) for i in range(4)
                                           if labels[i] == j)) for j in range(k))
            actual = any(all(w[labels[i]] in m[i] for i in range(4)) for w in words(k))
            assert shared == actual
            tests += 1
    print('Public-observation intersection checks:',tests)


def advice():
    # Three hidden histories share one observation. Menus are bit masks.
    # Compare hitting number to an explicit optimal encoder partition.
    counts = Counter()
    for menus in product(range(1,8), repeat=3):
        hit = min(t.bit_count() for t in range(1,8) if all(t & m for m in menus))
        def feasible(k):
            for encoder in product(range(k),repeat=3):
                decoders = [7]*k
                for label,m in zip(encoder,menus):
                    decoders[label] &= m
                if all(decoders):
                    return True
            return False
        assert hit == next(k for k in range(1,4) if feasible(k))
        counts[hit] += 1
        if menus == (3,5,6):
            assert all(a & b for a,b in product(menus,repeat=2))
            assert hit == 2
    assert sum(counts.values()) == 343 and counts[3] == 6
    print('Minimum alphabet sizes for 343 triples:',dict(counts))


if __name__ == '__main__':
    finite_tables()
    fixed_codes()
    delay_tree()
    opacity()
    advice()
