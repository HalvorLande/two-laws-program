"""A23. Independent threshold audit using binary images and actual candidate labels."""
from itertools import product
from math import comb
from verify_axiom_ablation import registers


def kind(r, event):
    # Ascending types: empty, misses mark (outside in), has mark (inside out), full.
    d = len(r)-1
    side = event if not r[0] & event else ~event
    j = next((j for j in range(1, d+1) if side & r[j]), d+1)
    return d+j if event & r[0] else d+1-j


def scan(d, n, cap=None):
    events = range(1 << n)
    rows = [tuple(kind(r, e) for e in events) for r in registers(n, d)
            if cap is None or r[1].bit_count() <= cap]
    edges = {(row[e], row[e | (1 << i)]) for row in rows
             for e in events for i in range(n) if not (e >> i) & 1}
    assert all(i <= j for i, j in edges)
    assert {t for row in rows for t in row} == set(range(2*d+2))
    profiles = set()
    valid = set()
    for order in product((0, 1), repeat=2*d):
        q = (0, *order, 1)
        if any(q[i] > q[j] for i, j in edges):
            continue
        valid.add(order)
        ids = {}
        profiles.add(tuple(ids.setdefault(tuple(q[t] for t in row), len(ids))
                           for row in rows))
    if cap is None:
        if n == 2:
            assert len(valid) == 4**d
            assert len(profiles) == (4**d + 2**d)//2
        else:
            assert all((i, i+1) in edges for i in range(1, 2*d))
            assert len(valid) == 2*d+1 and len(profiles) == d+1
    else:
        assert d == 2 and cap == 2 and n >= 3
        assert (2, 3) not in edges and (0, 1, 0, 1) in valid and len(valid) == 6
    return len(valid), len(profiles)


def surjections(n):
    # Inclusion-exclusion, without generating any maps.
    return sum(sum((-1)**i*comb(k, i)*(k-i)**m for i in range(k+1))
               for m in range(1, n+1) for k in range(1, m+1))


if __name__ == "__main__":
    assert __debug__
    assert [surjections(n) for n in (2, 3, 4)] == [4, 17, 92]
    for d in range(1, 7):
        print("depth", d, "| cap 2, cap 3 (questions, classes)", scan(d, 2), scan(d, 3))
    print("depth 2 | cap 4", scan(2, 4))
    print("depth 2 | eligibility size <= 2 | cap 3, cap 4", scan(2, 3, 2), scan(2, 4, 2))
