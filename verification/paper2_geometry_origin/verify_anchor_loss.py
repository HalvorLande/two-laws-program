"""Two-label questions, recovery after dropping anchors and joint decoding.
Code a profile by the answers on {0} and {1}. Empty/full are fixed.
"""
from itertools import product


def reverse(x):
    return ((x & 1) << 1) | (x >> 1)


def dual(x):
    return 3 ^ reverse(x)


def profile(word, anchors):
    return (2, 1)[:anchors] + tuple(v for x in word for v in (x, reverse(x)))


def partition(row):
    ids = {}
    return tuple(ids.setdefault(x, len(ids)) for x in row)


def classes(d, anchors):
    groups = {}
    for w in product(range(4), repeat=d):
        key = partition(profile(w, anchors))
        groups.setdefault(key, set()).add(w)
    for bucket in groups.values():
        w = next(iter(bucket))
        orbit = {w, tuple(map(dual, w))}
        if anchors == 0:
            orbit |= {tuple(map(reverse, x)) for x in orbit}
        assert bucket == orbit
    expected = ((4**d + 2**d)//2 if anchors else (4**d + 2**(d+1))//4)
    assert len(groups) == expected
    return len(groups)


def capacity(m):
    return (4**m - 2**m)//2


def code(d, anchors):
    # Choose one distinct nonconstant profile pair per layer.
    m = 1
    while capacity(m) < d + int(anchors > 0):
        m += 1
    reps = [v for v in product(range(4), repeat=m) if v < tuple(map(reverse, v))]
    assert len(reps) == capacity(m)
    if anchors:
        reps.remove((1,)*m)
    questions = [profile(col, anchors) for col in zip(*reps[:d])]
    assert len(set(zip(*questions))) == 2*d+anchors
    assert capacity(m-1) < d + int(anchors > 0)
    return m


def no_singletons_control():
    # At d=1 the mark and its opposite have the same partition on full
    # supports, but are distinct self-duals. Singleton answers separate them.
    assert dual(1) == 1 and dual(2) == 2
    for anchors in (0, 1, 2):
        same = partition(profile((1,), anchors)) == partition(profile((2,), anchors))
        assert same == (anchors == 0)
    # One question at d=2 cannot distinguish six histories. Two suffice.
    assert max(len(set(profile(w, 2))) for w in product(range(4), repeat=2)) < 6
    example = [profile(w, 2) for w in [(2, 3), (1, 2)]]
    assert len(set(zip(*example))) == 6


if __name__ == "__main__":
    assert __debug__
    no_singletons_control()
    for d in range(1, 8):
        counts = tuple(classes(d, a) for a in range(3))
        print("d", d, "| recovery classes (0,1,2 anchors)", counts,
              "| minimum joint questions (0,1,2)", tuple(code(d, a) for a in range(3)))
    for m in range(1, 6):
        for d in (capacity(m), capacity(m)+1):
            for a in range(3):
                code(d, a)
    print("All orbit fibers and joint decoders passed.")
