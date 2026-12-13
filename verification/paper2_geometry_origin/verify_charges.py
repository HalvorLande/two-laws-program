"""Finite controls for accounting.md, using the Python 3.10+ standard library."""

from itertools import product
from math import comb, isqrt


def profile(a, b):
    # Index 0 on the opposite axis denotes the receipt itself.
    return set(product(range(a + 1), range(b + 1))) - {(0, 0)}


def replay(word):
    a = b = z = work = 0
    for act in word:
        if act == "A":
            work += 1 + b
            a += 1
        else:
            work += 1 + a
            z += a
            b += 1
    assert work == len(word) + a*b
    return a, b, z


def check(depth=10):
    pooled, split = set(), set()
    for n in range(depth + 1):
        shell = set()
        for word in product("AB", repeat=n):
            a, b, z = replay(word)
            shell.add((a, b, z))
            # Recover counts by subtracting the old bill from the new one.
            u, v, w = replay(word + ("B",))
            assert u*v - a*b == w - z == a
        for a in range(n + 1):
            b = n - a
            old = profile(a, b)
            da = profile(a+1, b) - old
            db = profile(a, b+1) - old
            assert (len(da), len(db)) == (1+b, 1+a)
            assert da.isdisjoint(db) and len(old) == n+a*b
            # Also the possible charges of a contiguous mixed antichain.
            assert {z for x, y, z in shell if x == a} == set(range(a*b+1))
        pooled.update((a, b) for a, b, _ in shell)
        split.update(shell)
        assert len(pooled) == comb(n+2, 2)
        assert len(split) == len(pooled) + comb(n+2, 4)
    for budget in range(depth + 1):
        pairs = [(a, b) for a, b in pooled if a+b+a*b <= budget]
        states = [(a, b, z) for a, b, z in split if a+b+a*b <= budget]
        limit = budget + 1
        widths = [limit//x for x in range(1, limit+1)]
        assert len(pairs) == sum(widths)
        assert len(states) == sum(m + a*m*(m-1)//2 for a, m in enumerate(widths))
    print(f"At depth <= {depth}: {len(pooled)} pooled, {len(split)} split.")
    print(f"At work <= {depth}: {len(pairs)} pooled, {len(states)} split.")
    for gap in range(1, depth*depth//4 + 1):
        steps = 1 + isqrt(4*gap - 1)
        assert (steps-1)**2//4 < gap <= steps**2//4
    assert replay("AB") != replay("BA")
    assert replay("ABBA") == replay("BAAB")
    print("PASS: charges, gains, predictive tests, antichain ranges and counts.")


if __name__ == "__main__":
    check()
