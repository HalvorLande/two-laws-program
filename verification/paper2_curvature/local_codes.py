"""Two maximal equal-energy codes. Same inherited half, same exact repairs.

For each message the physical word either stays put or swaps the first
two levels. This preserves the entire level histogram, not just its mean.
Counts, rates and inequalities are exact. Python 3.10+, standard library.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import log

from exchange_capacity import Routed, route, shell
from local_repair import transfer, COINS


class Codes:
    def __init__(self, n):
        self.n = n
        self.codec = codec = Routed(n)
        self.K = K = 2**codec.bits
        M = codec.size
        # The full-shell first-site law is p. Round at levels 2 and 3,
        # then impose both mass K and total energy K exactly.
        self.p = tuple(F(codec.rows[n-1][n-i], M) for i in range(4))
        t2, t3 = (round(K*self.p[i]) for i in (2, 3))
        totals = t2+2*t3, K-2*t2-3*t3, t2, t3
        cells = list(product(range(4), repeat=2))
        widths = {(i, j): codec.rows[n-2][n-i-j] for i, j in cells}
        a = {ij: K*widths[ij]//M for ij in cells}
        for i in range(4):
            a[i, i] = totals[i]-sum(a[i, j] for j in range(4) if i != j)
        assert all(0 < a[i, j] == a[j, i] <= widths[i, j] for i, j in cells)
        # Move b labels from (1,0) to (0,1) and b from (1,2) to (2,1).
        b = min([K//64] + [val for i in (0, 2)
                            for val in (a[i, 1]-1, widths[i, 1]-a[i, 1])])
        assert b > 0 and 2*b <= a[0, 0]
        self.b = b
        self.a = a
        changed = a.copy()
        for i in (0, 2):
            changed[1, i] -= b
            changed[i, 1] += b
        self.changed = changed
        self.common = []
        for i, j in cells:
            # Keep low suffix ranks for (1,i), high for (i,1).
            # Suffixes 0..b-1 on the low side are reserved for switches.
            skip = b if i == 1 and j in (0, 2) else 0
            start = widths[i, j]-a[i, j] if j == 1 and i in (0, 2) else skip
            self.common.append((i, j, start, a[i, j]-skip))
        assert sum(length for _, _, _, length in self.common) == K-2*b
        self.tag = []
        for table in (a, changed):
            assert all(0 < table[ij] <= widths[ij] for ij in cells)
            first = tuple(F(sum(table[i, j] for j in range(4)), K) for i in range(4))
            second = tuple(F(sum(table[j, i] for j in range(4)), K) for i in range(4))
            for row in (first, second):
                assert sum(row) == 1 and sum(i*v for i, v in enumerate(row)) == 1
            self.tag.append(first)
        assert tuple(y-x for x, y in zip(*self.tag)) == (F(b,K), F(-2*b,K), F(b,K), 0)

    def word(self, r, change):
        """Return the physical configuration for the given logical answer."""
        assert 0 <= r < self.K
        h = self.K//2
        if h <= r < h+2*self.b:
            k, t = divmod(r-h, self.b)
            i, j = (2*k, 1) if change else (1, 2*k)
        else:
            if r >= h+2*self.b:
                r -= 2*self.b
            for i, j, start, length in self.common:
                if r < length:
                    t = start+r
                    break
                r -= length
            else:
                raise AssertionError("unassigned codeword")
        return self.codec.decode(prefix_rank(self.codec, i, j)+t)


def prefix_rank(codec, i, j):
    n = codec.n
    return (sum(codec.rows[n-1][n-a] for a in range(i+1, 4)) +
            sum(codec.rows[n-2][n-i-a] for a in range(j+1, 4)))


def repair_count(word):
    # Number of successful proposals before dividing by 4 * binom(n,2).
    # One inverse transfer is necessary and sufficient for each success.
    return sum(transfer(word[i], word[j], s) != (word[i], word[j])
               for i, j in combinations(range(len(word)), 2) for s in COINS)


def check(n, full):
    codes = Codes(n)
    K, h = codes.K, codes.K//2
    indices = range(K) if full else sorted({0, h-1, h, h+codes.b-1, h+codes.b,
                                             h+2*codes.b-1, h+2*codes.b, K-1})
    A, B = {}, {}
    for r in indices:
        x, y = codes.word(r, False), codes.word(r, True)
        assert sum(x) == sum(y) == n
        assert x[2:] == y[2:] and sorted(x[:2]) == sorted(y[:2])
        assert (x != y) == (h <= r < h+2*codes.b)
        if r >= h:
            old = codes.word(r-h, False)
            assert old == codes.word(r-h, True)
            assert route(old, x) == route(old, y)
        if x != y:
            assert repair_count(x) == repair_count(y)
        A[r], B[r] = x, y
    if full:
        for active, table in ((A, codes.a), (B, codes.changed)):
            assert len(set(active.values())) == K
            assert Counter(x[:2] for x in active.values()) == table
            for j in range(n):
                assert {x[j] for x in active.values()} == set(range(4))
    print("n", n, "capacity", K.bit_length()-1, "TV between tagged laws", float(F(2*codes.b, K)))
    for row in codes.tag:
        print(" ", *(f"{float(r):.7f}" for r in row),
              "fixed-energy derivative", f"{log(float(row[1]**2/(row[0]*row[2]))):.7f}")


def sweep():
    # At the sizes with at least 8 percent spare codes there is room
    # to move a positive fraction. The general limit is in the note.
    count = 0
    for n in range(48, 385):
        M = shell(n, n)
        K = 1 << (M.bit_length()-1)
        if 25*K > 23*M:
            continue
        for i in (0, 2):
            width = shell(n-2, n-1-i)
            a = K*width//M
            assert min(a-1, width-a) >= K//256
        count += 1
    print("Fixed positive reallocation fits", count, "of 337 sizes by the slack test.")


if __name__ == "__main__":
    for n in (8, 9, 10, 48, 96, 192):
        check(n, n <= 10)
    sweep()
