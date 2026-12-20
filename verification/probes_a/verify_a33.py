"""A33. Exact counting and exhaustive finite controls. No random sampling."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Assertions required")


def law(a, n, t):
    return tuple(F(comb(t,k)*a**k*(n-a)**(t-k), n**t) for k in range(t+1))


def refinement():
    # Independent enumeration of every word for the small alphabets.
    for n in range(2,6):
        for a in range(1,n):
            for t in range(1,6):
                hits = Counter(sum(x < a for x in w) for w in product(range(n), repeat=t))
                assert tuple(F(hits[k], n**t) for k in range(t+1)) == law(a,n,t)
    for n in range(2,10):
        for a in range(1,n):
            for t in (1,2,5,10,20,40,100):
                dist = law(a,n,t)
                assert sum(dist) == 1
                for m in (2,3,7):
                    assert law(m*a,m*n,t) == dist

    def band(d, lo, hi):
        return sum(d[lo:hi+1])

    pure = law(1,4,100)
    coarse = law(1,2,100)
    # A hidden common flag with two equally large sectors of 24**T words.
    # Levels 0,1,2,3 all have equal one-time counts averaged over the flag.
    sectors = ((3,7,7,7),(9,5,5,5))
    assert all(sum(s)==24 for s in sectors)
    assert [sum(v) for v in zip(*sectors)] == [12]*4
    for m in (1,2,3,7):
        lo, hi = [law(m*s[0],m*sum(s),100) for s in sectors]
        mixed = tuple((x+y)/2 for x,y in zip(lo,hi))
        assert sum(k*p for k,p in enumerate(mixed)) == 25
        assert sum(k*(k-1)*p for k,p in enumerate(mixed))/9900 == F(5,64)
        if m == 1:
            baseline = mixed
        assert mixed == baseline
    assert sum(k*(k-1)*p for k,p in enumerate(pure))/9900 == F(1,16)
    # The inclusive event 15 <= k <= 35. Percentages only for display.
    print("T=100 band, product/coarse/common flag:",
          *(f"{float(band(d,15,35)):.9%}" for d in (pure,coarse,mixed)))
    print("Coarse near half:", f"{float(band(coarse,40,60)):.9%}")
    # Two orthogonal children per outcome preserve parent mass despite
    # unequal weights. Equal lengths can also fail if within-pair overlap exists.
    weights = (F(1,8),F(1,8),F(3,8),F(3,8))
    assert sum(weights)==1 and sum(weights[:2])==F(1,4) != F(2,4)
    assert [2*F(1,4)+2*dot for dot in (-F(1,8), F(1,8))] == [F(1,4),F(3,4)]


settings = tuple(product(range(2),repeat=2))


def bell():
    # A row is four pairs at 00,01,10,11. Desired parity is x AND y.
    def misses(row):
        return tuple(i for i,((x,y),(a,b)) in enumerate(zip(settings,row))
                     if (a^b) != (x&y))

    local = [tuple((q[x],q[2+y]) for x,y in settings)
             for q in product(range(2),repeat=4)]
    assert Counter(len(misses(r)) for r in local) == {1:8,3:8}
    # One-slip local assignments, paired under common output inversion.
    common = [r for r in local if len(misses(r))==1
              for _ in range((2,2,1,1)[misses(r)[0]])]
    # PR residual, perfectly winning but setting-dependent at the row level.
    pr = [tuple((b^(x&y),b) for x,y in settings) for b in (0,1)]*4

    def check(rows, expected):
        n = len(rows)
        score = F(0)
        for i,col in enumerate(zip(*rows)):
            for side in (0,1):
                assert sum(pair[side] for pair in col)*2 == n
            corr = F(sum(1 if a==b else -1 for a,b in col),n)
            assert corr == expected[i]
            score += (-1 if i==3 else 1)*corr
        return score

    # Rational unit directions (3/5, +/-4/5) against e1,e2.
    assert 3**2 + 4**2 == 5**2
    target = tuple(F(v,5) for v in (3,3,4,-4))
    rows = common+pr
    assert check(pr,(1,1,1,-1)) == 4
    assert check(rows,target) == F(14,5)
    assert sum(len(misses(r)) for r in rows) == len(common) == 12
    assert len(rows) == 20
    # Equal replication preserves marginals and correlations in each context.
    for m in (2,3,7):
        assert check(rows*m,target) == F(14,5)
    print("S=14/5 with uniform margins. Max common local rows 12/20. PR control S=4.")


def rounding():
    # B34: target count x = N*(2+sqrt(2))/8. Compute floor and
    # nearest without floating arithmetic. S=16*n_pp/N - 4.
    for n, observed in ((20,9), (100,43), (1000,427), (10000,4268)):
        root = isqrt(2*n*n)
        floor = (2*n + root)//8
        nearest = (2*n + root + 4)//8
        assert nearest == observed
        hi, lo = (F(16*i,n)-4 for i in (nearest,floor))
        assert hi*hi > 8 > lo*lo
        e = lo/4
        # Bob's two unit vectors (e, +/-e, sqrt(z2)), Alice's first
        # two axes. Verify a real completion and balanced counts.
        z2 = 1 - 2*e*e
        assert z2 >= 0 and F(4*floor-n,n) == e
        row = (floor,n//2-floor,n//2-floor,floor)
        assert min(row) >= 0 and sum(row) == n
        assert row[0]+row[1] == row[0]+row[2] == n//2
        print(f"N={n}, S nearest {hi} exceeds limit, inward {lo} feasible")


def exchange():
    # A and B retain their local words. The same message is read by both.
    for q in (2,4):
        words = range(q)
        mask = q-1
        total = equiv = anon = joint = 0
        for f in product(tuple(permutations(words)),repeat=q):
            if any(len(set(column)) < q for column in zip(*f)):
                continue
            total += 1
            c = all(f[x^mask][y^mask] == (f[x][y]^mask) for x in words for y in words)
            a = all(f[x][y] == f[y][x] for x in words for y in words)
            equiv += c
            anon += a
            joint += a and c
        assert total == (2 if q==2 else 576)
        assert joint == 0 and (equiv == 0) == (q == 2)
        print(f"Alphabet {q}: total {total}, complement {equiv}, anonymous {anon}, both {joint}")

    # Same one-slot-per-tick service, with and without a replacement cell.
    # At every tick both append new records privately. Pair 0 stays pending
    # while the channel reconciles every later pair. Only two slots needed
    # even if pending occupancy is counted just before service.
    for horizon in range(2,129):
        pending = []
        peak = 0
        served = []
        for t in range(horizon):
            pending.append(t)
            peak = max(peak,len(pending))
            if t:
                served.append(pending.pop())
        assert pending == [0] and peak==2 and served==list(range(1,horizon))
    # No idle channel required in steady state: initial backlog one,
    # then every tick exactly one arrival and one discharge.
    # FIFO from a full B-cell staging queue, one new pair per step:
    # head must be discharged before append. Pending age reaches B.
    for b in range(1,17):
        fifo = list(range(b))
        for t in range(b,b+100):
            assert t-fifo.pop(0) == b
            fifo.append(t)
    # B34, two separate writes per tick and a two-slot bus. A keeps
    # a single old obligation pending. Newer records use the other cell.
    a, b = [0], []
    for t in range(1,1001):
        a.append(t)
        b.append(t)
        assert len(a) <= 2 and len(b) <= 2
        served_a, served_b = a.pop(), b.pop()
        assert (served_a,served_b) == (t,t) and (a,b) == ([0],[])
    # One extra permanent reservation leaves capacity 1 for 2 writes.
    # The total backlog after t ticks is at least t (no compression).
    for size in range(1,9):
        states = {(0,0)}
        for t in range(1,2*size+2):
            states = {(x+1-i,y+i) for x,y in states for i in (0,1)
                      if x+1-i <= size and y+i <= size}
            assert all(x+y == t for x,y in states)
            assert bool(states) == (t <= 2*size)
    # One existing shared reference bit also changes the one-step result.
    for r,x,y in product(range(2),repeat=3):
        z = x^y^r
        assert (z^r^x,z^r^y) == (y,x)
        assert ((1-x)^(1-y)^(1-r)) == 1-z
    print("Bypass keeps pair 0 pending. FIFO age B. Shared-reference exchange passes.")


if __name__ == "__main__":
    refinement()
    bell()
    rounding()
    exchange()
