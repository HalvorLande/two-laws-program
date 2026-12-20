"""A36. Finite exact tests of audit opportunities, waiting, and hidden information."""
from itertools import product
from fractions import Fraction as F
from collections import Counter

if not __debug__:
    raise RuntimeError("Assertions required")


def lamp(f):
    head = 0
    for n,b in enumerate(f):
        yield int(head>0 and f[head-1] and b)
        head = head-1 if head else n+1


def audit():
    # An entire nonempty sweep visits its old prefix once, backwards.
    # Check the complete joint distribution, including long dark runs.
    for r in (1,3,7):
        counts = Counter()
        for f in product((0,1), repeat=2*r):
            ys = tuple(lamp(f))[r:]
            assert ys == tuple(f[r-1-i]*f[r+i] for i in range(r))
            counts[ys] += 1
        assert len(counts)==2**r
        assert all(n==3**(r-sum(ys)) for ys,n in counts.items())
        print("sweep", r, "all-dark fraction", F(counts[(0,)*r],4**r))
    # A single old true bit, followed by zeros, gives opportunities only
    # on visits to the oldest cell. Frequency need not be positive.
    head = 0
    positions = []
    for n in range(65536):
        if head==1:
            positions.append(n)
        head = head-1 if head else n+1
    assert positions == [2**j-3 for j in range(2,17)]
    print("Oldest-cell visits in 65536 steps:", len(positions))
    # Force dark sweeps while maintaining ordinary one-bit balance.
    for k in (3,6,12):
        r = 2**k-1
        old = [int(i%2==0) for i in range(r)]
        f = old + [1-b for b in reversed(old)]
        assert sum(f)==r and not any(tuple(lamp(f))[r:])


def channels():
    for k in range(2,7):
        w = list(product((0,1),repeat=k))
        def d(x):
            return tuple(1-b for b in x) if sum(x) in (0,k) else x
        assert sum(d(x)==x for x in w) == 2**k-2
        assert all(d(d(x))==x for x in w)
        # Adjacent swaps generate all coordinate permutations.
        for i in range(k-1):
            def swap(x):
                return x[:i]+(x[i+1],x[i])+x[i+2:]
            assert all(d(swap(x))==swap(d(x)) for x in w)
        assert w[1][0]==w[0][0] and d(w[1])[0]!=d(w[0])[0]
    print("Permutation-covariant nonlinear wires: 2..6 bits, nontrivial and nonfree.")


def settings():
    # Uniform pair of settings. If each response table is fixed beforehand,
    # winning at least 4/4 is impossible. Choosing the shared state AFTER
    # seeing the settings evades this, even at exactly uniform margins.
    inputs = tuple(product((0,1),repeat=2))
    def win(q,x,y):
        return q[x]^q[2+y] == (x&y)
    assert max(sum(win(q,x,y) for x,y in inputs) for q in product((0,1),repeat=4))==3
    for x,y in inputs:
        rows = [(r^(x&y),)*2+(r,)*2 for r in (0,1)]
        assert all(win(q,x,y) for q in rows)
        assert sum(q[x] for q in rows)==sum(q[2+y] for q in rows)==1
    # Same fair bit reused at two loci remains marginally fair but a
    # joint account doubling on equal pairs wins every round.
    assert [F(sum(2*(x==y) for x,y in pairs),len(pairs))
            for pairs in (inputs,((0,0),(1,1)))] == [1,2]
    print("Bell control: 3/4 precommitted vs 4/4 setting-dependent, uniform margins.")


def spectator():
    # Coordinates in Hermitian Pauli basis, all integer. A conditional
    # response preserving each pure ray is a 4-by-4 real map on B.
    # Four independent rays allow four scale factors. The other two
    # signed axes tie those factors together.
    rays = [(1,0,0,1),(1,0,0,-1),(1,1,0,0),(1,0,1,0),
            (1,-1,0,0),(1,0,-1,0)]
    def constraints(v):
        for i in range(1,4):
            yield [((k==i)-v[i]*(k==0))*v[j] for k in range(4) for j in range(4)]
    def rank(rows):
        pivots = {}
        for row in rows:
            r = list(map(F,row))
            for i in range(len(r)):
                if not r[i]:
                    continue
                if i not in pivots:
                    pivots[i] = [x/r[i] for x in r]
                    break
                r = [x-r[i]*y for x,y in zip(r,pivots[i])]
        return len(pivots)
    assert rank(rays[:4])==4
    dims = [16-rank(r for v in rays[:k] for r in constraints(v)) for k in (4,5,6)]
    assert dims==[4,2,1]
    print("Conditional map dimensions, 4/5/6 pure rays:",dims)


if __name__=="__main__":
    audit()
    channels()
    settings()
    spectator()
