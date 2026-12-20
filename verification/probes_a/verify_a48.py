"""A48. Prefix forks, finite pricing, and three different activation regimes."""
from fractions import Fraction as Q
from itertools import product
from math import comb


def run(bits):
    # Newest first. An empty cursor resets to the just extended log.
    log = cursor = ()
    states = [(log,cursor)]
    lamp = []
    for x in bits:
        lamp.append(int(bool(cursor) and cursor[0] and x))
        log = (x,)+log
        cursor = cursor[1:] if cursor else log
        assert log[::-1]==bits[:len(log)]
        states.append((log,cursor))
    return states,lamp


def forks():
    cases = 0
    for n in range(10):
        for past in product((0,1),repeat=n):
            p,lights = run(past)
            a,x = run(past+(0,)*16)
            b,y = run(past+(1,0)*8)
            assert p==a[:n+1]==b[:n+1] and lights==x[:n]==y[:n]
            assert not any(x[n:]) and sum(b[-1][0][:16])==8
            assert a[n+1][0]!=b[n+1][0]
            cases+=1
    print(cases,"prefixes with dark and balanced tails, identical predecessor states.")


def bettor(bits,predict):
    capital,paid = Q(1),Q(0)
    for i,x in enumerate(bits):
        capital*=Q(9 if x==predict(i) else 7,8)
        paid+=max(0,capital-1)
        capital=min(1,capital)
    return paid


def selectors():
    const = (0,)*1024
    alt = (0,1)*512
    zero = lambda i: 0
    parity = lambda i: i%2
    assert bettor(const,zero)==128
    assert bettor(alt,zero)==Q(1,8)
    assert bettor(alt,parity)==128
    print("B49 alternating selector: constant bettor 1/8, parity bettor 128.")


def backwards(leaves):
    layer = list(map(int,leaves))
    N = len(layer)
    assert N>0 and not N&(N-1)
    # Live leaf face N, trigger leaf 0. Check every internal stake.
    current = [N*x for x in layer]
    while len(current)>1:
        left,right = current[::2],current[1::2]
        parent = [(x+y)//2 for x,y in zip(left,right)]
        assert all(2*u==x+y and abs(x-u)<=u for u,x,y in zip(parent,left,right))
        current=parent
    assert current==[sum(layer)]
    return Q(current[0],N)


def activation():
    for mask in range(1<<16):
        xs = [(mask>>i)&1 for i in range(16)]
        assert backwards(xs)==Q(mask.bit_count(),16)
    # Disjoint fresh/old pairs in one reverse sweep. No earlier-dark
    # condition is imposed. A prefix fixing old bits changes the counts.
    for r in [1,3,7]:
        xs = [not any(run(w)[1][r:2*r]) for w in product((0,1),repeat=2*r)]
        assert backwards(xs)==Q(3,4)**r
    # No finite deadline for the first 1, price tends to zero.
    for n in range(1,13):
        assert backwards([1]+[0]*((1<<n)-1))==Q(1,2**n)
    # Each disjoint block j=2,3,... triggers if all j inputs equal 1.
    # The probability-free ticket cost for surviving forever stays >= 1/2.
    survive = Q(1)
    for j in range(2,101):
        survive*=1-Q(1,2**j)
        assert survive>=Q(1,2)
    print("65536 binary masks checked. Last-sweep avoidance (3/4)^r.")
    print("Long-block survival after 99 blocks",round(float(survive),8))
    # A dependent zero-price trigger set where local hazards are not
    # uniformly positive: disjoint blocks of length floor(log2 j), j>=2.
    # Survival of each complete dyadic group is <= 1/2.
    for k in range(1,13):
        N = 2**k
        assert 0<(1-Q(1,N))**N<=Q(1,2)
    print("12 declining-hazard groups: price at least halves at each endpoint.")


def schedule():
    # Finite state counts use actual batch boundaries, including sink.
    for n,k,bits in [(32,4,30),(64,7,61)]:
        stages=list(range(0,n,k))+[n]
        peak=max(comb(n,i)+int(i>=2) for i in stages)
        assert (peak-1).bit_length()==bits
    # One batch of 32 when the clock supplies the end flag uses a
    # one-bit stored verdict, not the peak across hypothetical prefixes.
    assert (comb(32,32)+1-1).bit_length()==1
    print("Peak persistent bits 30 and 61. One batch of 32 needs one stored verdict.")


if __name__=="__main__":
    forks()
    selectors()
    activation()
    schedule()
