"""Finite cross-checks against complete word, transition and cycle enumeration."""
from capacity import borders, capacity, saturated, binary_bits, min_states, earliest
from fractions import Fraction
from itertools import product
from math import gcd
from collections import Counter
import json


def words(m,n):
    return product(range(m),repeat=n)


def outputs(m,q):
    # Enumerate labelled machines from state 0. Any reachable start can be
    # renamed 0 without changing the output. Iterate twice the state count.
    seen=set()
    for target in words(q,q):
        state=0
        trace=[]
        for _ in range(2*q):
            trace.append(state)
            state=target[state]
        for out in words(m,q):
            seen.add(tuple(out[i] for i in trace))
    return seen


def loops(m,q):
    seen=set()
    for w in words(m,q):
        for p in range(1,q+1):
            seen.add(w+tuple(w[q-p+i%p] for i in range(q)))
    return seen


def word_count(m,d):
    by_q = Counter()
    border = Counter()
    for z in words(m,d):
        # Try all backward jumps at all positions, directly on the word.
        q = next((r for r in range(1,d) if any(
            all(z[i]==z[i-p] for i in range(r,d)) for p in range(1,r+1))),d)
        by_q[q] += 1
        border[tuple(i for i in range(d-1,0,-1) if z[:i]==z[d-i:])] += 1
    assert +Counter(borders(m,d))==border
    for r in range(1,d+1):
        assert sum(by_q[i] for i in range(1,r+1))==capacity(m,r,d)


def run():
    count = Counter()
    for m,max_d,max_q in [(2,14,8),(3,9,5)]:
        for d in range(1,max_d+1):
            word_count(m,d)
            count['individual_words'] += m**d
        for q in range(1,max_q+1):
            traces=loops(m,q)
            count['cycles'] += m**q*q
            if q<=4:
                assert traces==outputs(m,q)
                count['labelled_machines'] += (q*m)**q
            for d in range(2*q+1):
                assert capacity(m,q,d)==len({w[:d] for w in traces})
                count['cycle_prefix_counts'] += 1
            assert capacity(m,q,2*q-1)==saturated(m,q)
    for m in range(2,7):
        for q in range(2,25):
            phi=sum(gcd(p,q)==1 for p in range(1,q))
            assert saturated(m,q)-capacity(m,q,2*q-2)==phi*m*(m-1)
            count['totient_deficits']+=1
    alpha=28-Fraction(saturated(2,28),2**28)
    assert Fraction(1382,1000)<alpha and alpha+Fraction(4,2**14)<Fraction(1383,1000)
    for q in range(1,129):
        n=binary_bits(q)
        assert saturated(2,q).bit_length()-1==n
        d=earliest(2,q,2**n)
        if q>=4:
            assert d<=2*n-q
        if q&(q-1)==0:
            assert d==n+(n>q)
        count['saturation_checks']+=1
    for w in range(1,5):
        for b in range(1,8):
            q=2**b
            assert saturated(2**w,q).bit_length()-1==w*q+b-1
            for n in range(w*q,w*q+b):
                d=earliest(2**w,q,2**n)
                assert d==(n+w-1)//w+int(n>w*q and n%w==0)
                count['bit_budget_cases']+=1
    sharp = []
    for j in range(4,10):
        q=2**j+2
        k=2*j
        short=capacity(2,q,q+k-1)
        good=capacity(2,q,q+k)
        assert short < 2**(q+j) <= good
        sharp.append(dict(q=q,j=j,deadline=q+k,one_early=short,at_deadline=good))
    small=[]
    for q in [1,2,3,4,6,8,10,16,18,19,32,34,64,66,128,130,256,258,512,514,1024,1026]:
        n=binary_bits(q)
        d=earliest(2,q,2**n)
        small.append(dict(q=q,payload=n,visits=d,states_one_spare=min_states(2,n+1,2**n)))
    return dict(counts=count, sharp_base=sharp, examples=small,
                alpha_lower=str(alpha), alpha_upper=str(alpha+Fraction(4,2**14)))


if __name__=='__main__':
    print(json.dumps(run(),indent=2,sort_keys=True))
