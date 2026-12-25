"""T7: witness beyond leakage and pairwise TV, including a loss column."""
from fractions import Fraction as F
from itertools import combinations
from math import exp, log, floor


def tv(a,b):
    return sum(abs(x-y) for x,y in zip(a,b))/2


def leakage(w):
    return sum(max(z) for z in zip(*w))


def inverse(w):
    a,b,c = w
    return [a,[(6*y-x-z)/4 for x,y,z in zip(a,b,c)],c]


def margin(w, fit):
    return max(tv(a,b) for a,b in zip(w,fit))


def apply(kernel, downstream):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*downstream)]
            for row in kernel]


if __name__ == "__main__":
    H = [[1,0,0],[F(1,6),F(2,3),F(1,6)],[0,0,1]]
    W = [[F(i,20) for i in row] for row in [(15,1,4),(1,15,4),(15,1,4)]]
    assert all(sum(row)==1 for row in W)
    assert leakage(W)==F(17,10) < leakage(H)==F(8,3)
    for i,j in combinations(range(3),2):
        assert tv(W[i],W[j])<=tv(H[i],H[j])
    # Only a signed matrix can produce W. Third column means lost.
    T = inverse(W)
    assert apply(H,T)==W and T[1][0]==-F(3,10)
    violation = (W[0][0]+W[2][0])/6-W[1][0]
    assert violation == F(1,5)
    replacement = [[F(3,5),F(1,5),F(1,5)],[0,F(4,5),F(1,5)],[F(3,5),F(1,5),F(1,5)]]
    fit = apply(H,replacement)
    assert margin(W,fit) == violation*F(3,4)==F(3,20)
    print("D(W), D(H), signed row", leakage(W), leakage(H), T[1])
    print("gap, exact distance, fixed-event tail at n=100", violation, margin(W,fit),
          exp(-2*100*float(violation)**2/(1+2/36)))
    # Strict exhaustion: a power exactly matching the stock is insufficient.
    for g,cap in [(1.5,10000),(2,10000),(2,49)]:
        t = floor(log(1+(g-1)*cap/7,g))+1
        assert 7*(g**(t-1)-1)/(g-1) <= cap < 7*(g**t-1)/(g-1)
        print("deterministic path",g,cap,t)
