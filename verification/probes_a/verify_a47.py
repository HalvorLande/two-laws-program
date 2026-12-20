"""A47. Exact sign-table, scheduling and funded-test certificates."""
from fractions import Fraction as Q
from itertools import product
from math import comb
import numpy as np


def tables():
    checked = 0
    for n in range(1,26):
        for pp in range(n+1):
            for pm in range(n-pp+1):
                for mp in range(n-pp-pm+1):
                    mm = n-pp-pm-mp
                    m1 = Q(pp+pm-mp-mm,n)
                    m2 = Q(pp+mp-pm-mm,n)
                    D = Q(pm+mp,n)
                    z = 1-2*D
                    mu = (m1+m2)/2
                    assert abs(mu)==Q(abs(pp-mm),n)<=1-D
                    assert mu**2 <= 1-D
                    if m1==m2:
                        # Upper second moment via deterministic equal signs
                        # on the diagonal and fair opposite signs off it.
                        assert pm==mp
                        lift = (Q(pp,n),D/2,D/2,Q(mm,n))
                        assert lift==tuple(Q(k,n) for k in (pp,pm,mp,mm))
                        assert mu**2-z <= (1-D)-z == D
                    checked+=1
    print(checked,"four-cell tables. Matched mean, magnitude and second-moment endpoints passed.")


def channel():
    # Full two-call maps, including their action on entangled inputs.
    I = np.eye(2,dtype=int)
    Z = np.diag([1,-1])
    J = I[::-1]@Z
    def mat(sign):
        def apply(x):
            t = x+J@x@J.T
            return t if sign==1 else Z@t@Z
        return np.column_stack([apply(e).flatten() for e in np.eye(4,dtype=int).reshape(4,2,2)])
    plus,minus = mat(1),mat(-1)  # twice each map
    r = np.outer(I.flatten(),I.flatten())  # twice depolarization
    assert np.array_equal(plus+minus,2*r)
    agree = np.kron(plus,plus)+np.kron(minus,minus)
    opposite = np.kron(plus,minus)+np.kron(minus,plus)
    assert np.array_equal(agree+opposite,4*np.kron(r,r))
    # Both one-wire marginals of the opposite mixture are replacement.
    for v in (np.kron(I.flatten(),J.flatten()),np.kron(J.flatten(),I.flatten())):
        assert not (opposite@v).any()
    jj = np.kron(J.flatten(),J.flatten())
    assert np.array_equal(opposite@jj,-8*jj)
    assert np.array_equal(agree@jj,8*jj)
    # Balanced mode distributions over (+,+), (-,-), opposite joint channel.
    A = (Q(1,4),Q(1,4),Q(1,2))
    G = (Q(1,2),Q(1,2),Q(0))
    assert sum(abs(a-g) for a,g in zip(A,G))/2==Q(1,2)
    print("Two-call identity on 16 basis elements and TV=1/2 perfect attack passed.")


def schedules():
    checked = 0
    # a,g denote visible burst probabilities, f is missed audit probability.
    # d is the *unconditional within audit* observed disagreement mass.
    # u and v split active game traffic into pure and opposite-sign labels.
    for n in range(1,17):
        for a,g in product(range(n+1), repeat=2):
            for d in range(a+1):
                A = (a-d,d,n-a)
                losses = {}
                for v in range(g+1):
                    G = (g-v,v,n-g)
                    tv = sum(abs(x-y) for x,y in zip(A,G))//2
                    losses[v] = tv
                    assert abs(a-g)<=tv
                    assert d+max(g-a,0)<=v+tv
                assert losses[0] == max(a,g)-min(g,a-d)
                for cap in range(abs(a-g),n+1):
                    best = min(v for v in losses if losses[v]<=cap)
                    assert best==max(0,d+max(0,g-a)-cap)
                    checked+=1
    for k,delay,short in [(5,3,14),(6,1,4)]:
        assert k*10+short==64 and k*(10+delay-1)<64<=k*(10+delay)
        for a in range(101):
            for cap in range(101):
                g = max(0,a-cap)
                assert abs(a-g)<=cap and (g==0 or abs(a-(g-1))>cap)
                assert short*g==max(0,short*(a-cap))
    print(checked,"finite service budgets. Sharp cover and joint leakage frontiers passed.")


def funding():
    # δ + e <= 1/10, q + sqrt(2)/264 * D <= pC + (4/15)*sqrt(2)/264.
    assert 2*139657**2+69727==197505**2
    assert 1584**2+17696==2*1124**2
    assert (1124*Q(497,1980),399*495)==(Q(139657,495),197505)
    assert Q(163,2**19)<Q(1,512)
    # Conditional power guarantee at p >= 0.85355 and effective disagreement >= 1/2.
    p = Q(17071,20000)
    mu = (1124*p-961+3)/2
    second = (163**2*p+961**2*(1-p)+36)/2
    K,n = 2**18,6000000
    assert mu-second/(K-961)>Q(3,8)
    # (1-3/(8K))^(-n) = (1+3/(8K-3))^n
    lower = sum(comb(n,j)*Q(3,8*K-3)**j for j in range(26))
    miss = Q(64,3)/lower
    assert miss<Q(1,250)
    print("Reciprocal miss upper bound",float(miss),"at",n,"trials.")
    # Four-way finite adaptive tree on the relaxed scalar boundary.
    # This uses a smaller demonstration threshold, not the unit error barrier.
    barrier = Q(25,512)*Q(10003,10000)
    def tree(t,w,a,D,prev):
        if Q(a,D)>=barrier:
            return Q(1),Q(a,D)
        if t==7:
            return Q(0),Q(a,D)
        j = (t+2).bit_length()-1
        d = 1<<(j+2*j.bit_length()+18)
        assert d%D==0
        w,a = w*(d//D),a*(d//D)
        b = w//K
        disagreement = (Q(1,4),Q(3,4),Q(1,2),Q(2,3))[prev]
        q = (961-6*disagreement)/1124
        probs = [q/2,(1-q)/2,disagreement/2,(1-disagreement)/2]
        pay = (163,-961,6,0)
        assert sum(probs)==1 and sum(p*y for p,y in zip(probs,pay))==0
        hit = cash = Q(0)
        for i,(p,y) in enumerate(zip(probs,pay)):
            nw,na = w-((-w*y)//K),a+b*y
            assert 0<nw<=na<2*d and nw-na<=w-a+163
            h,c = tree(t+1,nw,na,d,i)
            hit += p*h
            cash += p*c
        assert hit*barrier<=cash==Q(a,d)
        return hit,cash
    hit,cash = tree(0,24,25,512,0)
    assert 0<hit<1 and cash==Q(25,512)
    print("Adaptive stopped tree, expected cash",cash)


if __name__=="__main__":
    tables()
    channel()
    schedules()
    funding()
