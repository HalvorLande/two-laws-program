"""T13. Overlap, clocked return path, thermal horizon and service budget."""
from fractions import Fraction as F
from itertools import product
from math import exp, expm1, log, log1p, isclose
from scipy.stats import poisson


def vote(a,b,c):
    return int(a+b+c >= 2)


def shared(bits):
    a,b,c,d,e = bits
    return vote(vote(a,b,c), vote(a,b,d), vote(a,b,e))


def maj(p):
    return p*p*(3-2*p)


def block(p):
    return p*p+2*p*(1-p)*maj(p)


def iterate(f,x,n):
    for _ in range(n):
        x=f(x)
    return x


def checks():
    words = list(product([0,1],repeat=5))
    for i in range(5):
        assert any(shared(w)!=shared(w[:i]+(1-w[i],)+w[i+1:]) for w in words)
    for p in [F(1,20),F(1,5),F(2,5)]:
        # Clocked feedback: vote, broadcast, individual flips, then vote again.
        for parent in [0,1]:
            law = {}
            for w in words:
                d = sum(x != parent for x in w)
                law[w] = p**d*(1-p)**(5-d)
            assert sum(law.values())==1
            assert sum(v for w,v in law.items() if shared(w)!=parent)==block(p)<p
        assert sum(shared(w)==1 for w in words)==16
    e = float(block(F(1,5)))
    assert isclose(iterate(maj,.2,2),.030198272)
    print("depth 2: shared/disjoint",e,iterate(maj,.2,2))
    print("depth 10: shared/disjoint",iterate(block,.2,5),iterate(maj,.2,10))
    # A symmetric return error toggles parity of the public value over successive ticks.
    assert isclose(iterate(lambda z: e+(1-2*e)*z,0.,10),(1-(1-2*e)**10)/2)
    print("ten renewal cycles, endpoint error", (1-(1-2*e)**10)/2)


def inverse_increasing(f,target,hi):
    lo = 0.
    assert f(lo)<=target<=f(hi)
    for _ in range(90):
        mid = (lo+hi)/2
        if f(mid)<target:
            lo=mid
        else:
            hi=mid
    return hi


def thermal():
    leaves, all_nodes, active = 3**10, (3**11-1)//2, 13
    passive = all_nodes-active
    budget, delta = 1e6, .01  # dimensionless attempt exposure nu*tau
    print("nodes total/passive/active",all_nodes,passive,active)
    for n in [leaves,passive]:
        b=log(n*budget/(-log1p(-delta)))
        assert isclose(exp(-n*budget*exp(-b)),1-delta)
        print(n,"no flips b >=",b)
    for limit in [0,10,100]:
        lam = inverse_increasing(lambda x: poisson.sf(limit,x),delta,limit+1)
        b = log(leaves*budget/lam)
        assert isclose(poisson.sf(limit,leaves*budget*exp(-b)),delta)
        print("service cap",limit,"max mean",lam,"b >=",b)
    for f,n in [(maj,10),(block,5)]:
        p = inverse_increasing(lambda x: iterate(f,x,n),delta,.5)
        b = log(2*budget/(-log1p(-2*p)))
        flip = -.5*expm1(-2*budget*exp(-b))
        assert isclose(iterate(f,flip,n),delta,abs_tol=1e-13)
        print(f.__name__,"terminal only: leaf p, b >=",p,b)
    print("idealized count ratio",all_nodes/active)
    assert all_nodes==88573 and passive==88560 and leaves==59049


if __name__=="__main__":
    checks()
    thermal()
