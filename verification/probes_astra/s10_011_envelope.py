"""T11. Independent LP checks of the survivor envelope and nested finite models."""
from fractions import Fraction as F
from itertools import product
from math import sqrt, exp, comb
import numpy as np
from scipy.optimize import linprog


BASE = np.array([[.5,.5,0.], [1/6,2/3,1/6], [0.,.5,.5]])


def bound(eta):
    assert 0 <= eta <= 1
    if eta >= 1/3:
        return 1.
    odds = sqrt((.5+eta)*(2/3+eta)/((.5-eta)*(1/3-eta)))
    return odds/(1+odds)


def extremum(e):
    return np.array([[.5+e,.5-e,0.], [1/6-e/2,2/3+e,1/6-e/2], [0.,.5-e,.5+e]])


def max_min_survival(h, target):
    """At fixed recall threshold maximize minimum survival over all randomized calls.

    Entry (y,i) is probability of retaining and reporting i on sample y.
    Unused row mass is failure. No assumption on which permutation is best.
    """
    c = [0.]*9+[-1.]
    A, b = [], []
    for y in range(3):
        A.append([float(z==y) for z in range(3) for i in range(3)]+[0.])
        b.append(1.)
    for i in range(3):
        A.append([-h[i,y] for y in range(3) for j in range(3)]+[1.])
        b.append(0.)
        A.append([h[i,y]*(target-int(i==j)) for y in range(3) for j in range(3)]+[0.])
        b.append(0.)
    opt = linprog(c, A_ub=A, b_ub=b, method="highs")
    assert opt.success, opt.message
    return -opt.fun


def envelope_checks():
    rng = np.random.default_rng(110)
    for e in [0,.01,.05,.10,1/6,.20,.30,.33]:
        h = extremum(e)
        t = bound(e)
        assert abs(abs(h-BASE).sum(axis=1).max()/2-e) < 1e-12
        r = t/(1-t)
        keep = np.array([1,(.5+e)/(r*(.5-e)),1])
        keep /= max(keep)
        acc = h.diagonal()*keep/(h@keep)
        assert np.allclose(acc, t, atol=1e-12, rtol=0)
        assert max_min_survival(h,t)>1e-4
        assert max_min_survival(h,t+1e-5)<1e-7
        for _ in range(15):
            delta = rng.dirichlet([.3,.3,.3],3)-BASE
            scale = np.minimum(1,2*e/abs(delta).sum(axis=1))
            candidate = BASE + scale[:,None]*delta
            assert max_min_survival(candidate,t+1e-5)<1e-7
        print(f"TV {e:.6f}   robust supremum {t:.8f}")
    assert abs(bound(0)-(2-sqrt(2)))<1e-12
    assert abs(bound(1/6)-sqrt(10)/(1+sqrt(10)))<1e-12
    limiting = extremum(1/3)
    assert max_min_survival(limiting,.999)>0
    assert max_min_survival(limiting,1.) < 1e-9
    assert max_min_survival(np.eye(3),1.)>.999
    t = bound(.01)
    tail = sum(comb(200,k)*t**k*(1-t)**(200-k) for k in range(140,201))
    print("at least 140 correct per 200 survivors, binomial and Hoeffding upper bounds",
          tail,exp(-400*(.70-t)**2))


def nested(k):
    """k public prefixes with a hidden bit below the finest, exact stationary flows."""
    states = list(product((0,1),repeat=k+1))
    pi = {x:F(9**sum(x),10**len(x)) for x in states}
    assert sum(pi.values())==1
    flows = {}
    for x in states:
        for j in range(k+1):
            speed = 1+(x[j-1] if j else 0)
            y = x[:j]+(1-x[j],)+x[j+1:]
            leak = speed
            repair = speed*(14 if x[j]==0 else F(2,3))
            flows[x,j] = (y, leak, repair)
    for (x,j),(y,leak,repair) in flows.items():
        _, l, r = flows[y,j]
        assert pi[x]*(leak+repair)==pi[y]*(l+r)
    for depth in range(1,k+1):
        blocks = {}
        for x in states:
            signature = tuple((y[:depth],leak,repair)
                              for y,leak,repair in (flows[x,j] for j in range(depth)))
            assert blocks.setdefault(x[:depth],signature)==signature
        assert len(blocks)==2**depth
        assert len(states)//len(blocks)>=2
        j = depth-1
        drift = sum(pi[x]*flows[x,j][1]*(1-2*x[j]) for x in states)
        assert drift<0
    print(k,"nested public levels, dimension",len(states))


def weak_nesting(k):
    """Successively separate pairs. Every layer has two or more states per block."""
    cells = range(k+1)
    d = 2*len(cells)
    # Two independent reset clocks: uniform rate 1 and biased rate 9.
    bias = [F(99,100)]+[F(1,100*k)]*k
    stationary = [(F(1,k+1)+9*b)/10 for b in bias]
    assert sum(stationary)==1 and stationary[0]>F(4,5)>F(1,k+1)
    previous = [0]*d
    for layer in range(1,k+1):
        labels = [min(x//2,layer) for x in range(d)]
        assert len(set(labels)) == layer+1
        assert min(labels.count(b) for b in set(labels))==2
        assert all(previous[x]==min(labels[x],layer-1) for x in range(d))
        previous = labels
    print(k,"weak levels, dimension",d)


if __name__=="__main__":
    envelope_checks()
    for k in (1,3,6,10):
        nested(k)
        weak_nesting(k)
