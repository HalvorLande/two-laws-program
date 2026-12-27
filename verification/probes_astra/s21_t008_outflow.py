"""When a product inequality bounds the number of input sectors."""
from itertools import product
from fractions import Fraction as F
import numpy as np

checks = []


def check(label, test):
    if not test:
        raise AssertionError(label)
    checks.append(label)
    print("[PASS]", label)


norm = np.linalg.norm
pi = np.pi
adj = lambda A: A.conj().T


def conv(a,b):
    return {q:sum(x*b.get(q-i,0) for i,x in a.items())
            for q in {i+j for i in a for j in b}}


def audit(row):
    n = len(row)//2
    a = dict(enumerate(row,-n))
    c = conv(a,a)
    K = max(F(c[q],a[q]) for q in a)
    # sqrt( c[q] c[-q] ) controls the convolution of geometric means.
    g = {i:np.sqrt(float(a[i]*a[-i])) for i in a}
    b = conv(g,g)
    assert all(b[i]**2<=c[i]*c[-i]+1.e-6 for i in a)
    assert len(a)*min(a.values()) <= sum(g.values())+1e-9 <= 2*float(K)+1e-8
    assert 2*sum(b[i] for i in a) >= sum(g.values())**2-1e-8
    return sum(a.values())/K


if __name__ == '__main__':
    for n in (1,2,3):
        worst = max(audit(r) for r in product([1,4,25],repeat=2*n+1))
        worst = max(worst,audit([10**i for i in range(2*n+1)]))
        check(f"geometric symmetrization n={n}, worst original sum/K={float(worst):.2f}",
              worst>2)
    for n in (2,10,100):
        a = {i:1 for i in range(-n,n+1)}
        c = conv(a,a)
        # Scaled K=2, external shifts +/- L, endpoint support outside the input.
        L=5*n+1
        end = {**a, **{i+s:len(a) for i in c for s in (L,-L)}}
        shifts = {L:F(1,2),-L:F(1,2)}
        out = conv(end,shifts)
        check(f"charged outflow escapes input interval n={n}",
              all(c[i]<=2*out[i] for i in c) and sum(a.values())>2*2)
        # Without new sectors, no shifted output can be used twice in the sum.
        restricted = conv(a,{1:F(1,3), -1:F(2,3)})
        check("sum contraction for covered endpoints", sum(restricted.get(i,0)
              for i in a)<=sum(a.values()))
        # Only conjugate pairs allowed under a correlated supply constraint.
        # Huge neutral degeneracy permits many pairs, but neutral-neutral missing.
        sparse = dict(a)
        sparse[0]=2*n
        check("supply restriction defeats Cartesian input count",
              sum(sparse[i]*sparse[-i] for i in sparse if i)!=conv(sparse,sparse)[0]
              and sum(sparse[i]*sparse[-i] for i in sparse if i)<=sparse[0])
    print(f"{len(checks)}/{len(checks)} checks passed")
