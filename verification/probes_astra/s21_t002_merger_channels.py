"""Capacity and charge counterexamples. Kerr data from arXiv:1305.5991 Tables II, III."""
from math import log, log1p, comb, sqrt
from collections import Counter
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


def multiplicity(a):
    return max(Counter(x+y for x in a for y in a).values())


def boson_bound(k,n):
    # Gibbs ceiling on average state entropy at bounded mean total occupation.
    return k*log1p(n/k) + n*log1p(k/n)


def correlated(n):
    # Inputs 0,2,...,2n. Given remnant r=0 or 2n, choose uniform signs
    # at fixed sum q-r (Dicke amplitudes). Orthogonality follows by total charge.
    means = []
    for q in range(0,2*n+1,2):
        branches = [(0,1-F(q,2*n)), (2*n,F(q,2*n))]
        plus = 0
        for r,p in branches:
            a = n+(q-r)//2
            assert 0 <= a <= 2*n and r+2*a-2*n == q
            plus += p*F(comb(2*n-1,a-1) if a else 0,comb(2*n,a))
        means.append(plus)
    return set(means) == {F(1,2)}


if __name__ == "__main__":
    check("interval gives V ordered pairs", multiplicity(range(100))==100)
    check("sparse positive spectrum gives two", multiplicity([2**i for i in range(100)])==2)
    for k in (2,10,1000,10**12):
        check(f"{k} one-particle messages, finite Gibbs envelope",
              log(k) <= boson_bound(k,1) <= log(k+1)+1 and
              log(comb(k+6,7)) <= boson_bound(k,7))
    for n in (2,10,100,500):
        check(f"{n+1} inputs, two sectors, identical individual marginals",correlated(n))
    for size in (3,7,11):
        # On the cyclic group, uniform law on q-B attains K/V = 1-TV.
        b = set(range(size//2))
        tv = max(sum(abs(F(int((q-x)%size in b),len(b))-F(1,size))
                     for x in range(size))/2 for q in range(size))
        check(f"net law TV sharp V={size}",size*(1-tv)==len(b))
    for i,f,e in [(0,.686445,4.83791),(.5999635,.857808,7.3149),
                  (.7998737,.907526,8.8794),(.969504,.944964,10.9521)]:
        h = 1+sqrt(1-i*i)
        b = 8*(1-e/100)**2*(1+sqrt(1-f*f))-4*h
        print("initial chi, delta S/(pi M^2), delta S/(pi Mirr^2), +one-way ceiling",
              i,b,2*b/h,b+2*h)
        check(f"Kerr area comparison at spin {i}",0 < b < (4.6 if i==0 else 4.5))
    # Sector cost for microcanonical bits can be extensive at an endpoint.
    check("fixed tails expensive", 100*log(2)-log(comb(100,50))<3 and
          100*log(2)-log(comb(100,0))>69)
    print(f"{len(checks)}/{len(checks)} checks passed")
