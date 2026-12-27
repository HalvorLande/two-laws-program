"""S23 T2. Last two independent rounds. Bounds uniform in earlier states."""
from math import comb, log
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


def kernel(t,j):
    # lazy walk from 1 to j, stopped at 0
    if j<1 or j>t+1:
        return 0
    return (comb(2*t,t+j-1)-comb(2*t,t+j+1))/4**t


def bounds(q,g):
    # P-1/q after g layers, no wrap. For length 2j retain >= j-1 parents.
    k = q/(1+q*q)
    r = (2*k)**2
    m = min(1/q, k*k*(1+1/q)**2)-1/q**2
    t = g-1
    lo = k*r**t*kernel(t,1)*m
    hi = k*r**t*sum(kernel(t,j)*(q**(1-j)+r**t) for j in range(1,g+1))
    return lo,hi


def mean(q,g,product):
    # Independent backward recursion on a long line. Input a product or fully mixed.
    from functools import lru_cache
    k = q/(1+q*q)

    @lru_cache(None)
    def f(rounds,t,l,m):
        if m==0:
            return 1.
        if rounds==0:
            return 1. if product else q**(-m)
        r = l+m
        if t:
            L = [(l-1,k),(l+1,k)] if (l-1)%2==t%2 else [(l,1)]
            R = [(r-1,k),(r+1,k)] if (r-1)%2==t%2 else [(r,1)]
        else:
            L = [(l//2,k),(l//2+1,k)] if l%2 else [(l//2,1)]
            R = [(r//2,k),(r//2+1,k)] if r%2 else [(r//2,1)]
        return sum(a*b*f(rounds-int(t==0),t-1 if t else g,x,y-x)
                   for x,a in L for y,b in R)

    return sum(f(2,g,l,1) for l in range(4))/4 - 1/q


w = np.array([1.])
for t in range(121):
    assert np.allclose(w,[kernel(t,j) for j in range(1,t+2)],atol=1e-14)
    w = np.convolve(w,[.25,.5,.25])[1:]
check('reflection formula t=0..120',True)
for q in (2,3,5):
    k = q/(1+q*q)
    r = (2*k)**2
    for g in (1,2,4,8,12):
        lo,hi = bounds(q,g)
        a,b = mean(q,g,False),mean(q,g,True)
        assert 0<lo<=a+1e-15 and a<=b+1e-15 and b<=hi+1e-15
        print(q,g,'lower, flat, product, upper',lo,a,b,hi)
    check(f'q={q}, two rounds bracket pointwise examples',True)
    check(f'q={q}, fresh last round HS gap',all(bounds(q,g)[0]>0 and
        mean(q,g,False)+1e-15>=(q-1)/q/(q*q+1)**(g+1) for g in range(1,10)))
    # log rate from bounds, normalizing the power
    for a in (0,1):
        scaled = [log(bounds(q,g)[a])+1.5*log(g) for g in (80,160)]
        check(f'q={q}, rate side {a}',abs(np.exp((scaled[1]-scaled[0])/80)-r)<.001)
print(f"{len(checks)}/{len(checks)} checks passed")
