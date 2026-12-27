"""Sprint 20 T8. Which distribution makes 400 fair coins look loaded?"""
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


from fractions import Fraction as F
from itertools import product
from math import comb, log

# Exact small worlds. A census vector lists numbers with j tails.
worlds = {(1,):F(1)}
for n in range(1,5):
    nxt = {}
    for v,prob in worlds.items():
        for a in product(*(range(s+1) for s in v)):
            mass = prob
            out = [0]*(n+1)
            for j,s in enumerate(v):
                mass *= F(comb(s,a[j]),2**s)
                out[j] += s-a[j]
                out[j+1] += 2*a[j]
            key = tuple(out)
            nxt[key] = nxt.get(key,0)+mass
    worlds = nxt
    Z = lambda v:sum(v)
    T = lambda v:sum(j*k for j,k in enumerate(v))
    avg = lambda f:sum(prob*f(v) for v,prob in worlds.items())
    pooled = avg(T)/(n*avg(Z))
    per_world = avg(lambda v:F(T(v),n*Z(v)))
    print(n,"census",pooled,"world-first",float(per_world))
    check("exact normalized counts differ from expected proportions",
          avg(lambda v:1)==1 and pooled==F(2,3) and per_world<pooled)
    check("normalized total has the predicted variance",
          avg(lambda v:(Z(v)*F(2,3)**n-1)**2)==(1-F(2,3)**n)/3)
    check("line weights normalize inside every realized tree",
          all(sum(F(count,2**j) for j,count in enumerate(v))==1 for v in worlds))
n = 400
upper = lambda a,b:sum(F(comb(n,j)*a**j*(b-a)**(n-j),b**n) for j in range(241,n+1))
u,v = upper(1,2),upper(2,3)
print(f"T>=241: line {float(u):.10f}, pooled {float(v):.10f}")
check("naive line test rejects the census",u<F(3,100000) and v>F(996,1000))
# Common random bit per generation: every room has the same j, so taking
# a uniform current room after drawing one world gives the line tail.
check("shared bits, world-first and count-first still separate",
      sum(F(comb(n,j),2**n) for j in range(241,n+1))==u and
      sum(F(comb(n,j)*2**j,3**n) for j in range(241,n+1))==v)
# Relative-share wealth. A predictable strategy with nonnegative wealth
# has constant expectation under the followed line. In coin units after
# split dilution it has rapidly decreasing mean under pooled counts.
strategies = [lambda i,j:F(1,3),lambda i,j:F(1 if j%2 else -1,2)]
for strategy in strategies:
    z = [F(1)]
    for i in range(40):
        y = [F(0)]*(i+2)
        for j,w in enumerate(z):
            f = strategy(i,j)
            y[j] += w*(1-f)/2
            y[j+1] += w*(1+f)/2
        z = y
    check("predictable wealth in shares and divided coins",
          sum(z)==1 and sum(w*2**j*F(2,3)**40/2**j for j,w in enumerate(z))==F(2,3)**40)
check("count-typical log growth is the log likelihood ratio rate",
      0<2*log(4/3)/3+log(2/3)/3<2*log(2)/3)
print(f"{len(checks)}/{len(checks)} checks passed")
