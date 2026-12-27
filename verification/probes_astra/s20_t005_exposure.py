"""S20 T5. Finite-horizon losses, age cutoffs and hidden capacity."""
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
from math import comb

p = q = F(1,10)
x = p/(p+(1-p)*q)
for T in (9,10,40):
    a = [F(comb(T,i))*q**i*(1-q)**(T-i) for i in range(T+1)]
    G = [1-x-x*i for i in range(T+1)]
    mu = sum(w*g for w,g in zip(a,G))
    check("negative mean after crossover with positive no-false path",
          mu==1-x-x*q*T and mu<=0 and a[0]>0 and G[0]>0 and G[-1]<0)
    hedge = [mu-g for g in G]
    check("exact compensation yields constant total if available",
          sum(w*h for w,h in zip(a,hedge))==0 and
          all(g+h==mu for g,h in zip(G,hedge)))
    print(T,"mean",float(mu),"strictly profitable buyer fraction",float(a[0]))
# Correlated opportunities: half the worlds never see a false trace.
for T in (10,10000):
    good = 1-x
    bad_mean = good-2*q*T*x
    check("constant marginal q need not produce eventual almost sure loss",
          (good+bad_mean)/2<0 and good>0)
# Exactly nine extra dates and a geometric end with mean lifetime 10
# agree for this ticket, although their survival functions differ.
check("same expected payoff under two distinct lifetime laws",
      (1-p)/p==9 and 1-x-x*q*9==0 and (1-p)**10>0)
# A memory after t ticks with f false events, no exterior clock. If it
# must read both elapsed time and purse, disjoint internal labels needed.
for T in (15,63):
    states = {(t,1-x-x*f) for t in range(T+1) for f in range(t+1)}
    check("exact autonomous time and balance register costs a triangular count",
          len(states)==(T+1)*(T+2)//2 and len({z for _,z in states})==T+1)
# Pooled finite total has a common vanishing-discount limit by domination.
# A prefix average alone can also converge for infinite recurring traces.
N = 2000
a = np.arange(N)
tick = (a%2==0)
check("recurring trace need not oscillate",tick.mean()==.5)
# Finite totals, but age preference fixed vs flattened.
check("summability alone does not select a uniform relative weighting",
      F(1,1)/(1+F(1,2)**10)!=F(1,2))
# Count all births through T, per age. Work in units of L^T.
L = 3.
for b in (1.,3.,4.):
    T = 180
    j = np.arange(T+1)
    c = (b/L)**j*(1-L**(-(T-j+1)))
    w = c/c.sum()
    if b<L:
        ok = abs(w[0]-(1-b/L))<1e-12
    elif b==L:
        ok = abs(w@j-T/2)<1 and w[0]<.01
    else:
        ok = w@j>T-6 and w[0]<1e-18
    check(f"cutoff age regimes for b={b:g}",ok)
    print(b,w[0],w@j)
# Changing from t to a length increment u=c_i t inside each type
# changes both the effective exponent and the observational Jacobian.
for c in (.25,.5,1.):
    r = 2/3**c
    check("same background and pocket rates, different cutoff clock",
          (r>1)==(c<np.log(2)/np.log(3)))
print(f"{len(checks)}/{len(checks)} checks passed")
