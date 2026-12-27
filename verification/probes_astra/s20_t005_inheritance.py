"""S20 T5. Two admissible settlement rules on the same finite spatial tree."""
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

# All money payoffs are signed final balances. No exchange after copying.
# Fair coin H or T. T builds two simultaneous, causally separate sites.
P = [F(1,2),F(1,4),F(1,4)]
V = [F(1,3)]*3
event = [0,1,1]
mean = lambda p,x:sum(a*b for a,b in zip(p,x))
ticket = lambda x:[z-x for z in event]
coin = ticket(F(1,2))
divided = [coin[0],coin[1]/2,coin[2]/2]
check("replicated coin and divided coin both fair before the split",
      mean(P,coin)==mean(V,divided)==0 and mean(V,coin)!=0)
check("copy the debt, then short the coin at the root: loss on every line",
      [g-c for g,c in zip(ticket(F(2,3)),coin)]==[F(-1,6)]*3)
check("divide the debt: the volume ticket has a positive state-price witness",
      mean(V,ticket(F(2,3)))==mean(V,divided)==0 and min(V)>0)
check("divided settlement instead rejects 1/2 for the new ticket",
      [c-F(4,3)*b for c,b in zip(ticket(F(1,2)),divided)]==[F(1,6)]*3)
# Any attainable root hedge that is fair in original units, including
# asymmetric zero-sum tickets on copy labels, stays fair in V on division.
check("no future pooling or clairvoyance used",
      all(mean(V,[a,F(b,2),F(c,2)])==0 for a,b,c in product(range(-4,5),repeat=3)
          if mean(P,[a,b,c])==0))

# General finite-tree accounting. At each split inherit 1/k^alpha.
# The local conversion factor R is determined by preceding splits alone.
# Lines describe a fair coin, then one or three copies, then local coins.
lines = []
for c in (0,1):
    k = (1,3)[c]
    for copy,d in product(range(k),(0,1)):
        prob = F(1,2*k)*(F(2,3) if d else F(1,3))
        m = (1,2)[d]
        for j in range(m):
            lines.append((prob/m,[(1,c),(k,c),(k*m,d)]))
for alpha in (0,1,2):
    den = sum(p*sum(k**alpha for k,a in nodes) for p,nodes in lines)
    x = sum(p*sum(k**alpha*a for k,a in nodes) for p,nodes in lines)/den
    # One unit paid at each local showing. Compare terminal amounts.
    W = [p*nodes[-1][0]**alpha for p,nodes in lines]
    G = [sum((a-x)*F(k,nodes[-1][0])**alpha for k,a in nodes)
         for p,nodes in lines]
    Y = [(nodes[0][1]-F(1,2))/nodes[-1][0]**alpha for p,nodes in lines]
    check(f"alpha={alpha}: root fair and trace fair in same terminal valuation",
          min(W)>0 and mean(W,Y)==mean(W,G)==0)
    print("alpha",alpha,"posterior",x)

# Orthogonal alternatives versus coexisting copies in one alternative.
for k in (1,2,4,8):
    psi = np.sqrt([.4]+[.6/k]*k)
    proj = np.diag([0]+[1]*k)
    born = psi@proj@psi
    # In the spatial case the Born law has only two alternatives. The
    # diagonal observable counts actual reports, not orthogonal labels.
    state = np.sqrt([.4,.6])
    reports = state@np.diag([0,k])@state/(state@np.diag([1,k])@state)
    check("Born split conserves norm, count ratio uses another observable",
          abs(born-.6)<1.e-12 and abs(reports-.6*k/(.4+.6*k))<1.e-12)

# A watcher with two inequivalent root geodesics. Every later split
# locally preserves the incoming mass, independently of root mixing.
for a in (F(1,5),F(4,5)):
    masses = [a/2]*2+[(1-a)/3]*3
    check("equal daughter shares leave inequivalent root weights free",
          sum(masses)==1 and sum(masses[:2])==a)
print(f"{len(checks)}/{len(checks)} checks passed")
