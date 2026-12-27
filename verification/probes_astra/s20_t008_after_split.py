"""S20 T8. Later coins, marked stakes, and completeness after duplication."""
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

# A branch with two daughters (a,b) and one without (c). Each sees
# a coin afterwards. A prior contract may only read its own outcomes.
prob = [F(1,4),F(1,4),F(1,2)]
k = [2,2,1]
q = [F(1,3),F(1,3),F(3,4)]
lines = list(product(range(3),range(2)))
P = [prob[i]*(q[i] if z else 1-q[i]) for i,z in lines]
avg = lambda g:sum(p*y for p,y in zip(P,g))
for alpha,beta in product((0,1,2),repeat=2):
    # Trace appears once at the split with claim "duplicated", then
    # after the new coin with claim "success". Its label hides date.
    stake = [F(k[i])**(alpha-beta) for i,z in lines]
    x = avg([s*((i<2)+z) for s,(i,z) in zip(stake,lines)])/(2*avg(stake))
    def payoff(y):
        return [s*((i<2)+z-2*y) for s,(i,z) in zip(stake,lines)]
    check("D9 exact share price on a post-split coin", avg(payoff(x))==0)
    y = x+F(1,25)
    gain = payoff(y)
    # Replicate the offset by a fair root bet on duplication plus a
    # predictable local coin bet after the split. No daughter-label bet.
    cond = [F(k[i])**(alpha-beta)*(int(i<2)+q[i]-2*y) for i in range(3)]
    assert cond[0]==cond[1] and (cond[0]+cond[2])/2==avg(gain)
    root = [avg(gain)-cond[i] for i,z in lines]
    hedge = [-s*(z-q[i]) for s,(i,z) in zip(stake,lines)]
    check("off-market loss hedged locally in inherited shares",
          avg(root)==avg(hedge)==0 and
          all(g+r+h==avg(gain)<0 for g,r,h in zip(gain,root,hedge)))

# Nonexchangeable daughter data. No ticket on daughter labels, so the
# zero-price trades span only a subspace of all centered payoffs.
# Claim = daughter a, offered once after duplication in either a or b.
for r in (F(1,4),F(1,2),F(3,4)):
    W = [w*(q[i] if z else 1-q[i]) for i,z in lines
         for w in ([r/2,(1-r)/2,F(1,2)][i],)]
    value = lambda f:sum(w*f(i,z) for w,(i,z) in zip(W,lines))
    check("restricted market admits multiple shadow label prices",
          value(lambda i,z: int(i<2)-F(1,2))==0 and
          value(lambda i,z: z-q[i])==0 and
          value(lambda i,z: int(i==0)-r*int(i<2))==0 and min(W)>0)
# Row C for every forward coin is compatible with multiple date priors.
# Every line visits 0,1,2. Independent fair toss per tick. All dates
# look the same. The question 'first date?' is separate from coin odds.
for weights in ((1,1,1),(4,2,1)):
    pairs = [(bits,t,F(w,8*sum(weights))) for bits in product((0,1),repeat=3)
             for t,w in enumerate(weights)]
    check("fair past and present coins alone do not set age weights",
          all(sum(r*b[j] for b,t,r in pairs)==F(1,2) for j in range(3)) and
          sum(r for b,t,r in pairs if t==0)==F(weights[0],sum(weights)))
print(f"{len(checks)}/{len(checks)} checks passed")
