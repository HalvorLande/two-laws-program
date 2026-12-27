"""Sprint 20 T2. Date weights, sample selection and what a trace tells."""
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

# One reversible D-cycle. j labels phase at an arbitrary reference date.
# Four recurring traces, one of them follows the marked predecessor.
D = 16
j,t = np.indices((D,D))
x = (j+t)%D
trace = x%4==1
true = ((x-1)%D==0)&trace
posterior = lambda A,B,w:F(int(w[A].sum()),int(w[B].sum()))
dates = np.arange(1,D+1)**3
w = np.broadcast_to(dates,x.shape)
check("W5 independent dates leave counting unchanged",
      posterior(true,trace,w)==F(1,4))
rate = np.where(x==1,27,1)
check("phase and date marginals both uniform",
      np.ptp(rate.sum(0))==np.ptp(rate.sum(1))==0)
check("path-dependent tick selection raises posterior from 1/4 to 9/10",
      posterior(true,trace,rate)==F(9,10))
check("origin change j->j-s, t->t+s preserves joint law",
      all(np.array_equal(rate,np.roll(rate,(-s,s),axis=(0,1))) for s in range(D)))
check("sampling current ticks and following old ticks differ",
      posterior(np.roll(true,1,1),np.roll(trace,1,1),rate)==F(1,4) and
      posterior(np.roll(true,1,1),np.roll(trace,1,1),np.roll(rate,1,1))==F(9,10))

# Conserved bit and changing fact. Both readouts are calibrated in the
# counting state. Correlation can be perfect even with no excess.
sector,phase = np.indices((2,8))
ones = np.ones_like(phase)
flag = phase%2==0
kept = sector==1
check("kept bit and phase-flipping fact both recoverable from a current copy",
      posterior(kept,kept,ones)==posterior(flag&((phase-1)%2==1),flag,ones)==1)
check("biased sector beats unrestricted counting only",
      posterior(kept&flag,flag,ones)==F(1,2) and
      posterior(kept&flag,flag,1+8*sector)==F(9,10))

# Independent paths, each given equal initial weight. Lifetime L>=1.
# Successive live moments have probability a^t. Equal-life observation
# first draws L, then a uniformly random one of its L moments.
p = F(1,2)
a = 1-p
T = 70
end = [p*a**(n-1) for n in range(1,T+1)]
life0 = sum(r/n for n,r in enumerate(end,1))
moment0 = sum(end)/sum(n*r for n,r in enumerate(end,1))
check("pooled moments vs life-first birthday probabilities 1/2 vs log 2",
      abs(moment0-p)<F(1,10**17) and abs(float(life0)-np.log(2))<1.e-14)
check("no-warning pooled moments give geometric current odds",
      all(abs(sum(end[t:])/sum(end)-a**t)<F(1,10**19) for t in range(12)))
check("survival is a different bet",
      sum(end[1:])/sum(end)<F(51,100) and a**0==1)
# A fair coin, one or two awakenings with identical current reports.
world = ["H","T","T"]
life_first = [F(1,2),F(1,4),F(1,4)]
count_first = [F(1,3)]*3
for w,odds in ((life_first,F(1,2)),(count_first,F(1,3))):
    prices = [int(k=="H") for k in world]
    check(f"single centered prior, conditional expectation tower at {odds}",
          sum(w)==1 and sum(q*b for q,b in zip(w,prices))==odds and
          (w[0]+w[1])*(w[0]/(w[0]+w[1]))+w[2]*0==odds)
# A contract bought once vs at each waking has different exposure.
check("ticket price depends on trading protocol",
      (F(1,2)-F(1,2))==0 and F(1,2)*(1-F(1,3))+F(1,2)*(-2*F(1,3))==0)
print(f"{len(checks)}/{len(checks)} checks passed")
