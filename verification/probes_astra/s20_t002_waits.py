"""Sprint 20 T2. Tail hazards, bounded waits and placement of records."""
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

# Conditional residual age on a two-state clock. Geometric tail after
# a finite prefix. Compare r_n = P(age-n even | age>=n) for all n.
def clock(hazards, tail):
    r = [1/(2-tail)]
    for h in reversed(hazards):
        r.append(h+(1-h)*(1-r[-1]))
    return r[::-1]


p = F(1,7)
q = F(3,4)
r = clock([p]*16,p)
check("two phases suffice, no full date observable",set(r)=={F(7,13)})
h = [F(0),p,q,F(1,2)]*4
r = clock(h,p)
check("recover every age-specific hazard from the pair of wait odds",
      [(a+b-1)/b for a,b in zip(r,r[1:])]==h)
# Only a finite initial battery. Swap + tiny mass at two later ages with
# the same parity. All earlier residual phase distributions stay identical.
for N in (2,8,64):
    d = p*(1-p)**(N+4)/2
    def even(n):
        extra = [(N+2,d),(N+4,-d)]
        top = (1-p)**n/(2-p)+sum(w for t,w in extra if t>=n and (t-n)%2==0)
        bot = (1-p)**n+sum(w for t,w in extra if t>=n)
        return top/bot
    check(f"all waits through {N} pass despite a later violation",
          all(even(n)==1/(2-p) for n in range(N+1)) and even(N+3)!=even(0))

# No start. One tick of known dynamics can move any fixed preparation
# arbitrarily little even when the phase mean is far from it.
N = 1000
theta = pi/(10**5*N)
f = (1+np.cos(theta*np.arange(N+1)))/2
check("no uniform finite detection margin on a qubit",
      max(1-f)<1.e-9 and abs(np.cos(theta*10**5*N)+1)<1.e-12)
# Markov realization versus law. Every prescribed finite word is possible
# in an iid binary chain. This run witnesses rare-window selection.
bits = np.random.default_rng(20).integers(2,size=2**17)
windows = np.convolve(bits,np.ones(12,dtype=int),mode="valid")
check("one fixed chain, very different selected windows",
      min(windows)==0 and max(windows)==12 and abs(bits.mean()-.5)<.01)

# Make period D=4R. Four traces per cycle, exactly one true at t=0.
# The trace rarity exp(-K)=1/R is identical in each rearrangement.
for R in (16,128,1024):
    a = F(R-1,R)
    good = lambda times: 1/sum(a**n for n in times)
    early = good(range(4))
    late = good((0,4*R-3,4*R-2,4*R-1))
    print("R",R,"early",float(early),"late",float(late))
    check("same trace rarity, same discount, different reliability",
          early<F(3,10) and late>F(9,10))
# The prefix threshold cannot decay at 1/R if false opportunities
# immediately follow the real one. With delayed false opportunities it can.
check("discount near half required for a cluster, independent of period",
      1/sum(F(3,5)**n for n in range(4))<F(1,2)<1/sum(F(1,2)**n for n in range(4)))
print(f"{len(checks)}/{len(checks)} checks passed")
