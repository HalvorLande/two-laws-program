"""S23 T2. Same size table, opposite escape. Finite permutations are unitaries."""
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


def ladder(X,post,transmit):
    d = [2**j for j in range(X+1)]+[post]
    start = np.cumsum([0]+d)
    shell = np.repeat(np.arange(len(d)),d)
    p = np.arange(len(shell))
    for j in range(X+1):
        count = max(1,d[j]//4) if j<X else 1
        l = start[j+1]
        # top slots go up, bottom slots go down
        a,b = np.arange(l-1,l-count-1,-1),np.arange(l,l+count)
        p[a],p[b] = b,a
    out = np.arange(len(shell))
    if transmit:
        for j in range(1,X+1):
            a,b = start[j],start[j+1]-1
            out[a],out[b] = b,a
        out[start[-2]:] = np.roll(out[start[-2]:],-1)
    p = out[p]
    assert sorted(p)==list(range(len(shell)))
    counts = Counter(zip(shell.tolist(),shell[p].tolist()))
    track = [0]
    while p[track[-1]]!=0:
        track.append(p[track[-1]])
    return counts,shell[track].tolist()


for X in (5,9,14):
    T = 301
    table,c = ladder(X,T,False)
    same,s = ladder(X,T,True)
    check(f'X={X} identical count matrices',table==same)
    check(f'X={X} trapped or ballistic',c==[0,1] and
          s==list(range(X+1))+[X+1]*T+list(range(X,0,-1)))
    check(f'X={X} exact drift in both tables',
          all(sum(F(table[i,j],2**j) for j in range(i-1,i+2))==1 for i in range(3,X)))
    check(f'X={X} histories disagree with both tables',s[4]==4 and F(table[3,4],8)==F(1,4))

# One hole at the bottom. Route all but one upgoing flow back across each cut.
u = [1,1,1,2,5,8,16]
d = [2**i for i in range(len(u))]
down = [0]+[a-1 for a in u[:-1]]
stay = [b-a-c for b,a,c in zip(d,u,down)]
check('one hole only',min(stay)>=0 and stay[0]+down[1]==0 and
      all(u[j-1]+stay[j]+down[j+1]==d[j] for j in range(1,len(d)-1)))
check('defect does not set each drift',F(stay[4]+2*down[4],16)+F(u[4],32)==F(29,32)!=F(15,16))

# Actual Opus parting predicate. The twin is a bijection on ALL labels.
x,share = 16,16
D = 2**x
parents = [k for k in range(D) if k&3 in (1,2) and (k>>3)&1023<share]
def mix(k):
    y = (k*17+31)%D
    return y^(y>>(x//2+1))
pairs = [(mix(k),mix(k^(k>>1))) for k in parents]
m = len(pairs)
check('actual split selects only stays',m==D*share//2048 and all(k&7 and k&3!=3 for k in parents))
check('mutual information ln m conditional on splitting',
      len(set(pairs))==len(set(a for a,b in pairs))==len(set(b for a,b in pairs))==m)
check('conditional TV against product of marginals',1-1/m>.998)
print('conditioned support',m,'of',D**2,'marginal TV from flat',1-m/D)

# Nondemolition single-site masking. Even parity strings paired with complements.
n = 6
code = np.zeros((2**n,2**(n-2)))
for j,i in enumerate(k for k in range(2**(n-1)) if bin(k).count("1")%2==0):
    code[[i,2**n-1-i],j]=2**-.5
check('isometry',norm(code.T@code-np.eye(16))<1e-12)
for a in range(n):
    A = np.moveaxis(code.reshape((2,)*n+(16,)),a,0).reshape(2,-1,16)
    assert norm(np.einsum('aei,bej->abij',A,A)-np.eye(2)[:,:,None,None]*np.eye(16)/2)<1e-12
check('every site flat for every input including coherences',True)
print(f"{len(checks)}/{len(checks)} checks passed")
