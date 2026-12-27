"""S16 T11. Fixed-D integrality audit, uniform curvature bound and coherent channel test."""
from fractions import Fraction as F
from math import lcm, gcd, log, ceil, floor
from itertools import product
import numpy as np

checks = []
def check(label,ok,*data):
    assert ok,(label,data)
    checks.append(label)
    print("PASS",label,*data)


# T10 A: h1 is a linear tilt times a symmetric envelope. Only mean=3/2 enters.
P = (F(5,7),F(0),F(1),F(2,7))
lev = (0,2,1,3)
D = sum(2**(8-j)*(9-j) for i,c,k in product(lev,range(3),range(4)) for j in [i+c+k])
mult = (1,2,2,1)
def count(w):
    return sum(x*m for x,m in zip(w,mult))


def fitted(mean):
    a = [F(1)]
    for c in range(3):
        lo,hi = [sum((p if b==0 else 1-p)*F(2)**(-e)*(9-e-c-mean)
                     for e,p in zip(lev,P)) for b in range(2)]
        a.append(a[-1]*hi/lo)
    unit = lcm(*(t.denominator for t in a))
    return tuple(int(t*unit) for t in a)


W = fitted(F(3,2))
check("W23 exact primitive count, wrong dimension",
      gcd(*W)==1 and count(W)==11754589 and D==10965 and count(W)>D,W,count(W),D)
check("reference-dependent ratios",W[0]*fitted(F(1))[1]!=W[1]*fitted(F(1))[0])
# Optimal integer weights by exact multiplicative intervals. Each C2=c has two energies.
target = [F(D*x,count(W)) for x in W]
def factor(w):
    ratios = [F(w[j+1]*W[j],w[j]*W[j+1]) for j in range(3)]
    return max(max(ratios),1/min(ratios))


w0 = list(map(round,target))
w0[0] += D-count(w0)
r = factor(w0)
# If competitive, max/min of (w_j/target_j) <= r^3 and the weighted mean is one.
boxes = [range(ceil(t/r**3),floor(t*r**3)+1) for t in target]
best,w = min((factor(u),u) for u in product(*boxes) if count(u)==D)
check("sharp integer minimax oscillation",1<best<=r and count(w)==D,
      w,str(best),log(best))
# Independent two-cut channel in K1 coordinates with y=1 and 4x3 clock.
U = np.eye(4)
U[np.ix_([0,3],[0,3])] = np.array([[np.sqrt(5),-np.sqrt(2)],[np.sqrt(2),np.sqrt(5)]])/np.sqrt(7)
V = np.kron(U,np.eye(3))
j1 = np.array([i+c+k for i,c,k in product(lev,range(3),range(4))])
j2 = np.array([b+c for b,c in product(range(2),range(3))])
c1 = np.tile(np.arange(4),12)
c2 = np.repeat(np.tile(np.arange(3),4),4)
def pull(s):
    a = V@s.reshape(12,4,12,4).sum(axis=(1,3))@V.T
    b = np.einsum('abac->bc',a.reshape(2,6,2,6))
    return b*np.equal.outer(j2,j2)


def ent(s):
    x = np.linalg.eigvalsh(s)
    assert min(x)>0
    return -x@np.log(x)


def ref(f):
    a = np.exp(f+c1*np.log(2)-.1*(c1-1.5)**2)
    return a/a.sum()


f = (8-j1)*np.log(2)+np.log(9-j1)
p = ref(f)
q = np.diag(pull(np.diag(p)))
R = (np.log(q)-np.log(np.array(w)[j2])).reshape(2,3)
osc = np.max(np.ptp(R,axis=0))
check("exact ratios vs numeric channel", abs(osc-log(best))<1e-13 and
      np.max(np.ptp((np.log(q)-np.log(np.array(W)[j2])).reshape(2,3),axis=0))<1e-13)
# Keep C1 and C2 odds by switching matter at fixed pair. Add coherent shell matrices.
rng = np.random.default_rng(11016)
trials = []
for _ in range(30):
    mat = rng.standard_normal((48,48))+1j*rng.standard_normal((48,48))
    z = (mat+mat.conj().T)*np.equal.outer(j1,j1)
    np.fill_diagonal(z,0)
    z *= np.sqrt(np.outer(p,p))
    diag = rng.standard_normal((4,12))
    diag -= diag.mean(0)
    z += np.diag(diag.ravel()*np.min(p))
    z *= .7/np.linalg.norm(z/np.sqrt(np.outer(p,p)),2)
    s = np.diag(p)+z
    t = pull(s)
    assert np.max(abs((np.diag(t)-q).reshape(2,3).sum(0)))<1e-12
    assert np.linalg.norm(z@np.diag(p)-np.diag(p)@z) > 1e-5
    ds,dt = ent(s)-ent(np.diag(p)),ent(t)-ent(np.diag(q))
    dp,dq = np.diag(z).real,np.diag(t).real-q
    drop = -ds-dp@np.log(p)+dt+dq@np.log(q)
    gain = dt+dq@np.log(np.array(w)[j2])-ds-dp@f
    cap = .5*np.abs(dq).reshape(2,3).sum(0)@np.ptp(R,axis=0)
    assert drop>=-1e-11 and abs(gain-drop+dq@R.ravel())<1e-12
    assert abs(gain-drop)<=cap+1e-12
    trials.append((gain,cap))
check("30 noncommuting comparisons, conditional TV cap",len(trials)==30,max(t[1] for t in trials))
# A priori envelope for prescribed counts. Outer SdS log weights vs matched baseline.
def sds(x,S):
    r = 2/np.sqrt(3)*np.cos(np.arccos(-x*1.5*np.sqrt(3)/S)/3)
    return S*(r*r-1)


b = np.log(2)
q0 = np.diag(pull(np.diag(ref(-b*j1))))
assert np.ptp(np.log(q0)+b*j2)<1e-12
for S in (100.,1000.,10000.):
    a,h = sds(b*j1,S),sds(b*j2,S)
    qc = np.diag(pull(np.diag(ref(a))))
    bound = np.ptp(a+b*j1)+np.ptp(h+b*j2)
    def taylor(x):
        r = 2/np.sqrt(3)*np.cos(np.arccos(-x*1.5*np.sqrt(3)/S)/3)
        return x*x*(1+3*r*r)/(S*(3*r*r-1)**3)
    cap = taylor(b*j1.max())+taylor(b*j2.max())
    check("fixed curved laws envelope",np.ptp(np.log(qc)-h)<=bound<=cap,S,bound,cap)
# Sharp Fourier readout on the reduced input. Matter has summed weights, not a fixed tilt.
L = np.arange(3)[:,None]+np.arange(4)[None,:]
pM = (2.**(-L)*(9-L)).sum(1)
check("W24 repeatable readout is not exact thermal tilt for curved W",
      abs(np.diff(np.log(pM),2)[0])>.01, np.diff(np.log(pM)))
# Even in a single complete shell a readout can change the dressed commutator.
X = np.array([[0,1],[1,0]],complex)
Y = np.array([[0,-1j],[1j,0]])
s = np.diag(pM[:2]/pM[:2].sum())
check("ordered words see the slope",abs(np.trace(s@(X@Y-Y@X))-2j/3)>.05)
print(f"{len(checks)}/{len(checks)} checks passed")
