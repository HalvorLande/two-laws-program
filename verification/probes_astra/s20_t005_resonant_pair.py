"""S20 T5. Continuity at a resonant pair, clock sampling, mirror audit."""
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


from itertools import combinations
p = np.array([.61,.28,.11])
for d in (2,3,8,32):
    u = np.ones(d)/d
    for q in (np.arange(d,dtype=float),np.eye(d)[0],1+1.e-5*np.arange(d)):
        q /= q.sum()
        diff = q[:,None]-q
        delta = np.abs(q[:,None]**2-q**2).sum()/(2*d)
        tv = abs(q-u).sum()/2
        check("T3 identity and additional linear TV bound",
              abs((diff**2).sum()/d-2*norm(q-u)**2)<1.e-12 and
              tv<=min(d*delta,np.sqrt(d*delta)/2)+1.e-12)
# If [rho_e,H0+eV]=0, the degeneracy block of [rho_e,V] vanishes.
H0 = np.diag((p[:,None]-p).ravel())
D = np.diag(np.outer(p,p).ravel())
V = np.zeros_like(H0)
V[0,4] = V[4,0] = 1
for eps in (1.e-2,1.e-6,1.e-12):
    e,v = np.linalg.eigh(H0+eps*V)
    W = v@np.diag(np.diag(v.T@D@v))@v.T
    check("arbitrarily small resonant mixing, stationary approximation jumps",
          norm(W@(H0+eps*V)-(H0+eps*V)@W)<1.e-12 and
          abs(W[0,0]-W[4,4])<1.e-12 and
          norm(W-D)>=abs(p[0]**2-p[1]**2)/np.sqrt(2)-1.e-12)
# Fixed rank subset chosen with no energy labels. Spread and worst case.
N,k = 16,4
p = np.exp(-np.arange(N)/3.)
p /= p.sum()
values = np.array([p[list(S)].sum() for S in combinations(range(N),k)])
q = k/N
rms = np.sqrt(q*(1-q)*(N*(p@p)-1)/(N-1))
check("exact finite population spread",
      abs(values.mean()-q)<1.e-13 and abs(values.std()-rms)<1.e-13)
check("randomization gives no pointwise upper bound",
      max(values)-q>2*np.sqrt(q*(1-q)*(p@p)))
# A reporter site labelled 0 always reports. Sites 1..26 report only
# on phase 1. Output array is a function of phase, so the reversible
# map on allowed whole configurations is still just a 16-cycle.
x = np.arange(16)
report = (x[:,None]==1)|(np.arange(27)[None,:]==0)
trace = ((x%4)==1)[:,None]&report
check("parallel slots: 16 configurations, 42 reports",
      len(np.unique(np.c_[x,report],axis=0))==16 and report.sum()==42)
check("observer count and phase count are different sampling spaces",
      trace[1].sum()*10==9*trace.sum() and trace.any(1).sum()==4)
print(f"{len(checks)}/{len(checks)} checks passed")
