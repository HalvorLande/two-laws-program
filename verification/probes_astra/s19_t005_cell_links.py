"""S19 T5. Gauge the T3 cell on an open tree. One field per bond is
fixed by Gauss. Keep the finite ladder exactly, allow matter to move.
"""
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


states = np.arange(4096)
n = (states[:,None]>>np.arange(12))&1
charge = n.reshape(-1,3,4)@np.array([3,4,5,0])-6
q = charge.sum(axis=1)
E = charge.cumsum(axis=1)[:,:2]
i = lambda a,b:4*a+b
pairs = [(0,1),(1,2),(0,2)]  # T3 draw order
diag = -1.5*(n[:,::4]*n[:,1::4]).sum(axis=1)
diag -= 1.2*sum(n[:,i(a,3)]*n[:,i(b,3)] for a,b in pairs)
terms = []
for a in range(3):
    for b,c in pairs:
        for d in range(3):
            terms.append((1+.31*a-.17*b+.23*d+.19j*(a-d),[4*a,4*b+1,4*c+1,4*d+2],[1,0,0,1]))
rng = np.random.default_rng(19)
for a,b in pairs:
    for c in range(3):
        for d,e in pairs:
            for f in range(3):
                for g in range(2):
                    terms.append((complex(*rng.normal(0,.4,2)),[4*a,4*b,4*c+1,4*d+2,4*e+2,4*f+3],[0,0,0,1,1,g]))
hops = [(-1,[j,j+4],[1,0]) for j in range(8)]


def build(terms):
    entries = []
    for coeff,sites,dag in terms:
        src = states[np.all(n[:,sites]!=dag,axis=1)]
        dest = src.copy()
        amp = np.full(len(src),coeff,complex)
        for j in sites[::-1]:
            amp *= 1-2*(np.sum((dest[:,None]>>np.arange(j))&1,axis=1)%2)
            dest ^= 1<<j
        assert np.all(q[src]==q[dest])
        entries.append((src,dest,amp))
    return [np.concatenate(v) for v in zip(*entries)]


bare,hop = map(build,[terms,hops])
par = 1-2*(n.sum(axis=1)%2)


def spectrum(Q=0,M=12,g2=0,t=0):
    levels = []
    for sign in (1,-1):
        idx = states[(q==Q)&(abs(E).max(axis=1)<=M)&(par==sign)]
        if not len(idx):
            continue
        rank = np.full(len(q),-1)
        rank[idx] = np.arange(len(idx))
        H = np.zeros((len(idx),)*2,complex)
        for (src,dest,amp),factor in ((bare,1),(hop,t)):
            a,b = rank[dest],rank[src]
            ok = (a>=0)&(b>=0)
            np.add.at(H,(a[ok],b[ok]),amp[ok]*factor)
        H += adj(H).copy()
        H += np.diag(diag[idx]+g2*(E[idx]**2).sum(axis=1)/2)
        levels.extend((float(v),sign) for v in np.linalg.eigvalsh(H)[:2])
    return sorted(levels)


order = sorted((spectrum(Q)[0][0],Q) for Q in np.unique(q))
print(order[:5],spectrum())
check("global gap without electric term reaches +5",
      order[0][1]==0 and order[1][1]==5 and abs(order[1][0]-order[0][0]-.291)<.001)
s = spectrum()
check("neutral gap", abs(s[1][0]-s[0][0]-1.3443)<.001)
sel = (q==0)
check("Gauss reconstructed including both ends",
      np.array_equal(np.diff(np.pad(E[sel],((0,0),(1,1))),axis=1),charge[sel]))
from scipy.optimize import brentq
check("M=6 exhaustive in neutral sector", abs(E[sel]).max()==6)
for M,g2 in ((2,1),(6,10)):
    def signed_gap(t):
        s = spectrum(M=M,g2=g2,t=t)
        return min(a for a,b in s if b==-1)-min(a for a,b in s if b==1)
    root = brentq(signed_gap,0,2)
    print("M,g^2,t*",M,g2,root)
    check("neutral parity switch under gauge covariant hopping",
          signed_gap(0)>1 and signed_gap(2)<-.3 and abs(signed_gap(root))<1.e-9)
check("one-unit ladders exclude every charged hop",
      not np.any((q[hop[0]]==0)&(abs(E[hop[0]]).max(1)<=1)&
                 (abs(E[hop[1]]).max(1)<=1)&(np.any(E[hop[0]]!=E[hop[1]],axis=1))))
ww = np.array([[1,-2,1,2],[2,1,-2,1]])
check("both neutral null terms forbidden by translation (0,0,pi,pi)",
      np.all(ww@[3,4,5,0]==0) and not np.any((ww*[1,1,-1,-1])@ww.T)
      and np.all((ww@[0,0,1,1])%2==1))
print(f"{len(checks)}/{len(checks)} checks passed")
