"""S19 T8. Smooth spectral windows and adaptive measurement locality."""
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


from itertools import product
from scipy.linalg import eigh

# A smooth even filter with f(0)=1 and bounded (1-f)/energy.
for N in (96,384,1536,6144):
    p = 2*pi/N
    k = (np.arange(N)+.5)*p
    e = .2*np.sin(k)
    u = e+1+.2*p*(1+np.cos(k))
    w = 3/N
    plus,minus = (np.roll(u,j)-e for j in (-1,1))
    diff = lambda f:w*(np.sum(f(plus))-np.sum(f(minus)))
    hard = diff(lambda x:x<1)
    soft = diff(lambda x:np.exp(-x*x))
    print(N, hard, soft)
    check("smooth fixed-scale measurement removes the sharp artifact",
          abs(hard-1)<.01 and abs(soft)<p*p)

# Interacting two-layer rings with a genuine many-body density spectrum.
# Hard-core hopping on the two rows, density interaction, transverse hops.
N = 5
s = np.arange(2**(2*N))
n = (s[:,None]>>np.arange(2*N))&1
s = s[n.sum(1)==N]
n = (s[:,None]>>np.arange(2*N))&1


def hop(a,b,t):
    idx = np.flatnonzero((n[:,a]==0)&(n[:,b]==1))
    H = np.zeros((len(n),)*2,complex)
    H[np.searchsorted(s,s[idx]^(1<<a)^(1<<b)),idx] = t
    return H+adj(H)


leg = sum(hop(j,(j+1)%N,np.exp(.44j)) for j in range(N))
other = sum(hop(j+N,(j+1)%N+N,-.66) for j in range(N))
rung = sum(hop(j,j+N,-1) for j in range(N))
H0 = leg+other+np.diag(1.2*(n[:,:N]*n[:,N:]).sum(1)+.3*n[:,:N].sum(1))
for t in (0.,.03,.6,2.):
    e,v = eigh(H0+t*rung)
    x = v[:,0]
    E = e-e[0]
    ell = -t*np.vdot(x,rung@x).real/N
    C = -np.vdot(x,leg@x).real/N
    for j in (1,2):
        p = 2*pi*j/N
        a,b = [abs(adj(v)@(x*(n[:,:N]@np.exp(1j*sign*p*np.arange(N)))))**2 for sign in (1,-1)]
        F = ell+2*(1-np.cos(p))*C
        d = (a-b)@np.exp(-E**2)/N
        check("interacting smooth commutator bound and f-sum",
              abs(F-(a+b)@E/N)<1.e-10 and abs(d)<=F+1.e-10)

# Branch measurements on nested regions. Binary link variables, measured
# on progressively larger prefixes. Fill a reset prefix with zeroes.
s = np.array(list(product((0,1),repeat=6)))
rng = np.random.default_rng(19)
x = rng.normal(size=len(s))+1j*rng.normal(size=len(s))
x /= norm(x)
I,X = np.eye(2),np.array([[0,1],[1,0]])
stops = np.where(s[:,0]==0,1,np.where(s[:,1]==0,3,6))
for i in (1,2,4,5):
    O = np.kron(np.eye(2**i),np.kron(X,np.eye(2**(5-i))))
    rho = np.zeros_like(O,dtype=complex)
    for r in np.unique(stops):
        for label in np.unique(s[stops==r,:r],axis=0):
            y = np.zeros_like(x)
            y[:2**(6-r)] = x[np.all(s[:,:r]==label,axis=1)]
            rho += np.outer(y,y.conj())
    hit = stops>i
    P = np.diag(hit.astype(float))
    check("adaptive stopping, untouched branches commute",
          norm(P@O-O@P)==0 and abs(np.trace(rho)-1)<1.e-12 and
          abs(np.vdot(x,O@x)-np.trace(O@rho))<=2*norm(x[hit])**2)
print(f"{len(checks)}/{len(checks)} checks passed")
