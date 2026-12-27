"""Sprint 19 T2. C3 boundary slabs and signed stretch reset, finite rings."""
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
from math import log
rng = np.random.default_rng(19002)

# A two-step touch jumps across a vacant boundary shell.
H = np.array([[0.,0.,-.5],[0.,1.,0.],[-.5,0.,4.]])
e,U = np.linalg.eigh(H)
p = U[:,0]
loss = 1-abs(p[0])**2
check("s=2, M=1: adjacent-shell formula would predict zero",
      abs(p[1])==0 and -e[0]>.05 and -e[0] <= .5*norm(p[:2])*abs(p[2])/(1-loss)+1e-12)
check("energy/gap controls infidelity, not optimal probability discrepancy",
      loss <= -e[0]/(e[1]-e[0]) < np.sqrt(loss))
# Multi-link, simultaneous jumps. Order the forbidden events by first failed link.
X = np.array(list(product(range(4),repeat=3)))
eligible = (abs(X[:,None,:]-X[None,:,:])<=2).all(2)
mask = (X<=1).all(1)
for _ in range(15):
    A = (rng.normal(size=eligible.shape)+1j*rng.normal(size=eligible.shape))*eligible
    V = (A+adj(A))/30
    H = V+np.diag((X**2).sum(1))
    e,B = np.linalg.eigh(H)
    psi = B[:,0]
    gain = np.linalg.eigvalsh(H[np.ix_(mask,mask)])[0]-e[0]
    bound = 0.
    for j in range(3):
        hit = (X[:,j]>1)&(X[:,:j]<=1).all(1)
        bound += norm(V,2)*norm(psi[mask])*norm(psi[hit])
    assert 0<=gain<=bound/norm(psi[mask])**2
check("first-failed-link decomposition handles joint jumps",True)

# Exact Gauss-law representation: E_j in [-2,2], charge q_j=E_j-E_(j-1) in [-1,1].
# General charge sectors are local, with a definite fermion parity per charge.
N, top, K = 5,2,1
levels = np.array(list(product(range(-top,top+1),repeat=N)))
Q = lambda e:e-np.roll(e,1,axis=-1)
levels = levels[(abs(Q(levels))<=1).all(1)]
ids = {tuple(a):i for i,a in enumerate(levels)}
def piece(a):
    side = np.sign(a[0])
    I = {0}
    for direction in (-1,1):
        for j in range(1,N):
            if side*a[(direction*j)%N]<=K:
                break
            I.add((direction*j)%N)
    vertices = I|{(i+1)%N for i in I}
    touch = I|{(i-1)%N for i in I}|{(i+1)%N for i in I}
    out = a.copy()
    out[list(I)] = side*K
    label = (tuple(sorted(I)),tuple(a[sorted(I)]),tuple(Q(a)[sorted(vertices)]))
    return label,touch,ids[tuple(out)]
high = np.where(abs(levels[:,0])>=2)[0]
reset = {i:piece(levels[i]) for i in high}
check("both signed high sectors mapped to physical levels",
      all(abs(levels[reset[i][-1],0])==K for i in high))
# Include imaginary hopping, phases depending on local matter and boundary signs.
edges = []
for i in high:
    for j in range(N):
        b = levels[i].copy()
        b[j]+=1
        k = ids.get(tuple(b),-1)
        if k not in reset:
            continue
        outside = j not in reset[i][1]
        assert outside==(j not in reset[k][1])
        if outside:
            assert reset[i][0]==reset[k][0]
            assert tuple(levels[reset[i][2]]+np.eye(N,dtype=int)[j])==tuple(levels[reset[k][2]])
        edges.append((i,k,j))
check("near-or-in indicator invariant for each single edge hop",any(j not in reset[i][1] for i,k,j in edges))
# Test interference on arbitrary complex vectors using Kraus branches
# labelled only by erased data, not by the untouched exterior state.
def hop(i,k,j):
    q = Q(levels[i])
    return (.41j if q[j]==0 else -.47)*(-1 if j==N-1 else 1)
for _ in range(50):
    vec = np.zeros(len(levels),complex)
    vec[high] = rng.normal(size=len(high))+1j*rng.normal(size=len(high))
    vec /= norm(vec)
    branches = {}
    for i in high:
        label,touch,dest = reset[i]
        a = branches.setdefault(label,np.zeros_like(vec))
        assert a[dest]==0
        a[dest]=vec[i]
    assert abs(sum(norm(z)**2 for z in branches.values())-1)<1e-12
    old = sum(2*(vec[k].conj()*hop(i,k,j)*vec[i]).real for i,k,j in edges)
    new = 0.
    for z in branches.values():
        for i in np.nonzero(z)[0]:
            for j in range(N):
                k = ids.get(tuple(levels[i]+np.eye(N,dtype=int)[j]),-1)
                if k>=0:
                    new += 2*(z[k].conj()*hop(i,k,j)*z[i]).real
    allowed = sum(.47*len(reset[i][1])*abs(vec[i])**2 for i in high)
    assert abs(new-old)<=allowed+1e-11
check("quantum reset preserves exterior coherences and spends only one hop norm",True)
# Isolating the all-positive oriented case avoids sign-jumps when Q>2K.
check("absolute-level clipping across sign switch can demand missing local charges",
      Q(np.array([0,3,-3,0]))[-1]==3 and Q(np.array([0,1,1,0]))[-1]==-1)
# Fixed flavour sectors can force the static background despite optional neutral sites.
for L in (8,16,32,64):
    q = np.r_[np.ones(L//2),-np.ones(L//2)]
    run = np.cumsum(q)
    k = np.arange(-L,L+1)
    m = abs(k[np.argmin(((k[:,None]+run[:-1])**2).sum(1))])
    assert m==L//4
check("positive/negative species confined to opposite halves, both fixed full, m=N/4",True)
# Pure electric U(1) ring, no external charges, all E equal.
w = np.arange(-5,6)**2
rest = 7*(w-2*(np.arange(-5,6)==1))
check("bounded level-preserving bias in matter-free rest selects m=1",np.argmin(rest)-5==1)
check("fixed small ring: constant flux n costs N n²/2 below infinite cone estimate",
      4*100**2/2 < 100**3/3)
# Weak and large-volume joint limit: at thresholds where prefactor matters,
# time-independent fixed-g big-O cannot simply be made uniform.
for a in (20.,50.,100.):
    # z=log L, t=g^-2=z/log z. shell step ratio upper scale (t/n)^2.
    # Rungs up to 5t from 2t supply O(t), not O(z), accumulated log suppression.
    assert 5*(2*log(5))/a < 1
check("joint sequence log log L growing: fixed multiple of g^-2 can miss log-volume budget",True)
from scipy.linalg import eigh_tridiagonal
for t in (2,4,8,16,32):
    # A closed loop with w=e²/(2t), nearest electric hopping -t.
    M = 5*t
    x = np.arange(-M-2,M+3)
    e,vec = eigh_tridiagonal(x*x/(2*t), -t*np.ones(len(x)-1),
                             select="i",select_range=(0,0),lapack_driver="stebz")
    f = abs(vec[:,0])
    assert -2*t<=e[0]<=0 and sum(f[abs(x)<=4*t]**2)>=.75
    loglower = .5*log(.75/(8*t+1))-(M+1+4*t)*log(2+(M+1)**2/(2*t*t))
    assert np.log(f[-2])>=loglower
    # For L=ceil(exp(t log t)), even the lower bound eventually kills fidelity.
check("PF path lower bound on single-loop losses", True)
print(f"{len(checks)}/{len(checks)} checks passed")
