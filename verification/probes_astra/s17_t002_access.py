"""S17 T2. Exact bookkeeping of deadline, successful compression and decoding errors."""
import numpy as np
from scipy.linalg import expm

passed = []
def check(label,ok,*data):
    assert ok,(label,data)
    passed.append(label)
    print("PASS",label,*data)


def adj(x):
    return x.conj().T


def ket(v):
    return np.outer(v,v.conj())


def entropy(p):
    a = p[p>1e-14]
    return -a@np.log(a)


# Ring as a channel carrying half a Bell pair. No cloning, no readout at the deadline.
def pos(n,m,j):
    j = n if j==0 else 0 if j==n else j
    return (j-1)%n if j<n else n+(j-n-1)%m


n,m=4,40
orbit=[0]
for _ in range(n+m):
    orbit.append(pos(n,m,orbit[-1]))
check("W4 returns after deadline",len(set(orbit[:-1]))==44 and orbit[-1]==0
      and min(t for t in range(1,45) if orbit[t]<n)==41)
bell = np.array([1,0,0,1j])/np.sqrt(2)
r = ket(bell)
def list_room(t):
    return r if orbit[t]<n else np.kron(np.eye(2)/2,np.diag([1.,0.]))


# Any decoder of a constant output has entanglement fidelity 1/4.
check("delay channel loses reference correlations only temporarily",
      np.isclose(np.trace(r@list_room(5)),.25) and np.isclose(np.trace(r@list_room(41)),1))
# Every possible isolated later question can be constant even though information survives globally.
X = np.array([[0.,1.],[1.,0.]])
Z = np.diag([1.,-1.])
Y = 1j*X@Z
swap = np.eye(4)[[0,2,1,3]]
v = np.array([1,1j])/np.sqrt(2)
a = swap@np.kron(v,[1,0])
check("SWAP relocates coherent words",abs(a.conj()@np.kron(np.eye(2),X@Z)@a+1j)<1e-12 and
      abs(a.conj()@np.kron(X@Z,np.eye(2))@a)<1e-12)
# Even a finite *closed* room can exit and return. Polar unitary at the endpoint need
# not coincide, even up to global phase, with evolution under the compressed Hamiltonian.
H = np.zeros((3,3))
H[0,2]=H[2,0]=1
K = lambda t:expm(-1j*t*H)[:2,:2]
check("p(t) zero at revival, polar differs maximally from isolated rule",
      abs(K(np.pi/2)[0,0])<1e-12 and np.allclose(K(np.pi),-Z) and
      abs(v.conj()@K(np.pi)@v)<1e-12 and np.allclose(H[:2,:2],0))
# Effect on the surviving subspace, with arbitrary purifying reference.
rng = np.random.default_rng(17002)
def unitary(d):
    return np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]


best=0.
for d in (2,3,7):
    for _ in range(35):
        u,w=unitary(d),unitary(d)
        s=rng.uniform(.025,1.,d)
        A=(u*s)@adj(u)
        k=w@A
        p=1-s.min()**2
        # Filter upon survival, then replace all failures with maximally mixed.
        F = s.min()*np.linalg.inv(k)
        assert np.linalg.norm(F,2)<1+1e-12
        assert np.linalg.norm(F@k-s.min()*np.eye(d))<1e-12
        for psi in (unitary(2*d)[:,0],np.kron(u[:,s.argmin()],v)):
            ref=np.kron(w,np.eye(2))@psi
            got=np.kron(k,np.eye(2))@psi
            ev=np.linalg.eigvalsh(ket(ref)-ket(got))
            worst=max(ev[ev>0].sum(),-ev[ev<0].sum())
            assert worst<=p+1e-12
            best=max(best,worst/p)
            post=got/np.linalg.norm(got)
            assert np.sqrt(max(0.,1-abs(ref.conj()@post)**2))<=(1-min(s))/(1+min(s))+2e-7
check("sharp inside p, reference-safe filter",abs(best-1)<1e-10,best)
for p in (.01,.23,.8):
    out=(1-p)*r+p*np.eye(4)/4
    check("flagged erasure, optimal qubit entanglement infidelity",np.isclose(1-np.trace(out@r),.75*p),p)
q=.04
a=np.sqrt(q)
psi=np.sqrt([1,a])/np.sqrt(1+a)
post=np.diag([a,1])@psi
post/=np.linalg.norm(post)
check("postselected pure-state cap attained",np.isclose(np.sqrt(1-(psi@post)**2),(1-a)/(1+a)))
prior=1/(1+a)
posterior=q*prior/(1-prior+q*prior)
check("W7 unequal priors exceed symmetric shift",prior-posterior>.5*np.tanh(-np.log(q)/2),
      prior-posterior)
# Average hazard can vanish while a qubit subcode is completely lost.
for d in (16,256,4096):
    survival=np.ones(d)
    survival[:2]=0
    assert 1-survival.mean()==2/d and survival.min()==0
check("small mean failure no uniform code bound",True)
# Branch-average entropy can miss the entropy of the flag.
p=.01
Hflag=entropy(np.array([1-p,p]))
check("orthogonal pure outputs have zero mean entropy but positive mixture entropy",Hflag>.05,Hflag)
# Pure 3-qubit GHZ gives classical information in radiation. Same I/2 as 50% erasure.
ghz=np.zeros(8)
ghz[[0,7]]=1/np.sqrt(2)
rho=ket(ghz).reshape(4,2,4,2).trace(axis1=1,axis2=3)
check("half normalized mutual information despite perfect classical readability",
      np.isclose((2*np.log(2)-entropy(np.linalg.eigvalsh(rho)))/(2*np.log(2)),.5)
      and np.isclose(np.trace(rho@np.kron(Z,Z)),1))
# Continuous f(t) is decreasing. At discrete start ticks use nested future capacities.
T,s=10,4
f=np.array([2]*4+[1]*4+[0]*3)
loss=f[:-s]-f[s:]
check("W7 floor correction and sliding average",loss[::s].mean()>s*f[0]/T and
      loss.sum()<=s*f[0] and np.isclose(loss[::s].mean(),f[0]/(T//s)))
# Under independent geometric remaining lifetime L, telescoping bound on expected
# capacity lost after waiting s conditional on survival, at a stationary origin.
r0=.995
N=80
f=np.minimum(np.arange(20000)+1,N)
weights=(1-r0)*r0**np.arange(20000)
for s in (1,9,100):
    loss=weights[s:]@(f[s:]-f[:-s])/r0**s
    assert loss<=N*(1-r0**s)+1e-10
check("geometric remaining horizon bound",True)
print(f"{len(passed)}/{len(passed)} checks passed")
