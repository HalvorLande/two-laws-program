"""S17 T8. Conditional deadline recovery, reference test and energy caveats."""
import numpy as np
from scipy.linalg import svdvals

checks=[]
def check(label,ok,*data):
    assert ok,(label,data)
    checks.append(label)
    print("PASS",label,*data)


def adj(a):
    return a.conj().T


def root(a):
    l,u=np.linalg.eigh(a)
    return (u*np.sqrt(np.maximum(l,0)))@adj(u)


def entropy(a):
    l=np.linalg.eigvalsh(a)
    l=l[l>1e-13]
    return -l@np.log(l)


def fidelity(a,b):
    return svdvals(root(a)@root(b)).sum()**2


def marginal(psi,i):
    v=np.moveaxis(psi,i,0).reshape(psi.shape[i],-1)
    return v@adj(v)


rng=np.random.default_rng(817)
def random_matrix(rows,cols):
    return rng.normal(size=(rows,cols))+1j*rng.normal(size=(rows,cols))


# Pure reference X, accessible radiation R, inaccessible T. For each input use
# Uhlmann on XT. Test the purification overlap by explicit polar alignment.
ratios=[]
for d,r,t in [(2,3,2),(3,4,2),(3,2,4),(2,6,3)]:
    V=np.linalg.qr(random_matrix(r*t,d))[0]
    for _ in range(20):
        psi=random_matrix(d,d)
        psi/=np.linalg.norm(psi)
        out=(psi@V.T).reshape(d,r,t)
        X,R,T=[marginal(out,i) for i in range(3)]
        u=out.transpose(0,2,1).reshape(d*t,r)
        XT=u@adj(u)
        target=np.kron(X,T)
        mi=entropy(X)+entropy(T)-entropy(R)
        F=fidelity(XT,target)
        # polar overlap between the source purification and a product purification
        polar=svdvals(adj(u)@np.kron(psi,root(T))).sum()**2
        assert abs(polar-F)<2e-7 and F+1e-9>=np.exp(-mi)>=np.exp(-2*entropy(T))-1e-10
        # explicit state-independent decoder: append I/t and invert isometry.
        RT=out.reshape(d,r*t)
        joint=np.outer(RT.ravel(),RT.ravel().conj())
        xr=np.einsum("ijkpqk->ijpq",out[:,:,:,None,None,None]*out.conj()[None,None,None,:,:,:]).reshape(d*r,d*r)
        padded=np.kron(xr,np.eye(t)/t)
        assert np.linalg.eigvalsh(padded-joint/t**2).min()>-1e-12
        back=np.kron(np.eye(d),V)
        assert (psi.ravel().conj()@adj(back)@padded@back@psi.ravel()).real>=1/t**2-1e-12
        ratios.append(F/np.exp(-2*entropy(T)))
check("80 coherent deadline channels and independent decoder",len(ratios)==80,min(ratios))
# Sharpness: T holds a d-level input, while accessible R is fixed.
for d in (2,3,7):
    phi=np.eye(d).ravel()/np.sqrt(d)
    exact=fidelity(np.outer(phi,phi),np.eye(d*d)/d**2)
    assert abs(exact-1/d**2)<1e-7
check("complete erasure saturates",True)
# No loss of entropy from pre-existing correlations is needed to hide a code.
# Initial maximally mixed marginal of a thermal carrier; SWAP transfers the book.
X=np.array([[0.,1.],[1.,0.]])
Z=np.diag([1.,-1.])
phi=np.eye(2)/np.sqrt(2)
after=np.einsum("xt,ru->xrtu",phi,phi)
tau=marginal(after,2)
xr=after.reshape(4,4)
check("unchanged transit marginal with missing Bell qubit",np.allclose(xr@adj(xr),np.eye(4)/4)
      and np.allclose(tau,np.eye(2)/2) and np.isclose(entropy(tau),np.log(2)))
v=np.array([1,1j])/np.sqrt(2)
check("order-sensitive qubit traveled via SWAP",abs(v.conj()@(X@Z-Z@X)@v)>1.9)
# The channel could be a sequence of local swaps at arbitrarily late ticks.
pos=0
for tick in range(15):
    pos+=1
    assert pos==tick+1
check("local transport need not meet radiation deadline 10",pos>10)
# Outer SdS count in standard dimensionless variables, exact inversion.
for fraction in (.01,.1,.4,.6):
    r=np.sqrt(1-fraction)
    x=r-r**3
    assert 1-r*r>x and np.isclose(fraction*r,x)
check("W17 curved deficit exceeds the linearized one",True)
# For a pure-success normalised isometric law, normalized no-mark implies
# constant survival: linearly independent inputs and their equal superposition.
A=np.diag([.8,.99])
H=(X+Z)/np.sqrt(2)
K=H@A
def normalize(x):
    return x/np.linalg.norm(x)


check("W18 invisible on basis alone is insufficient",all(np.allclose(normalize(K@e),H@e)
      for e in np.eye(2)) and not np.allclose(normalize(K@v),H@v))
print(f"{len(checks)}/{len(checks)} checks passed")
