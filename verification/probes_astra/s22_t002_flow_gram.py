"""Finite checks of the trace-Gram argument for additive modular defects."""
from itertools import combinations,product
from scipy.linalg import expm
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


def shell(m):
    # Exact integer on-shell data. Identify the connected set of tested bins.
    A=[(e,x,y,z) for e in range(1,8) for x,y,z in product(range(-7,8),repeat=3)
       if e*e-x*x-y*y-z*z==m*m]
    groups={}
    rows=[]
    for i,j in combinations(range(len(A)),2):
        key=tuple(x+y for x,y in zip(A[i],A[j]))
        if key in groups:
            a,b=groups[key]
            r=np.zeros(len(A),dtype=int)
            r[i]=r[j]=1
            r[a]=r[b]=-1
            rows.append(r)
        else:
            groups[key]=(i,j)
    return np.array(A),np.array(rows)


def gram(n):
    # Not necessarily unitary intertwiner. Similarity suffices.
    rng=np.random.default_rng(41+n)
    def rnd():
        z=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
        z=z+adj(z)
        return z-np.trace(z)*np.eye(n)/n
    def pair(a,b):
        return np.kron(a,np.eye(n))+np.kron(np.eye(n),b)
    a,b,c,d=[rnd() for _ in range(4)]
    M=expm(.07*pair(rnd(),rnd()))
    s,t=pair(a,b),pair(c,d)
    u,v=[M@h@np.linalg.inv(M) for h in (s,t)]
    return abs(np.trace(u@v)/n**2-np.trace(a@c+b@d)/n)


if __name__=="__main__":
    for m in (0,1):
        p,R=shell(m)
        q=np.column_stack([np.ones(len(p)),p])
        dim=len(p)-np.linalg.matrix_rank(R.astype(float))
        check(f"mass={m}, {len(p)} modes, scalar kernel dimension {dim}",
              not (R@q).any() and dim>=5)
        check("quadratic energy fails",np.any(R@(p[:,0]**2)))
    for n in range(2,7):
        check(f"traceless pair Gram identity dim={n}",gram(n)<1e-10)
    # No nonzero linear covector fixed by a normal boost and a transverse rotation.
    K=np.zeros((4,4))
    K[0,3]=K[3,0]=1
    J=np.zeros((4,4))
    J[1,2],J[2,1]=1,-1
    check("no invariant slope",np.linalg.matrix_rank(np.vstack([K,J]))==4)
    # In any finite unitary representation ad(K) is skew on Hermitian generators.
    # Cannot have [boost, null shift]=+/- null shift in real generator convention.
    for n in [2,5,10]:
        x=np.arange(n)
        H=np.diag(x)
        A=np.exp(-np.abs(x[:,None]-x[None,:]))
        check("finite boost residual >= null-generator norm",
              norm(1j*(H@A-A@H)-A)>=norm(A))
    # Rank-deficient collision supported on a visible block leaves a dark charge arbitrary.
    S=np.diag([1.,0.])
    check("singular block loses trace constraint",
          norm(S@np.diag([0,1])-np.diag([0,9])@S)==0)
    print(f"{len(checks)}/{len(checks)} checks passed")
