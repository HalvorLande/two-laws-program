"""Independent radial stationary solution and l=1 constrained Hessian.
Finite volumes in T7 units. Both particle numbers fixed. No partner imports.
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
from math import gamma
from scipy.linalg import eigh, solve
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


def omega(d):
    return 2*pi**(d/2)/gamma(d/2)


def trial(d,gn,s,N):
    edge=[0,0,0,pi,3.8317,4.4934][d]
    g=gn*edge**d*omega(d)/d/(omega(3)*pi**3/3)
    L=1.5*edge
    h=L/N
    r=h*(np.arange(N)+.5)
    b=h*np.arange(N+1)
    v=omega(d)*np.diff(b**d)/d
    a=omega(d)*b**(d-1)/h
    F=np.diag(a[:-1]+a[1:])-np.diag(a[1:-1],1)-np.diag(a[1:-1],-1)
    F[-1,-1]+=a[-1]
    F/=np.sqrt(v[:,None]*v[None,:])

    def green(l):
        T=F+np.diag(l*(l+d-2)/r**2)
        t=(l+d-2)*h/L
        T[-1,-1]+=a[-1]*(t/(1+t/2)-2)/v[-1]
        return solve(T,np.eye(N),assume_a="pos")
    G=green(0)
    G1=green(1)
    z=np.sqrt(v*np.maximum(.001,1-r**2/edge**2))
    angle=np.arctan(np.exp((r/edge-.7)*10))
    x=np.array([z*np.cos(angle),z*np.sin(angle)])
    x/=np.sqrt(2*(x*x).sum(axis=1))[:,None]

    def potential(x):
        n=x*x/v
        return g*(n.sum(axis=0)+s*n[::-1]-(G@(n.sum(axis=0)*np.sqrt(v)))/np.sqrt(v))

    for _ in range(320):
        u=potential(x)
        for i in range(2):
            x[i]=solve(.5*F+np.diag(u[i]-u.min()+gn/20),x[i],assume_a="pos")
            x[i]/=np.sqrt(2)*norm(x[i])
    mu=2*np.sum(x*(x@F*.5+potential(x)*x),axis=1)

    def hess(x,mu,l):
        u=potential(x)-mu[:,None]
        w=x/np.sqrt(v)
        D=np.diag(w.ravel())
        T=F+np.diag(l*(d+l-2)/r**2)
        return (.5*np.kron(np.eye(2),T)+np.diag(u.ravel())+
                2*g*D@(np.kron([[1,1+s],[1+s,1]],np.eye(N))
                       -np.tile(G1 if l else G,(2,2)))@D)

    for _ in range(12):
        e=(x@F*.5+(potential(x)-mu[:,None])*x).ravel()
        residual=np.r_[e,.5*(.5-(x*x).sum(axis=1))]
        if norm(residual)<1e-9:
            break
        B=np.array([np.r_[x[0],np.zeros(N)],np.r_[np.zeros(N),x[1]]])
        delta=solve(np.block([[hess(x,mu,0),-B.T],[-B,np.zeros((2,2))]]),
                    residual,assume_a="sym")
        x-=delta[:-2].reshape(2,N)
        mu-=delta[-2:]
    assert norm(residual)<1e-8 and x.min()>-1e-7
    return eigh(hess(x,mu,1),eigvals_only=True,subset_by_index=(0,2))


if __name__=="__main__":
    for d in (3,4,5):
        for gn,s in [(1000,.5),(1000,2.),(4000,.5)]:
            a,b=[trial(d,gn,s,n) for n in (90,150)]
            print(d,gn,s,a,b)
            check("negative dipole direction on both grids",max(a[0],b[0]) < -1
                  and abs(a[0]/b[0]-1)<.01 and min(a[1],b[1])>-.01)
    print(f"{len(checks)}/{len(checks)} checks passed")
