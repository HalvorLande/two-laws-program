"""S13 T11. Conditional branch witness, graded reflection, sector and energy caveats."""
import numpy as np
from math import pi,exp,sqrt,log


def branches():
    # Exact data from 008: normalized Schmidt matrix diag(2,1)/sqrt5.
    d=np.array([1.,0.,0.,-2.])/sqrt(5)
    psi=(d+np.array([0,1,1,0]))/sqrt(3)
    v=-5*d/4+np.array([0,.5-1j/6,.5+1j/6,0])
    v/=np.linalg.norm(v)
    P=np.outer(v,v.conj())
    diag=np.array([1.,2.,.5,1.])
    p=np.vdot(psi,P@psi).real
    n=np.linalg.norm(psi*diag)*np.linalg.norm(psi/diag)
    assert np.isclose(p,3/305) and np.isclose(n,7/4)
    assert abs(np.vdot(psi*diag,P@(psi/diag))+p)<1e-15
    a=200
    assert exp(a*p)>2*n+1
    for k in (-10,-6,-2,2,6,10):
        t=3/(2*k) if k>=3 else -1/(2*k) if k<=-1 else 0.
        if k!=2:
            assert abs(np.exp(-1j*k*pi*t)-1j)<1e-12 and 0<t<=.5
            assert 1+p*np.expm1(a)-n>n+1
    # All t for 2pi covered analytically: unitary conjugand, normal contraction.
    print("p, n, sufficient delta, exp(ap)",p,n,n+1,exp(a*p))
    # Even these exact tests do not imply a commutator law on this same probe.
    K=np.diag(-2*np.log(diag))
    defect=abs(np.vdot(psi,(K@P-P@K-2j*pi*P)@psi))/p
    assert defect>1
    print("relative derivative residual",defect)


def graded():
    # Three local fermionic modes per side, parity and a sign on mode 0.
    # R is graded swap followed by that internal sign on the new left side.
    n=8
    odd=np.array([a.bit_count()%2 for a in range(n)])
    signs=(-1)**(np.arange(n)%2)
    R=np.zeros((n*n,n*n))
    for i in range(n):
        for j in range(n):
            R[j*n+i,i*n+j]=signs[j]*(-1)**(odd[i]*odd[j])
    Gamma=np.diag(np.kron(1-2*odd,1-2*odd))
    U=np.zeros((n,n))
    for p in (0,1):
        for d in (-1,1):
            i,j=np.where((odd==p)&(signs==d))[0]
            if (-1)**p*d==1:
                U[i,i]=U[j,j]=1
            else:
                U[i,j],U[j,i]=1,-1
    omega=U.ravel()/sqrt(n)
    assert np.allclose(R@omega,omega) and np.allclose(U@U.T,np.eye(n))
    # Modular conjugation JX=UX^dag U. J=M complex-conjugation.
    M=np.array([(U@x.reshape(n,n).T@U).ravel() for x in np.eye(n*n)]).T
    assert np.allclose(R@M@R.T@M,Gamma)
    assert np.allclose(M@R@M,Gamma@R)
    assert np.allclose(R@R,np.diag(np.kron(signs,signs)))
    minus,plus=np.eye(n*n)[1:3]
    dist=lambda x:np.linalg.norm((M@R@M-R.T)@x)
    ans=[dist(x) for x in [minus,plus,(minus+plus)/sqrt(2)]]
    assert np.allclose(ans,[0,2,sqrt(2)])
    print("odd mirror errors minus, plus, mixed",ans)


def mass():
    # Neutral vacuum and additive physical charge. Two distinct pairs per side.
    q=np.array([0,1,2])
    Q=(q[:,None]-q[None,:]).ravel()
    H=np.diag([0.,1.,4.,1.,0.,3.,4.,.125,0.])
    w=np.eye(3).ravel()/sqrt(3)
    J=np.array([x.reshape(3,3).T.ravel() for x in np.eye(9)]).T
    H+=np.diag(Q==0)-np.outer(w,w)
    assert np.allclose(H@w,0) and np.allclose(J@Q,-Q)
    assert np.linalg.eigvalsh(H)[1]>.1
    m=lambda j:np.diag(H)[Q==j].min()
    test=np.eye(9)[3]
    assert np.isclose(test@H@test,test@J@H@J@test) and m(1)!=m(-1)
    print("opposite minima vs matched test",m(1),m(-1),test@H@test)
    # Reflection positivity requires the average of the two polar moduli.
    a=np.diag([0.,1.])
    b=np.eye(2).ravel()
    T=np.kron(a,np.eye(2))+np.kron(np.eye(2),a)-.5*np.outer(b,b)
    E=lambda x:x@T@x
    u,x,_,v=np.eye(4)
    assert E(v)>E(x)>=(E(u)+E(v))/2
    ev,vec=np.linalg.eigh(T)
    assert ev[0]<ev[1] and np.linalg.matrix_rank(vec[:,0].reshape(2,2))==2
    print("X, |X|, mean moduli costs",E(x),E(v),(E(u)+E(v))/2)
    # A unital finite-dimensional endomorphism need not be injective.
    rho=lambda a,b:(a,a*np.eye(2))
    assert np.array_equal(rho(0,np.eye(2))[1],np.zeros((2,2)))


if __name__=="__main__":
    branches()
    graded()
    mass()
