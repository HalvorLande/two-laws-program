"""S13 T8. Exact single-vector aliases, strip estimates and price of cyclicity."""
import numpy as np
from math import pi, exp, sinh, cosh, comb, log
from scipy.integrate import quad


def endpoint():
    # Schmidt weights 4:1. K=log(r_j/r_i) in the matrix-unit basis.
    w=np.array([2.,0,0,1])/np.sqrt(5.)
    k=np.array([0.,-log(4.),log(4.),0.])
    # J-real v and psi. g(t)=<psi|Delta^t|v> before normalization
    # = -5/4 + cosh(t ln4) - i/3 sinh(t ln4), g(.5)=-i/4, g(0)=-1/4.
    d=np.array([1.,0,0,-2])/np.sqrt(5)
    psi=d+np.array([0,1,1,0])
    v=-1.25*d+np.array([0,.5-1j/6,.5+1j/6,0])
    psi=psi/np.linalg.norm(psi)
    v=v/np.linalg.norm(v)
    P=np.outer(v,v.conj())
    assert np.linalg.norm(P@w)<1e-14
    D=lambda t:np.diag(np.exp(-k*t))
    F=lambda t:np.vdot(psi,D(t)@P@D(-t)@psi)
    r=np.diag(w.reshape(2,2))
    B=psi.reshape(2,2)/r[None,:]
    A=(D(-.5)@psi).reshape(2,2)/r[None,:]
    a,b=np.kron(A,np.eye(2)),np.kron(np.eye(2),B.conj())
    comm=lambda x,y:x@y-y@x
    leak=abs(w@comm(b,comm(P,a))@w)
    p=F(0).real
    assert p>0 and leak<1e-14
    # For a projector P the analytically shifted finite translation is explicit.
    # At the 6pi branch quarter-turn, scaling would predict exp(+aP).
    for t in (.05,.25,.41):
        M=np.linalg.norm(D(t)@psi)*np.linalg.norm(D(-t)@psi)
        for a0 in (.01,.1,1.,5.):
            amp=1+(np.exp(-1j*a0)-1)*F(t)
            assert abs(amp)<=M+1e-14
            if t==.25:
                pred=1+np.expm1(a0)*p
                assert pred>=exp(a0*p)-1e-13
                if a0==5.:assert abs(pred-amp)>1
    # In a modular eigenvector the first term is p; use a state with p>0.
    assert P[1,1].real>0 and abs((D(.5)@P@D(-.5))[1,1]-P[1,1])<1e-15
    for j in (1,3,5):
        kap=2*pi*j
        e=leak+abs(F(.5)-np.exp(-.5j*kap)*p)
        assert e/p<1e-12
        assert np.linalg.norm(comm(np.diag(k),P)-1j*kap*P,2)>=kap-1e-10
        print("kappa/pi",2*j,"p",p,"e/p",e/p)
    # Test finite vacuum residual on the same geometry and a different positive P.
    P=np.diag([.5,1.,3.,4.])
    pt=np.vdot(psi,P[[0,2,1,3]][:,[0,2,1,3]]@psi)
    corr=w@(b@a@P+P@a@b)@w
    assert abs(F(.5)+pt-w@comm(b,comm(P,a))@w-corr)<1e-13


def path():
    # Odd N. Real exponents ±(N-2j)*kappa/(2N) carried by distinct
    # off-diagonal Schmidt pairs. Normalized binomial probabilities for psi and v.
    for kap in (2*pi,6*pi):
        for N in (31,511,8191):
            # Stable formula: F(t)/p=(cosh(u)-i sinh(u))^(2N), p=2^-N.
            def f(t):
                u=kap*t/(2*N)
                return (cosh(u)-1j*sinh(u))**(2*N)
            def err(t):
                u=kap*t/(2*N)
                return 2*kap*sinh(u)*cosh(2*u)**(N-.5)
            if N==31:
                co=np.array([comb(N,j)*((1-1j)/2)**(N-j)*((1+1j)/2)**j
                             for j in range(N+1)])
                ex=kap*(1-2*np.arange(N+1)/N)/2
                assert np.allclose(co[::-1],co.conj())
                assert np.isclose(abs(co).sum(),2**(N/2))
                assert abs((co@np.exp(ex*.25))**2-f(.25))<1e-7
            pathcost=quad(err,0,.5)[0]
            leak=abs(f(.5)+1)
            assert leak<=pathcost+1e-9
            print("kappa, N, leak/p, absolute path/p",kap,N,leak,pathcost)
        assert pathcost<.006


def reach():
    # H = sum b x r, M = sum Mat_b x I_r. A vector is a list of matrices.
    dims=[(2,3),(3,2),(2,2)]
    for b,r in dims:
        X=np.zeros((b,r))
        X[0,0]=1.
        X[1,1]=1.e-8
        X/=np.linalg.norm(X)
        coeff=np.column_stack([(np.eye(b*b)[k].reshape(b,b)@X).ravel() for k in range(b*b)])
        assert np.linalg.matrix_rank(coeff)==b*2
        Y=np.zeros_like(X)
        Y[0,1]=1
        A=Y@np.linalg.pinv(X)
        assert np.linalg.norm(A@X-Y)<1e-12 and np.linalg.norm(A,2)>=1.e8-1
        if r>2:
            Y[0,1],Y[0,2]=0,1
            assert np.linalg.norm(coeff.T@Y.ravel())==0
        print("block b,r,orbit dimension, price",b,r,b*2,np.linalg.norm(A,2))
    # A unitary on an inaccessible two-level partner takes the dominant
    # Schmidt column into the weak column. Bound for ANY local matrix, norm <=L.
    for d in (2,8,32):
        eps=exp(-d)
        lower=(1-eps**2)**.5-10*eps
        if d>=8:assert lower>.99
        print("distance parameter",d,"norm 10 error lower bound",max(0.,lower))


if __name__=="__main__":
    endpoint()
    path()
    reach()
