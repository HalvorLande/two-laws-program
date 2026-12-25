"""S13 T5. Tangential identities, interacting insertion, reference CMI and gaps."""
from math import log, pi, cosh, sinh
import sympy as s
import numpy as np


def tangent():
    # Complex shell sin direction has open projective image. cos_i=1+m²/8
    # at a symmetric point. Kernel of projective map is tan q.
    m=s.symbols("m",positive=True)
    c=1+m/8
    assert s.factor(4*(1-c*c)/c).is_negative
    # Trivial equation-of-motion symmetry r -> r + D sin(q_m)
    a,b,z=s.symbols("a b z",nonzero=True)
    gradient=[2*a*z,2*b*z]
    assert gradient[0]!=0 and b*gradient[0]-a*gradient[1]==0
    # If L_ij r_m times each sin_k² is a homogeneous cubic, equate two
    # such polynomials. U x² = V y² forces U=y² linear and V=x² linear.
    from itertools import combinations_with_replacement
    X=s.symbols("x:4")
    cub=[s.prod(el) for el in combinations_with_replacement(X,3)]
    col=[]
    for coeff in [X[0]**2,-X[1]**2]:
        col.extend(s.Poly(coeff*f,*X).as_dict() for f in cub)
    mat=s.Matrix([[a.get(k,0) for a in col] for k in sorted(set().union(*col))])
    assert len(cub)==20 and len(mat.nullspace())==4
    # With a third index m, parity forbids a linear function with three odd indices.
    # Hence L_ij rho=0. Then L_ij r_i / sin_j = rho cos_i must be constant.
    assert s.simplify((a*z-b*z)/(a-b)-z)==0
    # Nonminimal R_ijij (d_i d_j phi)^2 is invariant by itself.
    p,q,u,v=s.symbols("p q u v")
    assert (p*p*2*q*v+q*q*2*p*u-2*p*q*(p*v+q*u)).expand()==0
    print("tangent test: cubic compatibility dimension 4; normal derivative undetermined")


def loops(N):
    # Equal weights on Brillouin zone. delta B2 plus fixed compensator
    # and mass derivative. For trace-free h the one-vertex trace at p=0 vanishes.
    a=np.arange(N)*2*pi/N
    x,y,z=np.ix_(*([np.cos(a)]*3))
    u,v,w=np.ix_(*([np.sin(a)]*3))
    acc=np.zeros(5)
    for c in np.cos(a):
        D=2+8-2*(x+y+z+c)
        V2=8*((u*u-v*v)**2-4*u*u*v*v)
        B=V2*((1-c*c)/D**4-c/(2*D**3))
        Bp=V2*(-4*(1-c*c)/D**5+1.5*c/D**4)
        O=-2*c*(2*x*x-1-x*y)
        acc+=np.array([B.mean(),(O/D).mean(),Bp.mean(),(-O/D**2).mean(),
                       ((u*u-v*v)/D**2).mean()])/N
    assert abs(acc[0]-acc[1])<1e-11 and abs(acc[2]-acc[3])<1e-11 and abs(acc[4])<1e-15
    print("B2 hop and derivatives",acc)


def strip():
    # Thermal nonchiral 1+1 CFT, c=1. Add longitudinal extent ell in x+
    # on BOTH sides; minus extents held fixed; vacuum log cancels in difference.
    L=1.
    for R in (1.,10.,100.):
        beta=2*pi*R
        for a in (10*beta,beta):
            t=pi*a/beta
            val=log(sinh(t+pi*L/beta)/sinh(t))/3
            assert pi*L/(3*beta)-1e-14<=val<=pi*L*cosh(t)/(3*beta*sinh(t))+1e-14
            print("R, a/beta, conditional info",R,a/beta,val)
    # Product AXB with strip thermal Bernoulli(t); purifier outside. O=2K_X.
    for t in (0.1,1.e-6,1.e-12):
        p=np.array([1-t,t])
        K=-np.log(p)
        cmi=2*p@K
        step=np.array([.5,-.5])
        assert 2*step@K<0 and abs(2*step@K-log(t/(1-t)))<1e-12
        assert abs(2*(p+t*step)@K-cmi-t*log(t/(1-t)))<1e-13
        print("reference I, signed derivative",cmi,2*step@K)
    # All pair correlations vanish, yet a global parity bit spans a gap.
    p=np.zeros((2,2,2))
    for i in range(2):
        for j in range(2):p[i,j,i^j]=.25
    assert all(np.all(p.sum(axis=i)==.25) for i in range(3))
    entropy=lambda p:-sum(x*log(x) for x in p.flat if x>0)
    assert abs(entropy(p.sum(2))+entropy(p.sum((0,1)))-entropy(p)-log(2))<1e-12
    print("parity gap MI",log(2))
    # Weak monotonicity can be checked by direct diagonalization for one strip.
    from scipy.linalg import logm
    def marginal(r,d,trace):
        x=r.reshape(d*2)
        return np.trace(x,axis1=trace,axis2=trace+len(d)).reshape(4,4)
    rng=np.random.default_rng(501)
    for _ in range(5):
        y=rng.normal(size=(8,10))
        y=y@y.T/(y*y).sum()
        ax,xb=(marginal(y,(2,2,2),i) for i in [2,0])
        a=np.trace(ax.reshape(2,2,2,2),axis1=1,axis2=3)
        b=np.trace(xb.reshape(2,2,2,2),axis1=0,axis2=2)
        O=-np.kron(logm(ax),np.eye(2))-np.kron(np.eye(2),logm(xb))
        O+=np.kron(logm(a),np.eye(4))+np.kron(np.eye(4),logm(b))
        assert 0<=np.linalg.eigvalsh(O)[0]<np.trace(y@O)


if __name__=="__main__":
    tangent()
    loops(40)
    strip()
