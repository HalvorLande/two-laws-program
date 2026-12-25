"""Astra S12 T8. Separated generators vs distributions, fixed area and timing."""
import sympy as s
from fractions import Fraction as F
import numpy as np


def null_limits():
    r,d,L,z=s.symbols("r d L z",positive=True)
    # x²=r²-2uv, Tvv Tvv = C_T Ivv²/(x²)^4, Ivv=-2u²/x².
    # Different generators on two parallel planes, u1-u2=-d
    # and v1=a>0, v2=-b<0. z=a+b, integral of ab at fixed z is z³/6.
    integrand=4*d**4*z**3/(6*(r*r+2*d*z)**6)
    full=s.integrate(integrand,(z,0,s.oo))
    assert s.simplify(full-1/(480*r**4))==0
    # Finite cutoff upper bound by dropping positive 2*d*z in the denominator.
    upper=d**4*L**4/(6*r**12)
    assert s.limit(upper,d,0,dir="+")==0
    print("split null opposite rays integrated first / (4 pi² C_T)",full,
          "fixed z cutoff then d -> 0: 0")
    # At equal time k_R k_L depends on x+x'. k_R k_R depends on x-x'.
    rl=s.integrate(z**3/6/(z**2+r**2)**4,(z,0,s.oo))
    assert s.simplify(3*rl-1/(24*r**4))==0
    rr=s.integrate(2/(z**2+r**2)**4,(z,0,s.oo))/3
    assert s.simplify(rr-5*s.pi/(48*r**7))==0
    print("RL / (3 pi² C_T)",rl,"RR leading coefficient of L³ in same units",rr)
    # For unit de Sitter hyperboloid X=(v,w,v), |w|=1. N=dX/dv.
    a,b,c=s.symbols("a b c",real=True)
    X=s.Matrix([a,1,0,0,a])
    Y=s.Matrix([b,s.cos(c),s.sin(c),0,b])
    N=X.diff(a)
    g=s.diag(-1,1,1,1,1)
    dot=lambda A,B:(A.T*g*B)[0]
    assert dot(X,Y)==s.cos(c) and dot(X,N)==dot(Y,N)==dot(N,N)==0
    print("de Sitter invariant Z and mixed derivative",dot(X,Y),s.diff(dot(X,Y),a,b))


def contact():
    # Grid covariance a*I+b*(-Delta) is positive and local. Sum over a square.
    # Count oriented links crossing the boundary on a larger periodic lattice.
    for L in (4,8,16,32):
        w=np.zeros((2*L,2*L),dtype=int)
        w[:L,:L]=1
        mass=int((w*w).sum())
        grad=sum(int(((w-np.roll(w,1,axis=i))**2).sum()) for i in (0,1))
        assert (mass,grad)==(L*L,4*L)
        assert sum(int(((np.ones_like(w)-np.roll(np.ones_like(w),1,i))**2).sum()) for i in (0,1))==0
        print("L",L,"white vs pure derivative variance",mass,grad)


def area_and_clock():
    # G model: area log W in units 1/(4G), alternatives per m.
    W=np.array([3,3,2,1])
    p=W/W.sum()
    K=-np.log(p)
    A=np.log(W)
    var=lambda p,k:p@(k*k)-(p@k)**2
    assert np.allclose(A+K,np.log(W.sum()))
    assert abs(var(p,K)-var(p,A))<1e-14 and var(p,A)>0
    assert all(np.ptp(K[A==a])==0 for a in set(A))
    # A different state's fixed-area block with a flat factor and bulk weights 1:2.
    for D in (1,16,512):
        pr=np.kron(np.ones(D)/D,[1/3,2/3])
        assert abs(var(pr,-np.log(pr))-2*np.log(2)**2/9)<1e-12
    print("conditional G capacity 0, other fixed-area block",2*np.log(2)**2/9)
    # A finite conditional clock with separate area and clock readouts.
    # Conditioning on a fixed reading removes the clock contribution.
    probs=np.outer([1/3,2/3],[1/4,3/4])
    joint=var(probs.ravel(),-np.log(probs.ravel()))
    cond=probs[:,0]/probs[:,0].sum()
    assert abs(joint-var(cond,-np.log(cond))-3*np.log(3)**2/16)<1e-13
    # Original Sprint 6 numbers, not current observational priors.
    P=F(21,10**10)
    ratio=lambda S,eps:F(1)/(4*eps**2*S*P)
    assert ratio(2*10**11,1)==F(1,1680)
    r=F(36,1000)
    assert ratio(16/(r*P),1)==r/64
    print("power for f=1 with rounded S",ratio(2*10**11,1),
          "r=.036",r/64,"rms with rounded S",float(F(1,1680))**.5)


if __name__=="__main__":
    null_limits()
    contact()
    area_and_clock()
