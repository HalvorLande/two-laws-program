"""S12 005. Distinguish log Z, S, C, edge character, clock and area labels."""
from math import exp, log, pi, gamma
import sympy as sp
from scipy.integrate import quad
from scipy.special import polygamma, ndtr
import numpy as np


def characters():
    # Laurent residue for log Z with n=beta/(2*pi).
    # This is a bulk thermal continuation only. Edge computed at n=1.
    R=sp.Rational
    t,n=sp.symbols("t n",positive=True)
    q=sp.exp(-t)
    def logz(chi):
        coeff=sp.series(chi,t,0,2).removeO().expand()
        return sp.expand((coeff*(n/t+t/(12*n)-t**3/(720*n**3))).expand().coeff(t,0))

    for h,bulk,ent,cap,edge,full in [
        (1,-R(16,45),-R(16,45),-R(2,5),-R(1,3),-R(31,45)),
        (2,-R(331,45),-R(61,45),-R(7,5),-R(16,3),-R(571,45))]:
        chi=2*((2*h+1)*q**(h+1)-(2*h-1)*q**(h+2))/(1-q)**3
        E={1:2*q/(1-q),2:(10*q**2-2*q**3)/(1-q)}[h]
        z=logz(chi)
        assert z.subs(n,1)==bulk and (z-n*z.diff(n)).subs(n,1)==ent
        assert z.diff(n,2).subs(n,1)==cap
        assert -logz(E).subs(n,1)==edge and bulk+edge==full
        missing=sum(2*l+1 for l in range(h))
        # Exact agreement of the normalized logarithmic functions, not just two derivatives.
        radial=(n-n**-3)/180-2*missing*(1/n-n)/12
        assert sp.simplify(z-n*bulk-radial)==0
        print("spin",h,"logZ bulk",z,"S bulk",ent,"C bulk",cap,
              "edge",edge,"total logZ",full,"S bulk + edge",ent+edge)
        if h==2:
            assert full-ent==edge-6
            # A value at one n constrains no 2nd derivative, even with S fixed.
            assert ((z+(n-1)**2).diff(n,2)-z.diff(n,2)).simplify()==2


def observer():
    # x=beta*q >=0. CLPW trace on functions of q has density exp(-x).
    for k in (1,2,3,5):
        def moment(j):
            def f(x):
                rho=x**(k-1)/gamma(k)
                return exp(-x)*rho*log(rho)**j
            return quad(f,0,np.inf,epsabs=1e-11)[0]
        var=moment(2)-moment(1)**2
        target=(k-1)**2*polygamma(1,k)
        assert abs(moment(0)-1)<1e-10 and abs(var-target)<1e-8
        print("shape",k,"Var(beta*q)",k,"capacity relative to CLPW trace",var)
        if k==2:
            assert abs(var-(pi*pi/6-1))<1e-8


def sectors():
    # Exact G relation. Keep identical W labels, change multiplicities of m.
    # For W in {1,2}, log D-K=log W and K is constant within each label.
    for w in ([1,2],[1,1,2],[1,1,1,1,2]):
        p=np.asarray(w)/sum(w)
        area=np.log(w)
        K=-np.log(p)
        assert np.allclose(K+area,log(sum(w)))
        assert all(np.ptp(K[area==a])==0 for a in np.unique(area))
        print(w,"Var(area)",p@(area*area)-(p@area)**2)
    # Tensor N copies of (1,2) gives N times variance; common W multiplier
    # changes all areas by a constant and leaves capacity unchanged.
    # Conditional variance need not be bounded pointwise by total variance.
    p=np.array([.99,.009,.001])
    K=-np.log(p)
    cm=p[1:]/sum(p[1:])
    vc=cm@(K[1:]**2)-(cm@K[1:])**2
    vt=p@(K**2)-(p@K)**2
    assert vc>vt and .01*vc<=vt
    print("conditional/total variance",vc/vt)
    # Coarse readout of Gaussian flux via actual bins. Avoid cdf cancellation.
    for delta in (.01,2.,6.,10.):
        x=np.arange(1,int(14/delta)+2)
        positive=ndtr(-(x-.5)*delta)-ndtr(-(x+.5)*delta)
        probs=np.r_[1-2*ndtr(-delta/2),positive,positive]
        assert abs(sum(probs)-1)<1e-12
        surprise=-np.log(probs)
        c=probs@surprise**2-(probs@surprise)**2
        print("width in sigma",delta,"capacity",c)
        if delta<.02:
            assert abs(c-.5)<1e-5
        if delta==10:
            assert c<.001


if __name__=="__main__":
    characters()
    observer()
    sectors()
