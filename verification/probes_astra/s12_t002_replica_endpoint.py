"""S12, Astra 002. Normalized replicas, three flat cuts and an endpoint test.
Run with python -B -X utf8 -W error. No species sums.
"""
from math import pi, log, exp, sqrt
import numpy as np
from scipy.integrate import quad
from scipy.special import ellipk, ellipkm1
import sympy as s


def sc(w,n):
    return tuple(s.simplify(f.subs(n,1)) for f in (w-n*w.diff(n),w.diff(n,2)))


def replica():
    n,x=s.symbols("n x",positive=True)
    w=s.log((1+x**n)/(1+x)**n)
    S,C=sc(w,n)
    assert s.simplify(C-x*s.log(x)**2/(1+x)**2)==0
    assert s.simplify((w-n*w.diff(n)).diff(n).subs(n,1)+C)==0
    # The coefficient of n-1 in w/(1-n) is -w''(1)/2.
    h=s.Symbol("h")
    series=s.log((1+2**(1+h))/3**(1+h)).series(h,0,3).removeO().expand()
    assert s.simplify(2*series.coeff(h,2)-C.subs(x,2))==0
    # Independent integration of oscillator variances and entropies on H3.
    for h,g,expected in [(0,1,(-1/90,-1/30)),(.5,2,(-11/180,-1/10)),(1,2,(-16/45,-2/5))]:
        stat=-1 if h==.5 else 1
        def both(u):
            p=exp(-u)/(1-stat*exp(-u))
            factor=-g/pi*((u/(2*pi))**2+h*h)/(2*pi)
            return factor*(u*p-stat*np.log1p(-stat*exp(-u))),factor*u*u*p*(1+stat*p)
        out=[quad(lambda u:both(u)[j],0,100,epsabs=1e-12)[0] for j in (0,1)]
        assert np.allclose(out,expected,atol=1e-10,rtol=0)
        print("bulk log contribution",h,out)
    # Across a sphere integrate over cos(theta) first. u=s-r, p=(1-r)/u.
    u,p=s.symbols("u p")
    r,t=1-p*u,1+(1-p)*u
    inner=s.integrate(s.expand(40*u*r*t*(1-r*r)*(t*t-1)),(p,0,1))
    assert inner.coeff(u,3)==s.Rational(80,3) and inner.coeff(u,5)==-4
    # Replacing the radial gap cut by a Euclidean cut adds integral_0^eps inner/eps^6.
    assert s.integrate(inner,(u,0,x)).expand().coeff(x,4)==s.Rational(20,3)
    print("radial numerator / c",inner)
    # a1 (R coefficient) including determinant signs, in scalar units.
    a1=lambda d,e: d-6*e
    assert (a1(1,0),a1(1,s.Rational(1,6)),-a1(2,s.Rational(1,2)),a1(4,1)-2)==(1,0,1,-4)
    # Same proper-time weight or same PV masses for every cone term.
    # PV masses^2 = 0,1,2 with weights 1,-2,1 suppress both moments.
    J=quad(lambda t: (-np.expm1(-t)/t)**2,0,np.inf)[0]
    assert abs(J-2*log(2))<1e-12
    f=(1/n-n)/2
    assert sc(f,n)==(1,1) and sc(2*f-6*(1-n),n)==(-4,2)
    # Tip insertion -2*pi*xi*(1-n)*G_n with G_n=G_1/n.
    xi=s.Symbol("xi")
    a,b=sc(f-6*xi*(1-n)/n+6*s.log(2)*xi**2*(1-n)**2,n)
    assert s.expand(a-1+6*xi)==0 and s.expand_log(b,force=True).expand()==1-12*xi+12*s.log(2)*xi**2
    # Independently integrated split propagators give 6*J*xi^2 in C.
    assert abs(6*J-12*log(2))<1e-11
    # A continuous Gaussian edge variable has normalized log moment
    # (1-n) const - log(n)/2, per real bin-independent mode.
    assert sc(-s.log(n)/2,n)[1]==s.Rational(1,2)


def transverse_modes(N):
    # Mode-algebra regulator: periodic transverse lattice, discretize normal chain.
    # Two transverse Maxwell polarizations give two scalar chains (zero mode omitted).
    k=(np.arange(N)+.5)*pi/N
    d=2*(np.sin(k/2)**2)
    d=d[:,None]+d[None,:]
    r=np.sqrt(d*(2+d))-d
    a=r*(2-r)
    step=pi*ellipk(a)/ellipkm1(a)
    S=C=0.
    for j in range(22):
        e=(2*j+1)*step
        t=np.exp(-e)
        S+=np.mean(e*t/(1-t)-np.log1p(-t))
        C+=np.mean(e**2*t/(1-t)**2)
    return np.array([S,C])


def fermion():
    # Check the ordered absolute modular levels themselves, not just sums.
    for m in (.08,.23,.61,1.2):
        L=440
        h=np.diag(m*(-1.)**np.arange(L))
        i=np.arange(L-1)
        h[i,i+1]=h[i+1,i]=.5
        _,U=np.linalg.eigh(h)
        A=U[:L//2,:L//2]
        q=np.linalg.eigvalsh(A@A.T)
        q=q[(q>1e-7)&(q<1-1e-7)]
        e=np.sort(abs(np.log((1-q)/q)))
        k=(sqrt(1+m*m)-m)**2
        step=pi*ellipk(1-k*k)/ellipk(k*k)
        assert len(e)>=2 and max(abs(e/step-np.arange(len(e))-.5))<1e-6
    print("staggered chain: absolute levels j+1/2 checked for four masses")


def endpoint():
    # Exact SdS via z=sqrt(S)*(1-r/R), x=rho*(1-rho**2).
    # y=sqrt(S)*z*rho*(1+rho), S(rho^2-1)+y=-(1+rho)*z^2.
    # We include Jacobian for flat dy. Extra degeneracy exp(-lambda*y^2/(2S)).
    for lam in (0.,1.):
        for sign in (1,2):
            for T in (100,10000):
                def integrand(z,k):
                    rho=1-z/T
                    v=z*rho*(1+rho)
                    return (3*rho**2-1)*v**k*exp(-(1+rho)*z*z-lam*v*v/2)
                # |z|>12 has exponentially small tails. sign=2 is a formal signed extension.
                a,b=((-12 if sign==2 else 0),min(12,T*(1-1/sqrt(3))))
                m=[quad(lambda z:integrand(z,k),a,b,epsabs=1e-12)[0] for k in range(3)]
                var=m[2]/m[0]-(m[1]/m[0])**2
                pred=(1-2/pi if sign==1 else 1)/(1+lam)
                assert abs(var-pred)<5/T
            print("sides",sign,"lambda",lam,"variance/S",var,"limit",pred)
    # log Z(b)=S+S*b^2/2 + log Phi(b*sqrt(S*(1-eta))) + const for eta<1.
    b,T,h=s.symbols("b T h",positive=True)
    w=T**2*b**2/2+s.log(1+s.erf(b*T*s.sqrt(h/2)))
    assert s.simplify(w.diff(b,2).subs(b,0)/T**2-(1-2*h/s.pi))==0
    # Smooth local maximum need not dominate even if h''(1) vanishes.
    # Add S*rho^2*L*(1-alpha)^4 with L=8 at beta/beta_0=1.
    r=s.Rational(3,4)
    alpha=(3*r*r-1)/(2*r)
    gain=r*r-1+r*(1-r*r)+8*r*r*(1-alpha)**4
    assert gain>0
    print("quartic competitor gain/S",gain)


if __name__=="__main__":
    replica()
    a,b=transverse_modes(160),transverse_modes(320)
    assert abs(a[1]/a[0]-b[1]/b[0])<.001
    print("two polarization S,C, ratio",2*b,b[1]/b[0])
    fermion()
    endpoint()
