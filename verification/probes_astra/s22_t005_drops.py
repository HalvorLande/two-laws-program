"""Gaussian sufficient binding, compactness and deformations in Einstein units.
hbar=c=G_D=1. R is Gaussian width. No relativistic equilibrium assumed.
"""
from math import gamma, exp, sqrt
from scipy.special import roots_jacobi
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


def terms(d,m):
    omega=2*pi**(d/2)/gamma(d/2)
    mu=16*pi/((d-1)*omega)
    g=1/(4*m*m)
    a=d/(4*m)
    b=g/(2*(2*pi)**(d/2))
    c=mu*m*m*2**(1-d/2)/(4*gamma(d/2))
    return mu,g,a,b,c


def trial(d,m):
    mu,g,a,b,c=terms(d,m)
    R=sqrt(3*b/c)
    n0=a*R**(d-2)/(c*R*R-b)
    n=10*n0
    Ncompact=.1*R**(d-2)/(mu*m)
    kin=a/R**2
    rep=n*b/R**d
    grav=-n*c/R**(d-2)
    # Largest compactness over r bounded by using central density for r<R.
    density=n/(pi**(d/2)*R**d)
    chi=mu*m*n/R**(d-2)
    ub=chi*max(1,1/gamma(1+d/2))
    print("d, m, R, sufficient N>, N at chi=.1, chi upper, |E|/(Nm), gn(0)/m",
          d,m,R,n0,Ncompact,ub,-(kin+rep+grav)/m,g*density/m)
    return (kin+rep+grav<0 and n<Ncompact and ub<1e-4 and
            0 < -(kin+rep+grav)/m < 1e-4 and g*density/m<1e-4 and R*m>100)


def angular(d,t):
    # Axis stretch exp(t), all transverse factors exp(-t/(d-1)).
    x,w=roots_jacobi(96,(d-3)/2,-.5)
    sq=(1+x)*exp(2*t)/2+(1-x)*exp(-2*t/(d-1))/2
    def av(s):
        return w@(sq**(-s/2))/sum(w)
    return abs(av(d)-1)<1e-9 and av(d-2)<1 and (exp(-2*t)+(d-1)*exp(2*t/(d-1)))>d


if __name__=="__main__":
    for d in [3,4,5,6,8,10]:
        check(f"ellipsoidal deformations cost energy d={d}",
              all(angular(d,t) for t in (-.5,-.2,.2,.5)))
    for d in (3,4,5,6):
        check(f"weakly gravitating trial d={d}",trial(d,1e-4))
    for d in (4,5):
        check(f"1 GeV scaling d={d}",trial(d,8.19e-20))
    # Negative energy stationary density: (d-2)|W|=2T+dC.
    for d in (3,4,5,6,12):
        x=np.geomspace(.01,100,150)
        w=(2+d*x)/(d-2)
        bound=1+x-w<0
        check(f"negative stationary energy implies strict scale curvature d={d}",
              np.all((4+ d*d*x-(d-2)**2*w)[bound]>0))
    print(f"{len(checks)}/{len(checks)} checks passed")
