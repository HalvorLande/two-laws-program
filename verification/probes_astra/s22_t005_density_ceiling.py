"""Actual minimizer (conditional nonrelativistic Hartree model): truncation bounds."""
from math import gamma
from s22_t005_drops import terms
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


def ceiling(d,m):
    mu,g,a,b,c=terms(d,m)
    omega=2*pi**(d/2)/gamma(d/2)
    A=mu*m*m/2
    R=np.sqrt(3*b/c)
    N=10*a*R**(d-2)/(c*R*R-b)
    r=np.sqrt(g/(A*omega))
    nmax=2*A*N/(g*r**(d-2))
    U=g*nmax/m
    # Enclosed mass <= m min(N,nmax V_d x^d).
    cross=(N*d/(omega*nmax))**(1/d)
    compact=mu*m*N/cross**(d-2)
    print("d, m, N, potential/m upper, compactness upper",d,m,N,U,compact)
    assert abs(A*omega*r*r/g-.5*2)<1e-13
    assert abs((A*omega*r*r*nmax/2+A*N/r**(d-2))/(m*U)-1)<1e-12
    return max(U,compact)


if __name__=="__main__":
    for d in (3,4,5,6,7):
        u,v=ceiling(d,1.e-4),ceiling(d,1.e-5)
        check("bounds scale as m^2",abs(v/u-.01)<1.e-10)
    for d in (4,5):
        check(f"d={d}, nonrelativistic minimizer estimates",ceiling(d,8.19e-20)<1.e-30)
    # Translated convolution with a positive kernel: monotone pairing is maximal aligned.
    for power in range(1,6):
        n=(1+np.sin(np.arange(23)*power))**2
        f=np.sqrt(n)*np.maximum(0,np.sqrt(n)-.8)
        check(f"truncated monotone pairing {power}",
              max(np.roll(n,j)@f for j in range(len(n)))<=n@f+1e-12)
    print(f"{len(checks)}/{len(checks)} checks passed")
