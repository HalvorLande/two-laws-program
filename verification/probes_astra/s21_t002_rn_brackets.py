"""Rationalized RN sums, one or two charged inputs, finite lattice and folding tests."""
from math import exp, sqrt, log
from scipy.integrate import quad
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


def weight(x,m,w):
    z = (x/m)**2/(4*pi)
    if z>1:
        return 0.
    u = z/(1+sqrt(1-z))
    return exp(-w*(x*x/2+pi*m*m*u*u))


def integral(m,w):
    return 2*quad(lambda x:weight(x,m,w),0,sqrt(4*pi)*m,
                  epsabs=1.e-12,epsrel=1.e-12)[0]


def lattice(g,m,w):
    return 1+2*sum(weight(g*j,m,w) for j in range(1, int(sqrt(4*pi)*m/g)+1))


def theta(g):
    return 1+2*sum(exp(-.5*(g*j)**2) for j in range(1,int(14/g)+1))


if __name__ == "__main__":
    for m in (.2,1,3,7):
        for w in (1,2):
            c=integral(m,w)
            print("M, multiplicity, integral, relative to Gaussian",m,w,c,c/sqrt(2*pi/w))
            check(f"sum error <= one for M={m}, w={w}",
                  all(abs(lattice(g,m,w)-c/g) <= 1+1e-10 for g in np.geomspace(.01,12,61)))
            if m==3:
                e = sqrt(4*pi/137.036)
                print("b threshold with +1 correction, b=1 floor/e",
                      log(c/(1e-21*e)-1)/(9*pi),c/(exp(9*pi)+1)/e)
                check("M=3 RN loss under 0.2 percent", .998<c/sqrt(2*pi/w)<1)
    # Full rank does not imply both directions dense. Same fundamental area.
    a,b = .01,10
    check("Gaussian aspect ratio changes count by >3.9x",
          theta(a)*theta(b) > 3.9*theta(sqrt(a*b))**2)
    check("RN aspect ratio changes count by >3.9x",
          lattice(a,3,1)>3.9*2*pi/(a*b))
    for n in (11,101,1001):
        g = 1.1/n
        lightest = sum(exp(-.5*(g*min(j,n-j))**2) for j in range(n))
        folded = theta(g)/theta(n*g)
        print(n,lightest/n,folded/n)
        check(f"distinct prescriptions, n={n}",lightest/n<.96 and .99999<folded/n<=1)
    print(f"{len(checks)}/{len(checks)} checks passed")
