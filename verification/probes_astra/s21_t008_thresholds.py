"""Separate two conditional atom tests. Units rationalized with e^2=4pi/137.036."""
from math import exp, log, sqrt
from scipy.integrate import quad
from scipy.optimize import brentq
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


atom = sqrt(4*pi/137.036)*1.e-21


def C(m,w):
    # x=sqrt(4pi) M sin theta removes the extremal endpoint singularity.
    r = sqrt(4*pi)*m
    return 2*r*quad(lambda t:np.cos(t)*exp(-w*pi*m*m*(4-(1+np.cos(t))**2)),
                    0,pi/2,epsabs=1.e-12,epsrel=1.e-12)[0]


def U(m,eta):
    if eta==0:
        return 0.
    A = 4*pi*pi/90*(4*pi/3)*(100*m)**3
    beta=8*pi*m*(2-eta)
    t=max(beta,(3*A/(2*m*eta))**.25)
    return (t-beta)*2*m*eta + A/t**3


if __name__ == '__main__':
    for w in (1,2):
        bw = log(C(3,w)/atom-1)/(9*pi)
        rounded = (1.78488,1.77265)[w-1]
        print("w, threshold, ratio rounded bound to target",w,bw,C(3,w)/(exp(9*pi*rounded)+1)/atom)
        check("rounding up loses guaranteed exclusion",bw<rounded)
        for m in (2,3,6):
            exact = C(m,w)/sqrt(2*pi/w)
            approx = 1-3/(64*pi*m*m*w)
            check("first correction only",0<approx-exact<.0002)
        for eta in (0,.5,1):
            # w=2: equal prefactor opposite-pair route, no factor two.
            # w=1: conditional single-sector sum comparison, allowance factor two.
            def gap(r):
                m=r/2
                return log(C(m,w)/atom-1)-12*pi*m*m-U(m,eta)-log(3-w)
            r=brentq(gap,.2,3)
            print("w, eta, radius root",w,eta,r)
            check("crossover bracket",gap(r-.001)>0>gap(r+.001))
    print(f"{len(checks)}/{len(checks)} checks passed")
