"""Charge-dependent RN constants, equal mass branch per label, net neutral exterior."""
from math import log, exp, sqrt
from scipy.optimize import brentq, minimize_scalar
from s21_t008_thresholds import U, atom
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


def penalty(m,x):
    z=x*x/(4*pi*m*m)
    return pi*m*m*(z/(1+sqrt(max(0,1-z))))**2


def drift(m,x):
    return penalty(m,x)-penalty(2*m,x)


def log_floor(m,eta):
    def f(x):
        return log(2*x)-np.logaddexp(0,log(2)+12*pi*m*m+U(m,eta)+drift(m,x))
    opt=minimize_scalar(lambda x:-f(x),bounds=(.00001,sqrt(4*pi)*m),method="bounded")
    return f(opt.x),opt.x


if __name__ == '__main__':
    for m in (.5,1,3,10):
        xs = np.linspace(0,sqrt(4*pi)*m,101)
        shifts = [drift(m,x) for x in xs]
        check(f"monotone RN drift M={m}",all(np.diff(shifts)>0))
        val,L = log_floor(m,0)
        print("M, witness window, effective prefactor",m,L,exp(val+12*pi*m*m))
        check("numerical optimizer compared with grid",val>=max(
            log(2*x)-np.logaddexp(0,log(2)+12*pi*m*m+drift(m,x)) for x in xs[1:])-1e-6)
    for eta in (0,.5,1):
        gap=lambda r:log_floor(r/2,eta)[0]-log(atom)
        r=brentq(gap,.2,3)
        print("eta, sufficient radius crossing, L",eta,r,log_floor(r/2,eta)[1])
        check("witness brackets",gap(r-.001)>0>gap(r+.001))
    print(f"{len(checks)}/{len(checks)} checks passed")
