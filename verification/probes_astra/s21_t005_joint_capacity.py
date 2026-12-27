"""Conditional cavity bounds. Keep all Dirichlet modes in the analytic upper bound."""
from math import exp, log, sqrt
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


def coeff(M, radius=100, g=4):
    return g*pi*pi*(4*pi/3)*(radius*M)**3/90


def joint(M, eta, radius=100):
    # eta bounds E/(2M) pointwise. beta prices the least area lost per unit.
    beta = 8*pi*M*(2-eta)
    A = coeff(M,radius)
    t = max(beta, (3*A/(2*M*eta))**.25)
    return (t-beta)*(2*M*eta)+A/t**3


def subset(M,eta,k):
    # Use k lowest radial l=0 modes per copy as an attainable lower estimate.
    w = np.arange(1,k+1)*pi/(100*M)
    E = 2*M*eta

    def energy(beta):
        z = np.exp(-beta*w)
        return 4*sum(w*z/(1-z))
    t = brentq(lambda b: energy(b)-E,1.e-5,1.e5)
    return t*E-4*sum(np.log1p(-np.exp(-t*w)))


if __name__ == "__main__":
    for m in (3,10,30,300):
        gross = coeff(m)/(8*pi*m)**3
        check(f"crude bound independent of M={m}",115<gross<116)
        for frac in (.0006,.0484,.088794):
            u = joint(m,frac)
            print("M, eta, joint correction nats, units b",m,frac,u,u/(pi*m*m))
            e = 2*m*frac
            bare = 4/3*(3*coeff(m))**.25*e**.75
            check("joint is positive and no worse than separate budgets",0<u<=min(bare,gross))
            for f in np.linspace(0,frac,201):
                x = 2*m*f
                assert 4/3*(3*coeff(m))**.25*x**.75-4*pi*x*(4*m-x) <= u+1e-9
    m = 3
    s1,s2 = [subset(m,.0006,k) for k in (1,10)]
    loss = 16*pi*m*m*(1-(1-.0006)**2)
    print("head-on mean E only, radial subsets 1/10, area saved at mean",s1,s2,loss)
    check("mean-only model can exceed area savings", s2>s1>loss)
    # Pointwise cap smaller than first frequency means no radiated cavity quantum.
    check("head-on sharp support at 3 would force vacuum",2*3*.0006 < pi/300)
    check("larger cavity makes room for 1 particle",
          2*3*.0006 > pi/3000 and log(4)>loss)
    # Whole count countermodel with bin capacities, fixed energy, neutral emission.
    initial = int(exp(4*pi*9))
    endpoint = int(exp(16*pi*9-loss))
    check("four orthogonal modes exceed b=8 fixed-c input threshold",
          4*endpoint//initial**2 > int(exp(8*pi*9)))
    print(f"{len(checks)}/{len(checks)} checks passed")
