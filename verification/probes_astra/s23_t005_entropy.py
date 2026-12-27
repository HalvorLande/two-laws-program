"""S23 T5. Falsify literal entropy crossover and single-point collapse tests."""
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


def gain(x,c):
    return x*x+c*np.expm1(.75*np.log1p(-x))


def eq(x):
    return 8*x*(1-x)**.25/3


x = brentq(lambda x:gain(x,eq(x)),.81,.999999)
c = eq(x)
print('transition',x,c,1/c,1/(3*pi*c))
check('mixture beats all heat at fill 1',gain(x,1)>.01 and c>1)
check('even a strictly smaller part improves',gain(x,1/.99)>0)
for f in (1.,1e-4,8.13e-23):
    check(f'small holes lose at fill={f}',gain(f/2,f)<0)
a = brentq(lambda x:eq(x)-1,.001,.7999)
check('unstable stationary hole at fill 1',a<.8 and 2-3/16*(1-a)**-1.25>0)

# A smooth normalized time-delay profile at core. Equal peak, unequal gradients.
# Linear radiation growing mode for an illustrative scalar curvature profile.
r = np.linspace(0,10,2001)
for width in (.5,1.,3.):
    z = 1.e-3*np.exp(-.5*(r/width)**2)
    delta = 4/9*(3/width**2-r*r/width**4)*z  # comoving Hubble length unit
    check(f'zero integrated contrast limit width={width}',abs(np.trapezoid(r*r*delta,r)-4/9*r[-1]**3/width**2*z[-1])<1e-9)
check('uniform delay has zero Laplacian',max(abs(np.diff(np.ones_like(r),n=2)))==0)
# Exact radiation solution: potential decays/oscillates inside sound horizon.
z = np.array([.01,.03,.1,1.,10.,100.])
T = 3*(np.sin(z)-z*np.cos(z))/z**3
check('regular radiation transfer',abs(T[0]-1)<2e-5 and abs(T[-1])<.0004)
print(f"{len(checks)}/{len(checks)} checks passed")
