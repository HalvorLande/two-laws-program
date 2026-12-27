"""S23 T2. Separate diffusion, discrete labels, volume and chance of any exit."""
from scipy.optimize import brentq
from scipy.linalg import eigh_tridiagonal
from math import exp, log, sqrt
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


def rate(L):
    z = brentq(lambda z: 2*z*np.cos(z)+L*np.sin(z),pi/2,pi)
    return .25+(z/L)**2


def grid(L,N):
    h = L/N
    up,down = h**-2+.5/h,h**-2-.5/h
    a = np.full(N,up+down)
    a[0] -= down
    b = np.full(N-1,-sqrt(up*down))
    return eigh_tridiagonal(a,b,eigvals_only=True,select='i',select_range=(0,0))[0]


for L in (1.,8.,80.):
    ref = rate(L)
    err = abs(grid(L,8000)/ref-1)
    print('width',L,'n at zero exponent',3/ref,'grid error',err)
    check('reflect/killing '+str(L),err<.0003 and 3/ref<12)
check('sub-12 extinction by first moment',11*rate(8)>3)
# No floor, distance m*n. Moment generating function at alpha, including endpoint.
m = .4
def mgf(alpha,n):
    return exp(2*m*alpha/(1+sqrt(1-4*alpha/n)))
check('finite expected exit volume at equality',abs(mgf(3,12)-exp(6*m))<1e-11)
check('near-critical volume bias far larger than linear',m/sqrt(1-12/12.01)>10*(m+6*m/12.01))
# asymmetric jumps +1 and -2 bits, detailed fluctuation symmetry absent
f = lambda a: (6*2**(-a)+2**(2*a))/7
check('half tilt fails despite drift',f(1)==1 and f(log(3,2)/3)<f(.5)-.0002)
h = 5/8+2*sqrt(1/32)
b = (1-h)*(1+h**-1)/2
check('branch on stay changes sign',h+b>1>h*(1+b))
print('birth rates at criticality',1-h,1/h-1)
# Integrated cumulative hazard for the no-early-event path, t crossings left
def total(w):
    return exp(21-50/w)*(-np.expm1(-7*(3+1/w)))/(1+3*w)
for p in (1-exp(-1),.05,.001):
    w = brentq(lambda w:total(w)+np.log1p(-p),.1,10)
    print('probability',p,'width crossings',w)
    check('width at '+str(p),abs(1-exp(-total(w))-p)<1e-10)
# Gate with one door, fixed rule for all integer sizes, independent fresh uniform visits
# sum 2^-j over monotone path from j=2 gives union bound 1/2.
check('finite cumulative hazard leaves nonzero survival',np.prod(1.-2.**-np.arange(2,70))>.5)
print(f"{len(checks)}/{len(checks)} checks passed")
