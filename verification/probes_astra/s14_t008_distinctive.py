"""S14 008. Conditional identities, finite-step counterexamples and scope tests for 006/007."""
from math import pi, log, exp, sqrt, sin, isclose
from itertools import product
from fractions import Fraction as Q
from scipy.optimize import brentq
import sympy as sp

x = sp.Symbol("x",real=True)
H = sp.Function("H")(x)
S = 8*sp.pi**2/H**2
velocity = -2*sp.diff(H,x)/H
eps = velocity**2/2
D = H**2/(4*sp.pi**2)
n = S.diff(x)*velocity
V = S.diff(x)**2*D
ito = S.diff(x,2)*D/2
eps2 = velocity*eps.diff(x)/eps
res = n+ito-(V+V.diff(x)/S.diff(x))/2
assert sp.simplify(V-2*n)==0
assert sp.simplify(res+eps2/2)==0
assert sp.simplify(res-2*sp.log(H).diff(x,2))==0
r = 1-eps2/(2*n)
assert sp.simplify(n+ito-(V*r+V.diff(x)/S.diff(x))/2)==0
print("Ito mismatch for log density slope 1",sp.simplify(res))
print("effective slope",sp.simplify(r))
# Homogeneous finite walk with multiplicity ratio two. Equal current per link.
d = log(2)
mean = d/3
var = d*d-mean*mean
assert isclose(2/3*exp(-d)+1/3*exp(d),1.)
assert abs(var/(2*mean)-1)>.07
print("finite variance / twice mean",var/(2*mean),"raw second moment ratio",d*d/(2*mean))
# Even matching the leading variance, a one-point third cumulant is no spatial bispectrum.
# Equal variance per step: symmetric vs asymmetric standardized increments.
for p in [Q(1,2),Q(1,5)]:
    b = sqrt(float((1-p)/p))
    assert abs(p*b-(1-p)/b)<1e-12 and isclose(p*b*b+(1-p)/b**2,1.)
    print("first two moments 0,1; skew",p*b**3-(1-p)/b**3)
e = .002
ratio = 16*e
nt = -2*e/(1-e)
print("power law r, exact tensor tilt, leading",ratio,nt,-ratio/8)
assert abs(nt+ratio/8)>8e-6
assert isclose(.036/64,.0005625)
for Hratio in (1.,.5):
    P,rt = 2.1e-9,.032
    Send = 16/(P*rt*Hratio**2)
    assert isclose(1/(4*P*Send),rt/64*Hratio**2)
    print("end/pivot H, fractional power per unit edge coefficient",Hratio,1/(4*P*Send))
print("relative Ito drift deficit",.03/(2*(2/2.1e-9)))
assert isclose((2/3)*.5,(1/3)*1.)
# At fixed eps, eps2 the next Hubble flow parameter is free.
for e3 in [-.02,.02]:
    print("leading running at eps=.002, eps2=.03",-.03*(2*e+e3))
# Same (mass,history) domain and same likelihood. Marginal mass quantile depends on prior.
# L(m,u)=(1-m*u)^2, 0<=m,u<=1. Priors du and d(u^2).
for a,b in [(1.,1/3),(4/3,.5)]:
    cdf = lambda t:t-a*t**2/2+b*t**3/3
    t = brentq(lambda t:cdf(t)/cdf(1)-.95,0,1)
    print("toy 95% quantile",t)
    if a == 1.:
        prev = t
    else:
        assert abs(t-prev)>.02

# Four branches. Translating both masses by same split along the separation axis.
C = 6.67430e-11*1e-28*2/1.054571817e-34
D0 = 2e-4
for delta in [0.,1.e-4]:
    invariant = C*(2/D0-1/(D0+delta)-1/(D0-delta))
    print("single phase, invariant phase, concurrence",C/D0,invariant,abs(sin(invariant/2)))
    assert (abs(invariant)<1e-12)==(delta==0.)
# Vector charge freedom with right-handed neutrino. Physical chiralities for Y + b(B-L).
for b in [Q(0),Q(1,97),Q(-1,2)]:
    q,l = Q(1,6)+b/3,-Q(1,2)-b
    u,d,e,nu = q+Q(1,2),q-Q(1,2),l-Q(1,2),l+Q(1,2)
    for power in (1,3):
        assert 6*q**power+2*l**power==3*u**power+3*d**power+e**power+nu**power
    assert 3*q+l==0 and 2*q-u-d==0
    assert 2*u+d+e==0 and u+2*d==b and nu==-b
# Faint applies to a norm. Illustrative Heaviside-Lorentz coupling units.
charge = sqrt(4*pi/137.036)
for fraction in (1e-21,.8e-24):
    mass = sqrt(log(sqrt(2*pi)/(charge*fraction))/pi)
    print("bold count M, careful log10 g",mass,(log(sqrt(2*pi))-12*pi*mass**2)/log(10))
assert 2e-23<.000511/1.22e19<5e-23
z = .000511/1.22e19
print("CKN sizes",sqrt(z)/(137*2*pi),z**(2/3)/(137*2*pi),z,z/(137*2*pi))
assert sqrt(z)/(137*2*pi)/z<1e10
# Counterexample to counting fixing a probe response, same spectrum and operator norm.
for spectrum in [(0,1,2),(0,2,1)]:
    assert sorted(spectrum)==[0,1,2]
    print("transition threshold with probe coupling only 0 to 1",spectrum[1])
# 'awake' is a mean. Linear response in two equally weighted sectors.
occ = .3
absorption = .4
assert isclose(sum([0.,2*absorption*occ])/2,absorption*occ)
print("halfway suppression by .001, lifetime ratio",.875+.125/.001)
assert .875+.125/.001>100
# Single common world does not establish observational equivalence.
standard = set(product(range(2),repeat=2))
rows = {(0,0),(1,1)}
assert rows<standard and all({u[j] for u in standard}=={u[j] for u in rows} for j in range(2))
# Canonical field with negative V positive density, c_s=1. Pace upper bound needs DEC.
K,U = 2.,-1.
assert 1.5*(1+(K-U)/(K+U))==6.
print("PASS")
