"""S14 T011. Check T010 via entropy-coordinate flow, cosmic time and a timelike QEI."""
import math
import sympy as sp
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

# Work entirely in entropy space, eps arbitrary and strictly positive.
S = sp.Symbol("S",positive=True)
a = sp.Symbol("a",real=True)
eps = sp.Function("eps",positive=True)(S)
n = 2*eps*S
eps2 = n*eps.diff(S)/eps
D = 2/S
# dphi/dS = J on increasing branch, from the classical background.
J = 1/(S*sp.sqrt(2*eps))
def dphi(f):
    return f.diff(S)/J
assert sp.simplify(D/J**2-2*n)==0
# Ito change of variable applied in reverse, phi=phi(S).
# Starting from arbitrary phi convention a, match Ito drifts via J m_S + J' V/2.
mu = sp.sqrt(2*eps)
def drift(aa, bare):
    return sp.simplify((bare+aa*dphi(D)/2-J.diff(S)*n)/J)
m = drift(a,mu)
r = sp.simplify((m-n.diff(S))/n)
assert sp.simplify(r-1+(2*a*eps+eps2/2)/n)==0
rho = sp.exp(S)*S**(-a)/sp.sqrt(eps)
assert sp.simplify(rho.diff(S)/rho-r)==0
assert sp.simplify((rho/J)*sp.exp(-S)*D**(1-a)-sp.sqrt(2)*2**(1-a))==0
# Same physical process under convention change only if the bare drift changes.
assert sp.simplify(drift(a,mu-a*dphi(D)/2)-drift(0,mu))==0
for aa in [0,sp.Rational(1,2),1]:
    gap = sp.simplify((m-n-n.diff(S)).subs(a,aa))
    print("a, gap from unit slope",aa,gap)
    assert sp.simplify(gap+2*aa*eps+eps2/2)==0
C = np.euler_gamma + math.log(2)-2
print("leading omitted power correction",-2*(C+1)*.002-C*.03)
# A constant nonzero current changes the relation, even at fixed r.
# On an interval p=constant, V=constant and m=1 imply j/p=1.
# Barotrope with free intercept and dp/drho = 1, p>rho even with Lambda=0.
p = lambda rho: rho+1
assert p(1)>1 and p(2)-p(1)==1

# Plateau example integrated in cosmic time with H from Friedmann.
c = math.sqrt(2/3)
def pot(phi):
    return (-np.expm1(-c*phi))**2
def h(phi,vel):
    return np.sqrt((pot(phi)+.5*vel**2)/3)
def flow(t,u):
    phi,vel,N = u
    H = h(phi,vel)
    e = math.exp(-c*phi)
    return (vel,-3*H*vel-2*c*e*(1-e),H)
def finish(t,u):
    return u[1]**2-pot(u[0])
finish.terminal = True
finish.direction = 1
s = solve_ivp(flow,(0,600),(6.,0.,0.),events=finish,dense_output=True,method="DOP853",
              rtol=2e-12,atol=1e-14,max_step=.5)
assert s.status==1
phi,v,N = s.y[:,-1]
t0 = brentq(lambda t:s.sol(t)[2]-N+57,0,s.t[-1])
ph,vp,_ = s.sol(t0)
factor = (h(phi,v)/h(ph,vp))**2
ratio = 8*(vp/h(ph,vp))**2
print("plateau H ratio squared, r, edge power fraction / f",factor,ratio,factor*ratio/64)
assert .239<factor<.241 and .0033<ratio<.0035
# Fewster & Roman, gr-qc/0209036 Eq III.10. Single real free minimally coupled
# massless scalar in Minkowski 4D, inertial timelike sampling, |ell.v|=1.
u = sp.Symbol("u",real=True)
g = u**2*(1-u)**2
def normsq(f):
    return sp.integrate(sp.expand(f**2),(u,0,1))
assert all(g.subs(u,t)==g.diff(u).subs(u,t)==0 for t in [0,1])
K = normsq(g.diff(u,2))/normsq(g)
assert K==504
hbar = 6.582119569e-16  # eV s
H0 = 67400/3.08567758149e22*hbar
delta = 3*.69*.1*(2.435323e27*H0)**2
duration = (float(K)/(12*math.pi**2*delta))**.25*hbar
print("Rayleigh quotient, null deficit eV^4, proper duration s",K,delta,duration)
assert 7e-13<duration<8e-13 and duration*16**.25>1e-12
print("PASS")
