"""S14 T005. Rebuild Y5 from 004 analytically. Integrate with physical Jordan y as clock."""
import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.interpolate import make_interp_spline
from scipy.optimize import brentq

m,r,w,v = .3191,.00009,-.752,-.86
def sky(y):
    M,R = m*np.exp(3*y),r*np.exp(4*y)
    D = (1-m-r)*np.exp(3*((1+w+v)*y+v*np.expm1(-y)))
    E = D+M+R
    T = 3*(1+w-v*np.expm1(-y))*D/E
    S = (3*M+4*R)/E
    return M/E,D/E,E,S,T

def data(y):
    t = np.tanh(2*y)
    tp = 2*(1-t*t)
    a = .052/(1+np.exp(2*y-1))
    b = 2*(a/.052-1)
    f = a*t*t
    p = b*f+2*a*t*tp
    pp = (2*b*b+2*b)*f + 4*b*a*t*tp + 2*a*tp*(tp-4*t*t)
    M,d,E,S,T = sky(y)
    X2 = T-S*np.expm1(-f)-pp-(1+(S+T)/2)*p+p*p/2
    V = E*np.exp(-f)*(3*(d*np.exp(-f)-np.expm1(-f)-p)-.5*X2+.75*p*p)
    X = np.sqrt(X2)
    return f,p,X,V,p/X

Y = np.log(1101.)
yb = np.log(1e9)
grid = np.linspace(-.001,yb,50001)
f,p,X,V,B = data(grid)
assert min(X)>0 and min(V)>0 and max(abs(B))<.5
print("to z~1e9 min X, min V, max beta",min(X),min(V),max(abs(B)))
for y in [0.,Y,yb]:
    f,p,x,U,b = data(y)
    print("y, f, X, V/E, beta",y,f,x,U/sky(y)[2],b)
    assert abs(f)<1.3e-7 and abs(b)<.0005
assert data(0.)[4]==0
hy = 67400/3.08567758149e22*31557600
def cav(y):
    f,p,X,V,b = data(y)
    return np.log1p(.5*b*b)-f
def drift(y):
    e = 1e-7
    return (cav(y+e)-cav(y-e))/(2*e)*hy
assert abs(drift(0))<1e-22
for fn in (lambda y:abs(drift(y))/1.5e-14,lambda y:abs(data(y)[4])/.005):
    t = brentq(lambda y:fn(y)-1,0.,.03)
    print("lookback Myr",quad(lambda y:1/np.sqrt(sky(y)[2]),0,t)[0]/hy/1e6)

# Use scalar coordinate b defined by dx/db=X. b is evolved independently of y.
# v_E=dx/dt_E. No use of H_target in the forward Einstein constraint.
curve = make_interp_spline(grid,np.stack((data(grid)[0],X,V,B),axis=1),k=5)
dU = curve.derivative()
def rhs(y,state):
    b,vel = state
    f,x,U,beta = curve(b)
    M = 3*m*np.exp(3*y-2*f)
    R = 3*r*np.exp(4*y-2*f)
    HE = np.sqrt((M+R+U+vel*vel/2)/3)
    rate = HE-beta*vel/2
    return [-vel/(x*rate),(3*vel*HE+dU(b)[2]/x-beta*M/2)/rate]
f,p,x,U,b = data(Y)
s = solve_ivp(rhs,(Y,0.),(Y,-x*np.sqrt(sky(Y)[2]*np.exp(-f))),
              method="DOP853",rtol=3e-11,atol=1e-13,max_step=.015,dense_output=True)
assert s.success
y = np.linspace(0,Y,5001)
b,vel = s.sol(y)
f,x,U,beta = curve(b).T
HE = np.sqrt(((3*m*np.exp(3*y)+3*r*np.exp(4*y))*np.exp(-2*f)+U+vel*vel/2)/3)
HJ = np.exp(f/2)*(HE-beta*vel/2)
err = max(abs(HJ/np.sqrt(sky(y)[2])-1))
print("max dH/H, max field coordinate error",err,max(abs(y-b)))
assert err<1e-6 and max(abs(y-b))<1e-5
zs = np.array([.5,1.,1.5])
y = np.log1p(zs)
f,p,X,V,B = data(y)
q = .5*B**2
sigma = np.exp(-f)
mu = sigma*(1+q)
slip = (1-q)/(1+q)
assert np.allclose(mu*(1+slip)/2,sigma)
# Integrate growth rate and log D, backward in y. Matched growing initial amplitudes.
def grow(y,u):
    M,d,E,S,T = sky(y)
    g,L,ref,J = u
    h = (S+T)/2
    return [(2-h+g)*g-1.5*M*np.exp(cav(y)),-g,(2-h+ref)*ref-1.5*M,-ref]
s = solve_ivp(grow,(np.log(201.),0.),[1.,0.,1.,0.],rtol=1e-11,atol=1e-13,dense_output=True)
assert s.success
g,L,ref,J = s.sol(y)
dr = np.exp(L-J)
fs = g/ref*dr
print("z, mu-1, slip-1, Sigma-1, fs8-1, Sigma D ratio -1")
print(np.column_stack((zs,mu-1,slip-1,sigma-1,fs-1,sigma*dr-1)))
assert max(abs(fs-1))<.008 and min(fs)>.99 and max(fs)<1
print("relative matter amplitude that cancels Weyl shift at z=1",1/(sigma*dr)[1])
for z in [0.,10.]:
    _,L,_,J = s.sol(np.log1p(z))
    print("D ratio",z,np.exp(L-J))
print("dip dln(1+z), dz",quad(lambda x:sky(x)[4]/3,y[0],y[2])[0]/(y[2]-y[0]),
      quad(lambda z:sky(np.log1p(z))[4]/3,.5,1.5)[0])
# Running vacuum with separately conserved radiation: forced dust solution
# M_y=3(1-nu)M-4nu R, R_y=4R. Screen size for 004 endpoints.
for nu in [.018,.032]:
    rel = np.exp(-3*nu*Y)
    corr = rel-4*nu*r/m*(1101-rel)/(1+3*nu)
    print("nu, matter fraction vs conserved with and without radiation",nu,corr,rel)
    assert 0<corr<rel<.7
print("PASS")
