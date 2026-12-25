"""A posteriori continuum certificates for T004. No reliance on BVP solver accuracy.
IEEE binary64 nearest +-*/ with one outward step, exact dyadic spline inputs.
See 005_astra.md for hypotheses. Inputs are the decimal CPL benchmarks in 004."""
import numpy as np
from scipy.integrate import solve_bvp

def down(x):
    return np.nextafter(x, -np.inf)

def up(x):
    return np.nextafter(x, np.inf)

class I:
    def __init__(self, l, h=None):
        self.l = l
        self.h = l if h is None else h
    def __add__(self, b):
        b = box(b)
        return I(down(self.l+b.l), up(self.h+b.h))
    __radd__ = __add__
    def __neg__(self):
        return I(-self.h, -self.l)
    def __sub__(self, b):
        return self + (-b)
    def __rsub__(self, b):
        return b+(-self)
    def __mul__(self, b):
        b = box(b)
        v = [self.l*b.l, self.l*b.h, self.h*b.l, self.h*b.h]
        return I(down(np.minimum.reduce(v)), up(np.maximum.reduce(v)))
    __rmul__ = __mul__
    def __truediv__(self,b):
        b = box(b)
        assert np.all(b.l>0)
        return self * I(down(1./b.h),up(1./b.l))

def box(x):
    return x if isinstance(x,I) else I(x)

def dec(x):
    return I(down(x),up(x))

def ex(x):
    t = x / 256
    assert np.min(t.l)>-.125 and np.max(t.h)<.125
    v = I(1.)
    for i in range(12,0,-1):
        v = 1.+v*t/i
    v = v+I(-1e-18,1e-18)  # exp(.125)*.125**13/13! < 1e-18
    for _ in range(8):
        v = v*v
    return v

K = 2048
end = 7*K+9
mesh = np.arange(end+1)/K
assert ex(I(mesh[-2])).h < 1101 < ex(I(mesh[-1])).l
assert ex(I(.015)).h < 1.0152
assert ex(dec(.69314718055)).h < 2 < ex(dec(.69314718057)).l
kappa = I(80000.)/80001
fits = [(.353,-.42,-1.75),(.3114,-.838,-.62),(.3275,-.667,-1.09),(.3191,-.752,-.86),(.313,-.803,-.72)]
for (m,w,v), lower in zip(fits,[.0163,.0107,.0135,.0123,.0115]):
    def rhs(y,x):
        g,p = x
        M,R = m*np.exp(3*y),.00009*np.exp(4*y)
        D = (1-m-.00009)*np.exp(3*((1+w+v)*y-v*(1-np.exp(-y))))
        h = (3*M+4*R+3*(1+w+v*(1-np.exp(-y)))*D)/(2*(M+R+D))
        return np.stack([p,-(1+h)*p-h*g+.5*(3*M+4*R)/(M+R+D)*g**3*80000/80001])
    t0 = np.linspace(0.,mesh[-1],401)
    s = solve_bvp(rhs,lambda a,b:[a[0]-1,b[0]-1.0152],t0,
                  np.stack([np.ones_like(t0),np.zeros_like(t0)]),tol=1e-10,max_nodes=24000)
    assert s.success
    # These binary64 values DEFINE the barrier.
    G,P = s.sol(mesh)
    G += 0.000039
    assert G[0]>=1 and max(abs(G))<2 and max(abs(P))<1
    A,B = I(G[:-1]),I(P[:-1])/K
    delta = I(G[1:])-A
    C = 3*delta-2*B-I(P[1:])/K
    D = B+I(P[1:])/K-2*delta
    def jet(t):
        g = A+t*(B+t*(C+t*D))
        p = (B+t*(2*C+t*(3*D)))*K
        pp = (2*C+t*(6*D))*(K*K)
        return g,p,pp,6*D*(K**3)
    def coefs(t):
        y = (t+I(np.arange(end,dtype=float)))/K
        a = ex(-y)
        M,R = dec(m)*ex(3*y), dec(.00009)*ex(4*y)
        de = (1-dec(m)-dec(.00009))*ex(3*((1+dec(w)+dec(v))*y-dec(v)*(1-a)))
        E = M+R+de
        r,d = R/E,de/E
        W = 3*(1+dec(w)+dec(v)*(1-a))
        S = (3*M+4*R)/E/2
        T = W*d/2
        h = S+T
        ds = (3-2*h)*S+2*r
        dt = (W-2*h)*T+1.5*dec(v)*a*d
        return S,T,h,ds,dt
    g,p,pp,_ = jet(I(.5))
    S,T,h,_,_ = coefs(I(.5))
    mid = pp+(1+h)*p+T*g+S*g*(1-kappa*g*g)
    g,p,pp,ppp = jet(I(0.,1.))
    S,T,h,ds,dt = coefs(I(0.,1.))
    deriv = ppp+(1+h)*pp+(ds+dt)*p+dt*g+T*p+ds*g*(1-kappa*g*g)+S*p*(1-3*kappa*g*g)
    res = mid+deriv*I(-.5/K,.5/K)
    conc = 3*kappa*S*g*g-h
    print(m,"max residual",max(res.h),"min comparison margin",min(conc.l))
    print(np.argmax(res.h),max(mid.h),g.l[-1])
    assert min(g.l)>0 and min(conc.l)>0 and max(res.h)<0
    assert g.l[-1]>1.0152
    i = int(.69314718*K)
    u = jet(I(.69314718055,.69314718057)*K-i)[0].h[i]
    assert u < ex(-dec(lower)/2).l
    print("certified ln F(1) >",lower,"Sigma(1) <=",up(u*u))
print("PASS")
