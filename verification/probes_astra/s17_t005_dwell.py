"""S17 T5. Continuous unitary half-line, threshold resonance and exact occupation bounds."""
import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigh_tridiagonal
from scipy.special import j0,j1

checks=[]
def check(label,ok,*data):
    assert ok,(label,data)
    checks.append(label)
    print("PASS",label,*data)


def integral(f):
    return quad(f,0,np.pi,epsabs=1e-11,epsrel=1e-10,limit=250)[0]


a=np.sqrt(3.)
def walk(V,t,g=a,N=320):
    v=np.zeros(N)
    v[0]=V
    b=np.full(N-1,a)
    b[0]=g
    lam,U=eigh_tridiagonal(v,b)
    return abs((U[0]**2)@np.exp(-1j*lam[:,None]*np.atleast_1d(t)))**2


ts=np.arange(0,35,.1)
prob=walk(3.,ts)
check("W11 trapped-root asymptote not floor",prob.min()<.4 and
      abs(prob[-20:].mean()-4/9)<.002,prob.min(),ts[prob.argmin()])
# Boundary potential V=a. The continuum weight in angle theta is (1+cos theta)/pi.
z=2*a*ts
exact=j0(z)**2+j1(z)**2
check("threshold V=a has no atom and divergent dwell",
      abs(integral(lambda q:(1+np.cos(q))/np.pi)-1)<1e-12 and
      max(abs(exact-walk(a,ts)))<1e-11 and abs(ts[-1]*exact[-1]*np.pi*a-1)<.01)
for k in (0,1,3,11,57):
    area=2/(np.pi*a)*integral(lambda t: np.sin((k+1)*t)**2*np.sin(t))
    expect=2/(np.pi*a)*(1+1/(4*(k+1)**2-1))
    assert abs(area-expect)<1e-11
check("free tree exact dwell on every shell",np.isclose(8/(3*np.pi*a),.4900701293,atol=1e-6))
# Slow first link eta*a, no boundary potential. G00(z)=1/(z-g^2*m(z)).
# E=2a cos theta and m=e^(-i theta)/a at the upper rim.
def data(t,eta,k):
    E=2*a*np.cos(t)
    m=np.exp(-1j*t)/a
    G=1/(E-(eta*a)**2*m)
    v=G if k==0 else G*eta*(a*m)**k
    return -v.imag/np.pi,2*a*np.sin(t)


for eta in (.7,.25,.08,.025):
    assert np.all(1-walk(0.,ts,a*eta)<=(a*eta*ts)**2+1e-11)
    mass=integral(lambda t:np.prod(data(t,eta,0)))
    def dwell(k):
        return np.pi*integral(lambda t:data(t,eta,k)[0]**2*data(t,eta,k)[1])
    T0=dwell(0)
    cap=1/(a*np.sqrt(1-eta**2))
    assert abs(mass-1)<1e-11
    assert max(dwell(k) for k in (1,2,12,47))<=cap
    check("long finite root dwell, uniform later cap",.45<T0*eta**2*a<.85 and
          T0<cap/eta**2,eta,T0,cap)
# Actual log dimension log(d0 b^k), spectator copies of a b-ary tree.
b,d0=3,2**144
S0,h=np.log(float(d0)),np.log(b)
alpha=.8
eta=.08
f=lambda k:np.exp(-alpha*np.sqrt(S0+h*k))
def tail(n):
    u=np.sqrt(S0+h*n)
    return 2*(alpha*u+1)*f(n)/(h*alpha**2)


s=sum(f(i) for i in range(1,10001))
cap=1/(a*np.sqrt(1-eta**2))
check("all shells occupation-weighted cooling",tail(10000)+s<=tail(0)
      and tail(10000)<1e-30,cap*(f(0)/eta**2+tail(0)))
# Two degenerate initial levels couple identically to an arbitrarily dense band.
# Both have large row-norm relative to the level spacing. Antisymmetric input is dark.
d=500
H=np.diag(np.r_[0.,0.,np.linspace(-1.,1.,d)])
H[:2,2:]=np.sqrt(.1*(2/d)/(2*np.pi))
H[2:,:2]=H[:2,2:].T
v=np.r_[1.,-1.,np.zeros(d)]/np.sqrt(2)
check("many-way dark vector even at nominal rate above spacing",
      np.linalg.norm(H@v)<1e-13 and .1>20*2/d)
# Nonzero pointwise margin K-B=log(k+2) leaves a divergent harmonic sum.
k=np.arange(10000)
K=10*np.sqrt(k+1)
B=K-np.log(k+2)
x=np.exp(B-K)
check("W12 true Markov lower bound diverges",np.all(B<K) and x.sum()>8 and
      np.max(abs((k+2)*x-1))<1.e-11)
# Even a summable 1/p_k estimate misses recurrent walks. D_k=k+1, p_k constant,
# K_k=2 log(k+2) gives finite first-visit sum, but T_0 grows harmonically.
check("returns can outweigh first visits",(1/(k+2.)**2).sum()<1 and
      np.sum(1/(k+1.))>9)
print(f"{len(checks)}/{len(checks)} checks passed")
