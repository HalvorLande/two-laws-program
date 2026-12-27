"""S23 T8. Finite bath barrier, sustained arrivals and equal-angle history weights."""
from scipy.integrate import solve_ivp, quad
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


def c(x):
    return 8*x*(1-x)**.25/3


def gain(x,f):
    return x*x+f*np.expm1(.75*np.log1p(-x))


for f in (1.,.1,.001):
    x=brentq(lambda y:c(y)-f,0,.8)
    ratio=-gain(x,f)/(3*f/8)**2
    print('fill, barrier / bath estimate',f,ratio)
    check('barrier is asymptotic',ratio>1 and ratio<1+.25*f)
# Exact D5 lower bound in an ideal age mixture.
def bound(a):
    b=min(pi/4,a)
    p=np.array([np.cos(b)**2,np.sin(b)**2])
    return np.log(2)+(p[p>0]*np.log(p[p>0])).sum()


for r in (.1,1.,10.):
    avg=quad(lambda x:bound(x)*r*np.exp(-r*x),0,pi/4)[0]
    check(f'age lower bound at G/J={r}',avg>bound(.4)*(-np.expm1(-r*.4))>0)
# T4 scalar field flow. Find all sampled bracket crossings and use endpoint
# angles, independently checking via the squared velocity Jacobian.
C=np.sqrt(4*pi/3)
def stop(t,y):
    return np.hypot(y[0],y[1])-.1
stop.terminal=True


def run(theta):
    def flow(t,y):
        x,v,n=y
        H=C*np.hypot(x,v)
        return [v,-x-3*H*v,H]
    sol=solve_ivp(flow,(0,100),[np.cos(theta),np.sin(theta),0.],
                  method="DOP853",events=stop,rtol=2e-12,atol=1e-14)
    assert sol.success
    x,v,n=sol.y_events[0][0]
    return n-4,np.arctan2(v,x),np.exp(-3*n)*(np.sin(theta)/v)**2


mesh=np.linspace(-pi/2,pi/2,41)
vals=np.array([run(t)[0] for t in mesh])
jumps=np.where(vals[1:]*vals[:-1]<0)[0]
check('two brackets in sampled half-circle',len(jumps)==2 and vals[20]>0)
lo,hi=[brentq(lambda t:run(t)[0],mesh[j],mesh[j+1]) for j in jumps]
early=(hi-lo)/pi
late=(run(hi)[1]-run(lo)[1])/pi
# Fixed Gauss nodes, independent of the endpoint angular subtraction.
nodes,weights=np.polynomial.legendre.leggauss(48)
integral=(hi-lo)/2*sum(w*run((lo+hi+(hi-lo)*z)/2)[2] for z,w in zip(nodes,weights))/pi
print('roots',lo,hi,'fractions',early,late,integral)
check('Jacobian agrees with angle displacement',abs(integral-late)<1e-9)
check('early and late scales',.50<early<.60 and 1e-6<late<5e-5)
print(f"{len(checks)}/{len(checks)} checks passed")
