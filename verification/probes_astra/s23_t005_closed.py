"""S23 T5. LRS Bianchi IX escape at arbitrarily small volume."""
from scipy.integrate import solve_ivp,quad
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


def evolution(a,b,dust,T):
    # Lambda=3, 8 pi rho = 3C/(a^2 b), h=log directional derivative
    v = a*a*b
    h = np.sqrt(1+dust/v-(4/a**2-b*b/a**4)/3)
    def flow(t,y):
        x,z,p,q = y
        R = np.exp(-2*x)
        S = np.exp(2*z-4*x)
        K = 2*p+q
        B = 3+1.5*dust*np.exp(-2*x-z)
        return [p,q,B-4*R+2*S-p*K,B-2*S-q*K]
    ans = solve_ivp(flow,(0,T),[np.log(a),np.log(b),h,h],
                    t_eval=np.linspace(0,T,500),rtol=2e-11,atol=1e-12,method="DOP853")
    assert ans.success
    x,z,p,q = ans.y
    u = (2*x+z)/3
    E = p*p+2*p*q+4*np.exp(-2*x)-np.exp(2*z-4*x)
    check(f'constraint a={a}, b={b}, C={dust}',max(abs(E/(3+3*dust*np.exp(-3*u))-1))<1e-8)
    print('initial, final volume radii',np.exp(u[[0,-1]]),'late rates',p[-1],q[-1])
    return x,z,p,q

for b in (1e-3,1e-9,1e-18):
    x,z,p,q = evolution(2.,b,0.,22)
    check(f'escape b={b}',min(p)>.5 and max(np.exp(z-x))<.01 and
          min(q)>.5 and 2*x[-1]+z[-1]>0 and abs(p[-1]-q[-1])<1e-8)
for a in (.03,.15):
    x,z,p,q = evolution(a,1.2*a,.41,12)
    check(f'dust lower barrier a={a}',min((2*p+q)/3)>0 and x[-1]>5)
r = np.geomspace(.001,10,1000)
check('LRS curvature bounded by round value',max((4-r*r)*r**(2/3))<=3)
# No universal departure time near the unstable Schwarzschild-de Sitter rest radius.
M = .1
s = M**(1/3)
c = np.sort(np.roots([1,0,-1,2*M]))[-1]
def elapsed(eps):
    a = s*(1+eps)
    # v^2=(r-a)(r+a-2M/(ar)). Write r=a+u² to remove the root.
    return quad(lambda u: 2/np.sqrt(2*a*(1-(s/a)**3)+u*u*(1+2*M/a**2/(a+u*u))),
                0,np.sqrt(c-a),epsabs=1e-10)[0]
t = np.array([elapsed(e) for e in (1e-2,1e-5,1e-8,1e-11)])
print('proper times',t)
check('log divergence',t[-1]>13 and abs((t[-1]-t[-2])/np.log(1000)-1/np.sqrt(3))<1e-4)
print(f"{len(checks)}/{len(checks)} checks passed")
