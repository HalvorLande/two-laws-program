"""S17 T8. Sampling and spectral tests. Deterministic finite checks and explicit limits."""
import numpy as np
from scipy.integrate import quad
from scipy.linalg import solve_discrete_lyapunov

checks=[]
def check(label,ok,*data):
    assert ok,(label,data)
    checks.append(label)
    print("PASS",label,*data)


# Galton-Watson: expected count and extinction are different tests.
n=20
p=1/n
z=0.
for i in range(10000):
    z=(1-p+p*z)**n
check("critical, diverging expected count yet extinction",z>.999 and n*p==1,z)
# Perfectly correlated children: all survive together until a shared geometric end.
# Same marginals and mean as independent branching, finite lifetime almost surely.
p=.1
m=n*p
check("supercritical expected count even with common terminal draw",
      m**60>1.e17 and p**60<1.e-59)
# Continuous volume weight. Early true count 1, false intensity lambda per time.
# Hazard zero until protected evaporation, then g>3.
g,L=4.,15.
cost=80.
total=np.exp(-cost)*(np.expm1(3*L)/3+np.exp(3*L)/(g-3))
direct=quad(lambda t:np.exp(-cost+3*t-g*max(0.,t-L)),0,100,points=[L],epsabs=1e-26)[0]
check("finite tiny global weight with guaranteed early survival",L>1/3 and
      total<1e-12 and abs(total-direct)<1e-26,total)
# Two ensembles, identical local observations to an observer in the chosen patch.
# The true/trace fraction of expected counts differs from expected sampled fraction.
true=np.array([1.,1.])
false=np.array([0.,10000.])
weights=np.array([.999,.001])
check("size bias",weights@(true/(true+false))>.99 and
      (weights@true)/(weights@(true+false))<.1)
# v=dS/dt=3/E. With physical densities the integral is proportional to int R dR
# at equality. With per-horizon-patch rate it is proportional to int R^-2 dR.
check("critical volume rate depends on units of the intensity",
      abs(quad(lambda x:1/x**2,1,np.inf)[0]-1)<1e-12 and
      quad(lambda x:x,1,1000)[0]>1.e5)
# Single coherent survival operator need not be invisible. K maps all pure states
# to pure postselected states but an unequal attenuation is detectable.
K=np.diag([.99,.8])
v=np.array([1,1j])/np.sqrt(2)
w=K@v
w/=np.linalg.norm(w)
check("state-dependent survival marks superpositions",abs(v.conj()@w)<.999)
# A finite-life counterexample to exact kept -> endless: all questions available
# at each tick until the end. A conjugation preserves the full matrix algebra.
X=np.array([[0.,1.],[1.,0.]])
Z=np.diag([1.,-1.])
Y=1j*X@Z
U=(X+Z)/np.sqrt(2)
ops=[np.eye(2),X,Y,Z]
for t in range(7):
    W=np.linalg.matrix_power(U,t)
    assert np.linalg.matrix_rank(np.array([(W@a@W.T).ravel() for a in ops]))==4
check("same future algebra at every live date",True)
# Lossless multiport scatterer: exact impulse bound by telescoping, also after
# projecting onto a subroom of the entire finite network.
rng=np.random.default_rng(17008)
def haar(d):
    q,_=np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))
    return q


def adj(x):
    return x.conj().T


def test_dwell(n,m,c):
    V=haar(n+m)
    A,B=V[:n,:n],V[:n,n:]
    P=solve_discrete_lyapunov(A,B@adj(B))
    assert np.linalg.norm(P-np.eye(n))<1e-10
    port=haar(m)[:,0]
    x=np.zeros(n,complex)
    times=np.zeros(n)
    for j in range(5000):
        x=A@x+B@port*np.sqrt(1-c*c)*c**j
        times+=abs(x)**2
    assert max(times)<=(1+c)/(1-c)
    return times.sum()


vals=[test_dwell(n,m,.97) for n,m in ((2,3),(5,2),(11,3))]
check("multiple input channels, local projection cap",min(vals)>0,vals)
# Scalar cavity amplitudes, arbitrary relative phase. Exact Poisson kernel.
c0=np.sqrt(.98)
c1=np.sqrt(.995)
for phase in (0.,.4,np.pi):
    x=0j
    tot=0
    for t in range(16000):
        x=c1*np.exp(1j*phase)*x+np.sqrt((1-c1*c1)*(1-c0*c0))*c0**t
        tot+=abs(x)**2
    exact=(1-(c0*c1)**2)/abs(1-c0*c1*np.exp(1j*phase))**2
    assert abs(tot-exact)<1.e-9
check("4/(rate+rate) only a small-rate resonant estimate",tot<.01,tot)
# Mean emission time alone gives no uniform spectral peak. Coherent harmonic
# tail scaled by sqrt(log N). At fixed N a sufficiently narrow cavity samples it.
N=300000
j=np.arange(1,N+1,dtype=float)
tail=1/(j*np.sqrt(np.log(N)))
f=np.r_[np.sqrt(1-tail@tail),tail]
tau=1+np.sum(j*tail**2)
c=1-1.e-9
# Poisson kernel integral = sum f_i f_j c^abs(i-j), lower bound for positive f.
lower=c**N*f.sum()**2
check("bounded mean alone not sufficient",lower>4*tau,lower,4*tau)
print(f"{len(checks)}/{len(checks)} checks passed")
