"""S16 T5. Full Fock-space counterexample and a dimension-local bound on cut slopes."""
import numpy as np
from scipy.linalg import expm

rng = np.random.default_rng(16005)
count = []
def check(label, ok, *data):
    assert ok, (label, data)
    count.append(True)
    print("PASS",label,*data)


def op(a):
    return np.linalg.norm(a,2)


def fun(a,f):
    e,v = np.linalg.eigh(a)
    assert min(e)>0
    return (v*f(e))@v.conj().T


def red(s,d):
    a,x,b = d
    z = s.reshape(*d,*d)
    return (np.einsum("ijkpqk->ijpq",z).reshape(a*x,a*x),
            np.einsum("ijkiqr->jkqr",z).reshape(x*b,x*b),
            np.einsum("ijkpjk->ip",z),np.einsum("ijkijr->kr",z))


def cut(s,d,t=0):
    a,x,b = d
    ax,xb,A,B = red(s,d)
    ax = (1-t)*ax+t*np.kron(A,np.eye(x)/x)
    xb = (1-t)*xb+t*np.kron(np.eye(x)/x,B)
    K = lambda r: -fun(r,np.log)
    return (np.kron(K(ax),np.eye(b))+np.kron(np.eye(a),K(xb))-
            np.kron(K(A),np.eye(x*b))-np.kron(np.eye(a*x),K(B)))


def mean(s,o):
    return np.trace(s@o).real


# Open tight-binding chain. Nearest-neighbour hopping, trace over all particle sectors.
N,beta = 5,25.
up = np.array([[0,0],[1,0.]])
hop = np.kron(up,up.T)
H = sum(-.5*np.kron(np.kron(np.eye(2**j),hop+hop.T),np.eye(2**(N-2-j))) for j in range(N-1))
e,V = np.linalg.eigh(H)
p = np.exp(-beta*(e-e.min()))
s = (V*(p/p.sum()))@V.T
d = 4,2,4
O = cut(s,d)
ev,v = np.linalg.eigh(O)
mu = mean(s,O)
weighted = (ev[0]-mu)/(2*np.pi)
check("W10 minimum from all 32 states",ev[0]>0 and weighted < -1.37/(3*beta),
      ev[0],mu,weighted,"vs",-1/(3*beta))
# Independent covariance computation
h = -.5*(np.eye(N,k=1)+np.eye(N,k=-1))
q,u = np.linalg.eigh(h)
c = (u/(1+np.exp(beta*q)))@u.T
def modular(m):
    f,w = np.linalg.eigh(c[:m,:m])
    return np.pad((w*np.log((1-f)/f))@w.T,((0,N-m),(0,N-m)))


o = modular(3)-modular(2)
o += o[::-1,::-1].copy()
gain = np.minimum(np.linalg.eigvalsh(o),0).sum()-mean(c,o)
check("same floor from one-body modes",abs(gain-2*np.pi*weighted)<1e-10, gain)
Y = 1j*(up-up.T)
Z = np.diag([1.,-1])
G = np.kron(np.kron(np.eye(4),Y),np.eye(4))
first = mean(s,1j*(O@G-G@O))
U = expm(1j*.08*G)
r = U@s@U.conj().T
check("X unitary has vanishing slope but nonzero coherent gain",
      abs(first)<1e-12 and op(r@s-s@r)>.01 and mean(r-s,O)>1e-4,mean(r-s,O))
D0 = 1j*1000*np.eye(len(s))
cost = mean(D0@s@D0.conj().T,O)
check("W13 large modular cost, zero signal",np.sqrt(mu/cost)<.002 and
      op(D0@s+s@D0.conj().T)==0, cost)
# Physical energy alone: matter Hamiltonian identically 0, strip with two rare levels.
eps = 1e-10
s2 = np.diag([1-eps,eps])
t = np.array([1,1j])/np.sqrt(2)
D = np.outer(t,t.conj())-s2
O2 = -2*fun(s2,np.log)
B = .5*D@np.linalg.inv(s2)
check("energy of matter alone insufficient",mean(B@s2@B.conj().T,np.zeros((2,2)))==0
      and mean(D,O2)>23 and op(B)>1e9)
# Random full-rank tests. Softening mixes in uniform X with the same wing marginals.
def rand(n,m):
    return rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))


def test(s,d):
    O = cut(s,d)
    mu = mean(s,O)
    x = d[1]
    t = min(.2,max(1e-10,mu*.05))
    L = 2*np.log(x/t)
    M = cut(s,d,t)
    delta = O-M
    err = mean(s,delta@delta)**.5
    cap = np.sqrt(L*(mu-2*np.log1p(-t)))+2*np.sqrt(t/(1-t))
    assert np.linalg.eigvalsh(M)[0]>-1e-9 and op(M)<=L+1e-8
    assert err<=2*np.sqrt(t/(1-t))+2e-9
    assert mean(s,M)<=mu-2*np.log1p(-t)+1e-9
    assert np.sqrt(mean(s,O@O))<=cap+1e-8
    # Optimize over all contractions by trace duality.
    q = np.linalg.norm(s@O,ord='nuc')
    assert q<=cap+1e-9
    R = rand(len(s),len(s))
    R -= np.trace(R@s)*np.eye(len(s))
    R /= op(R)
    D = R@s+s@R.conj().T
    assert abs(mean(D,O))<=2*cap+1e-9
    return float(mu),float(q),float(cap)


rows = []
for d in ((2,2,3),(2,3,3),(5,2,2)):
    n = int(np.prod(d))
    for i in range(20):
        V = rand(n,1+i%n)
        s = V@V.conj().T
        s /= np.trace(s)
        noise = 10.**(-1-i%8)
        rows.append(test((1-noise)*s+noise*np.eye(n)/n,d))
check("softened operator bound and contraction dual, 60 coherent models",len(rows)==60)
# A=2 X=2 B=2; product spectators, nearly pure rotated strip qubit.
rows = []
for eps in (1e-3,1e-6,1e-9):
    U = expm(1j*.68*Z)@expm(1j*.36*Y)
    s = np.kron(np.eye(2)/2,np.kron(U@np.diag([1-eps,eps])@U.conj().T,np.eye(2)/2))
    rows.append(test(s,(2,2,2)))
check("rare coherent slopes vanish at fixed strip dimension",rows[-1][2]<.003,rows)
print(f"{len(count)}/{len(count)} checks passed")
