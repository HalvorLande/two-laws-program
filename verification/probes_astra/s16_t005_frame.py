"""S16 T5. Clock instruments, nesting and grouped-spectrum transport. No partner imports."""
import numpy as np
from scipy.special import logsumexp
from scipy.linalg import expm

count = []
def check(name, ok, *data):
    assert ok,(name,data)
    print("PASS",name,*data)
    count.append(True)


def norm(x):
    return np.linalg.norm(x,2)


def adj(x):
    return x.conj().T


def outer(v):
    return np.outer(v,v.conj())


def pin(q,x):
    return q*(x[:,None]==x[None,:])


I = np.eye(2)
X = np.array([[0.,1],[1,0]])
Z = np.diag([1.,-1])
Y = 1j*X@Z
N = 8
k = np.arange(N)
e = np.arange(2)
q = np.add.outer(e,k).ravel()
pi = 2.**(-k)
pi /= pi.sum()
p = np.array([2.,1])/3
tau = np.diag(np.kron(p,pi))
F = np.exp(2j*np.pi*np.outer(k,k)/N)/np.sqrt(N)
hat = lambda a: pin(np.kron(a,np.ones((N,N))),q)
a,b = hat(X),hat(Y)
# Sharp Fourier outcome. Two local instruments have exactly the same effects.
for j in range(N):
    v = F[:,j]
    P = outer(v)
    reset = [np.sqrt(pi[i])*np.outer(np.eye(N)[i],v.conj()) for i in k]
    assert norm(P-sum(adj(r)@r for r in reset))<1e-12
    def read(ops):
        ts = [np.kron(I,r) for r in ops]
        raw = sum(t@tau@adj(t) for t in ts)
        assert abs(np.trace(raw)-1/N)<1e-14
        return pin(raw,q)*N
    rp,rr = read([P]),read(reset)
    assert norm(rr-tau)<1e-14 and norm(rp-np.diag(np.kron(p,np.ones(N)/N)))<1e-14
check("W11 same readout statistics, distinct noncommuting words",
      abs(np.trace(rp@(a@b-b@a)))>.5 and abs(np.trace(rr@(a@b-b@a)))<1e-13)
# Binary effect, not a projector
R = np.diag(np.sqrt(2.**(np.tile(k,2)-(N-1))))
out = R@tau@R
check("binary filter in algebra can warm", norm(out/np.trace(out)-rp)<1e-13)
# u_inv sharpen by independently adjusting the clock phases (no loop on ladder)
g = np.sin(np.pi*(k+1)/(N+1))
v = (g/np.linalg.norm(g))*np.exp(1j*k**2)
C = .98*outer(v)+.02*np.eye(N)/N
m = outer(np.array([1,1j])/np.sqrt(2))
def ent(t):
    w = np.linalg.eigvalsh(t)
    w = w[w>1.e-14]
    return -w@np.log(w)


def err(C):
    return ent(pin(np.kron(m,C),q))-ent(np.diag(C.diagonal()))


old = 2*(1-abs(np.trace(C,offset=1)))
new = 2*(1-np.sum(abs(C.diagonal(1))))
z = new/4
D = np.diag(np.exp(-1j*k**2))
check("phase calibration by energy preserves entropy, sharpens u_inv",
      abs(err(C)-err(D@C@adj(D)))<1e-12 and 0<err(C)<=ent(np.diag([z,1-z])) and
      new<old,old,new,err(C))
# Gaussian tilt using the exact T4 grid
s,c0,S = 40.,6000.,1.e6
c = c0+np.arange(-320,321)
lg = -.5*((c-c0)/s)**2
def f(x):
    r = 2/np.sqrt(3)*np.cos(np.arccos(-x*3*np.sqrt(3)/(2*S))/3)
    return S*(r*r-1)


tilt = lg+f(c)
rate = logsumexp(tilt)-logsumexp(lg+f(c+1))
post = np.exp(tilt-logsumexp(tilt))
check("W11 tilted peak clips on T4 grid", c0-s*s<c[0] and post[0]>.5, c0-s*s,post@c,rate)
diff = np.diff(lg)
rms = np.sqrt(np.exp(lg[:-1]-logsumexp(lg[:-1]))@diff**2)
check("2 dt is leading, not upper or uniform",abs(diff).max()>7/s and rms>1/s,1/s,rms,abs(diff).max())
# Distance: pinching by Q. For offdiagonal Pauli, distance exactly 1 by testing one entry.
Q = np.diag([0.,3.])
check("W12 commutator differs from distance", norm(Q@X-X@Q)==3 and norm(X)==1)
# One clock, nested B in XB. Q includes an entangling charge in the bigger region.
KB = np.diag([0.,1.])
big = np.kron(I,KB)+np.kron(Z,X)
G = np.kron(big,np.eye(N))+np.kron(np.eye(4),np.diag(k))
A = np.kron(I,a)
check("smaller cut dressing fails larger cut", norm(G@A-A@G)>1)
# A separate frame cannot realize the affine relation uniformly in finite dimension.
rng = np.random.default_rng(50016)
def herm(n):
    T = rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    return (T+adj(T))/2


for n in (2,6,16,48):
    K,P = herm(n),herm(n)
    P = P@P
    assert norm(K@P-P@K-2j*np.pi*P)>=2*np.pi*norm(P)-1e-10
    U = expm(1j*.2*K)
    assert norm(U@P@adj(U)-np.exp(.4*np.pi)*P)>=(np.exp(.4*np.pi)-1)*norm(P)-1.e-10
check("finite two-frame global affine lower bound", True)
# Simultaneous transport bound using a Fourier inverse of the block commutator.
labels = np.repeat(np.arange(7),[1,2,2,3,2,2,1])
n = len(labels)
delta = np.subtract.outer(labels,labels)
V = herm(n)
V /= norm(V)
for g in (.05,.3,.49):
    lam,u = np.linalg.eigh(np.diag(labels)+g*V)
    B = adj(u)@V@u
    T = np.divide(B,np.subtract.outer(lam,lam),out=np.zeros_like(B),where=delta!=0)
    R = lam-labels
    expansion = np.zeros_like(B)
    for i in range(90):
        term = np.divide((-np.subtract.outer(R,R))**i,delta.astype(float)**(i+1),
                         out=np.zeros_like(delta,dtype=float),where=delta!=0)*B
        expansion += term
        assert norm(term)<=(np.pi/2)*(2*g)**i+1e-13
    check("group derivative norm",norm(T)<=np.pi/(2*(1-2*g)) and
          norm(expansion-T)<1e-10 and np.max(abs(R))<=g, g,norm(T))
# Fixed bins are unstable under tiny force if levels start exactly at a boundary.
H = np.diag([.5,.5])
eig = np.linalg.eigvalsh(H+1e-10*X)
check("off-grid bin change",len(set(np.floor(eig+.5)))==2)
print(f"{len(count)}/{len(count)} checks passed")
