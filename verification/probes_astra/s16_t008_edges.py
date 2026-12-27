"""Two cuts with a noncommuting integer-count example. Exact arithmetic on the count identities."""
from fractions import Fraction as F

import numpy as np

checks = []
def check(label,ok,*data):
    assert ok,(label,data)
    checks.append(label)
    print("PASS",label,*data)


def norm(x):
    return np.linalg.norm(x,2)


def entropy(p):
    return -p@np.log(p)


# K1 eigenvectors in computational order 00,01,10,11. Column b gives B=0 probabilities.
n,m = 4,3
levels = np.array([0,2,1,3])
P = [F(5,7),F(0),F(1),F(2,7)]
U = np.eye(4)
U[np.ix_([0,3],[0,3])] = np.array([[np.sqrt(5),-np.sqrt(2)],[np.sqrt(2),np.sqrt(5)]])/np.sqrt(7)
K = (U*levels)@U.T
B = np.diag([0.,1.])
lift = lambda x:np.kron(np.eye(2),x)
K2 = lift(B)
check("genuinely noncommuting cuts",norm(K@K2-K2@K)>1.)
j2 = np.add.outer(np.arange(2),np.arange(m)).ravel()
y = 1
lab = np.add.outer(levels,y*np.arange(m)).ravel()
j1 = np.add.outer(lab,np.arange(n)).ravel()
basis = np.kron(U,np.eye(m))
# Theta in early energy coordinates. In the early algebra each shell is a compression.
def theta(x):
    a = basis.T@lift(x)@basis
    return np.kron(a,np.ones((n,n)))*np.equal.outer(j1,j1)


def trX(x):
    return np.einsum('ijik->jk',x.reshape(2,2*m,2,2*m))


def pull(p):
    out = trX((basis*p.reshape(-1,n).sum(1))@basis.T)
    return out*np.equal.outer(j2,j2)


def totals(y,curved):
    top = 3+y*(m-1)+n-1
    def W(j):
        return 2**(top-j)*(1+top-j if curved else 1)
    return [sum((p if b==0 else 1-p)*W(int(e)+y*c+r)
                for e,p in zip(levels,P) for r in range(n)) for b in range(2) for c in range(m)]


# Exponential edge. The later weight is 10 * (2^n-1) * 2^(m-1-j2).
W1 = 2**(max(j1)-j1)
W2 = np.array([10*(2**n-1)*2**(m-1)/2**int(j) for j in j2],dtype=int)
assert all(a==b for a,b in zip(totals(1,False),W2))
check("same D and trace pushed exactly, integer weights",W1.sum()==W2.sum() and
      norm(pull(W1)-np.diag(W2))<1e-10, W1.sum(),W2.tolist())
for y,curved in [(0,False),(2,False),(1,True)]:
    v = totals(y,curved)
    # Two vectors with same J2 must receive same weight. TV lower bound on any such fit.
    gap = abs(v[1]-v[m])/(2*sum(v))
    check("incompatible counts at J2=1",gap>0, y,curved, str(gap))
X = np.zeros((2*m,2*m),complex)
X[1,m]=X[m,1]=1
Z = np.diag([1.]*m+[-1.]*m)
A,C = theta(X),theta(Z)
defect = theta(X@X)-A@A
check("UCP with product defect", np.linalg.eigvalsh(defect).min()>-1e-12 and
      norm(defect)>.1 and norm(A@C-C@A)>.5, norm(defect))
v = np.zeros(len(j1),complex)
i,j = np.unravel_index(np.argmax(abs(A@C-C@A)),A.shape)
v[[i,j]]=[1,1j]
check("coherent same-sector word",j1[i]==j1[j] and abs(v.conj()@(A@C-C@A)@v)>.1)
# Extreme case N1=1, X spectator, K1=K2, y=0: cross-energy terms are erased.
check("loss of injection at short range", norm(X*np.equal.outer(np.repeat([0,1],m),np.repeat([0,1],m)))==0)
p = np.array([8.,2.,4.,1.])/15
g1,g2 = np.array([.1,.2,.3,.4]),np.array([.4,.2,.4])
ref = np.kron(np.kron(p,g2),g1)
later = np.kron([2/3,1/3],g2)
assert norm(pull(ref)-np.diag(later))<1e-12
# Fix clock marginals and B; perturb only K1 probabilities.
dp = np.array([1.,-2/7,-5/7,0.])
t = 1.e-4
r = np.kron(np.kron(p+t*dp,g2),g1)
assert norm(pull(r)-pull(ref))<1e-12 and abs(r.sum()-1)<1e-14
drop = r@np.log(r/ref)
def deltaS(w):
    return entropy(r)-entropy(ref)+(r-ref)@np.log(w)


curved = W1*(1+max(j1)-j1)
check("W17 ordinary DPI, flat generalized identity and curved reversal",
      drop>0 and abs(deltaS(W1)+drop)<1e-12 and deltaS(curved)>0,drop,deltaS(curved))
# Independent stationary construction. Pullback of tilt on C1 alone gives later trace.
tilt = W1*2.**np.tile(np.arange(n),len(lab))
check("tilting only clock 1 gives later trace",norm(pull(tilt/tilt.sum())-np.diag(W2/W2.sum()))<1e-12)
# Clear uniform clock: trace norm loss on coherent unit gap equals one minus overlap.
N = 40
s2 = (N*N-1)/12
pa = np.ones(N)/np.sqrt(N)
err = 1-pa[1:]@pa[:-1]
check("W18 uniform clock violates spread-only cap",err>1/(8*s2),err,1/(8*s2))
# Symmetric phase kernel, exact second moment via Fourier coefficients.
for pa in (pa,np.sqrt(2/(N+1))*np.sin(np.pi*(np.arange(N)+1)/(N+1))):
    overlap = np.correlate(pa,pa,"full")[N-1:]
    h = np.arange(1,N)
    second = np.pi**2/3 + 4*(overlap[1:]@((-1.)**h/h**2))
    check("actual phase moment bound",1-overlap[1]<=second/2,second)
print(f"{len(checks)}/{len(checks)} checks passed")
