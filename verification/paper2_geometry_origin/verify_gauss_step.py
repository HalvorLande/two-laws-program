"""Exact incidence, compact U(1) rotor matter, source and mode controls."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
import numpy as np


def lattice(d,L):
    sites = list(product(range(L),repeat=d))
    index = {s:i for i,s in enumerate(sites)}
    def shift(v,i):
        s = list(sites[v])
        s[i] = (s[i]+1)%L
        return index[tuple(s)]
    n = len(sites)
    D = np.zeros((n,d*n),dtype=object)
    C = np.zeros((n*d*(d-1)//2,n*d),dtype=object)
    r = 0
    for v in range(n):
        for i in range(d):
            D[v,d*v+i] = 1
            D[shift(v,i),d*v+i] = -1
        for i,j in combinations(range(d),2):
            C[r,d*v+i] = C[r,d*shift(v,i)+j] = 1
            C[r,d*shift(v,j)+i] = C[r,d*v+j] = -1
            r += 1
    assert not (D@C.T).any()
    assert (C.T@C+D.T@D == np.kron(D@D.T,np.eye(d,dtype=object))).all()
    return sites,D,C


class Incidence:
    """Sparse signed matvec preserves Python integers and Fractions."""
    def __init__(self,M):
        self.M = M
        self.shape = M.shape
        self.i,self.j = np.nonzero(M)
        self.s = M[self.i,self.j]
        assert all(a in (-1,1) for a in self.s)

    def __matmul__(self,v):
        out = np.zeros(self.shape[0],dtype=object)
        np.add.at(out,self.i,self.s*v[self.j])
        return out

    def __getitem__(self,k):
        return self.M[k]


def sparse(M):
    a,b = Incidence(M),Incidence(M.T)
    a.T,b.T = b,a
    return a


def exact(v,w):
    assert (v==w).all()


def sine(a):
    # Coordinates are integer quarter turns. This is exact sin(pi*a/2).
    return np.array([(0,1,0,-1)[x%4] for x in a],dtype=object)


def compact(D,C):
    # h = pi/2, h*beta = h*kappa = 1, unit electric and rotor inertias.
    # This closed subgrid is a stress test, not a linear stability choice.
    n,m = D.shape
    rng = Random(632+n+m)
    def rnd(k):
        return np.array([rng.randrange(-3,4) for _ in range(k)],dtype=object)
    A,E,theta = rnd(m),rnd(m),rnd(n)
    rho = D@E
    def kick(a,e,b,p,chi):
        j = sine(a+D.T@b)
        e1 = e-C.T@sine(C@a)-j
        p1 = p-D@j
        return (a+e1+D.T@chi)%4,e1,(b+p1-chi)%4,p1
    zero = rnd(n)*0
    chi = rnd(n)
    active = 0
    for _ in range(48):
        nxt = rnd(n)
        out = kick(A,E,theta,rho,zero)
        alt = kick((A+D.T@chi)%4,E,(theta-chi)%4,rho,nxt-chi)
        a,e,b,p = out
        for x,y in zip(alt,((a+D.T@nxt)%4,e,(b-nxt)%4,p)):
            exact(x,y)
        exact(D@e,p)
        assert sum(p)==0
        active += int((p!=rho).any())
        # Undo the drift, then undo the kick with recomputed angles.
        x,y = (a-e)%4,(b-p)%4
        exact(x,A%4)
        exact(y,theta%4)
        j = sine(x+D.T@y)
        exact(e+C.T@sine(C@x)+j,E)
        exact(p+D@j,rho)
        A,E,theta,rho,chi = a,e,b,p,nxt
    assert active>0
    print('Compact rotor: 48 equivariant, invertible steps, charge changes on',active)


def sources(D,C):
    n,m = D.shape
    rng = Random(2026+n)
    def rnd(k):
        return np.array([F(rng.randrange(-3,4),7) for _ in range(k)],dtype=object)
    A,E = rnd(m),rnd(m)
    rho = D@E
    h = F(1,4)
    for _ in range(12):
        J = rnd(m)
        e = E-h*(C.T@(C@A)+J)
        r = rho-h*(D@J)
        exact(D@e,r)
        # Add one unit of edge current, or spoil a single-site balance.
        residual = D@e-r
        wrong = np.eye(n,dtype=object)
        assert all((residual-v).any() for v in wrong)
        for j in range(m):
            exact(D@(e-h*np.eye(1,m,j,dtype=object)[0]),r-h*D[:,j])
        E,rho,A = e,r,A+h*e
    # Invariant Hamiltonian, no imposed Gauss sector: bad initial value persists.
    E = D[0,:].copy()
    bad = D@E
    assert bad.any()
    for _ in range(8):
        E = E-h*(C.T@(C@A))
        A = A+h*E
        exact(D@E,bad)
    print('Lifted sources: 12 exact steps and persistent nonzero Gauss sector.')


def modes(sites,D,C,d):
    n,m = D.shape
    v = np.array([(-1)**s[0] for s in sites],dtype=object)
    h = F(1,4)
    z = np.zeros(m,dtype=object)
    A = D.T@v
    exact(C@A,C@z)
    exact(D@A,4*v)
    # Pure gauge, same E and rho. A bare mass produces opposite verdicts.
    E = z-h*(C.T@(C@A)+A)
    exact(D@E,-4*h*v)
    assert (D@E).any()
    # On this k=(pi,0,...) mode, d-1 independent transverse patterns.
    for a in range(d):
        X = z.copy()
        X[a::d] = v
        lam = 0 if a==0 else 4
        exact(C.T@(C@X),lam*X)
        assert bool((D@X).any())==(a==0)
        for mass in (0,1):
            # full vector updates vs scalar oscillator. m^2 in {0,1}.
            q,p = F(1),F(0)
            A,E = X.copy(),z.copy()
            for _ in range(12):
                E = E-h*(C.T@(C@A)+mass*A)
                A = A+h*E
                p -= h*(lam+mass)*q
                q += h*p
                exact(A,q*X)
                exact(E,p*X)
    # A gauge-invariant rotor potential can also carry a longitudinal mode.
    # Linearized physical link B=A+D^T theta with unit kappa and inertia.
    B = D.T@v
    e = -h*B
    r = -h*(D@B)
    exact(D@e,r)
    exact(B+h*(e+D.T@r),(1-5*h*h)*B)
    print('k=(pi,0,...):',d-1,'transverse. Bare mass and covariant rotor controls passed.')


if __name__ == '__main__':
    for d in (2,3):
        sites,D,C = lattice(d,4)
        print('d =',d,'vertices / links / faces:',len(sites),D.shape[1],len(C))
        D,C = sparse(D),sparse(C)
        compact(D,C)
        sources(D,C)
        modes(sites,D,C,d)
