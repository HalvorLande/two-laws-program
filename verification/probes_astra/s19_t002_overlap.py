"""S19 T2. Wilson/overlap on a genuine finite electric ladder in 1D.
Single matter particle with a compensating static charge at site zero.
Conventions follow the Hamiltonian construction in arXiv:2305.18934.
"""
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


from itertools import product
from scipy.linalg import block_diag
X,Y = np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]])
comm = lambda a,b:a@b-b@a


def ring(L, M):
    states = []
    for x in range(L):
        for E in product(range(-M,M+1),repeat=L):
            if np.array_equal(E-np.roll(E,1),np.eye(L)[x]-np.eye(L)[0]):
                states.append((x,E))
    indices = {s:i for i,s in enumerate(states)}
    T = np.zeros((len(states),)*2)
    for j,(x,E) in enumerate(states):
        y = (x-1)%L
        f = np.array(E)
        if f[y]<M:
            f[y]+=1
            T[indices[y,tuple(f)],j] = 1.
    return states,T


def model(T):
    n = len(T)
    D = np.eye(2*n)-block_diag(T,adj(T))
    g0,g5 = (np.kron(a,np.eye(n)) for a in (X,Y))
    H = g0@D
    A = g5@(np.eye(2*n)-D/2)
    assert norm(H-adj(H))+norm(A-adj(A))<1.e-11
    return H,A,adj(D)+D-adj(D)@D


def polar(B):
    a,s,b = np.linalg.svd(B)
    return a@b,min(s)


rows = []
for M in (1,2,3,4):
    L = 4
    states,T = ring(L,M)
    n = len(T)
    h,A,gw = model(T)
    I = np.eye(n)
    V = np.diag([np.dot(v,v)/2 for _,v in states])
    electric = block_diag(V,V)
    bulk = np.tile([max(abs(a) for a in v)<M for _,v in states],2)
    edge = block_diag(I-adj(T)@T,I-T@adj(T))
    defect = comm(h,A)
    assert np.array_equal(edge,gw) and np.allclose(abs(defect),edge)
    assert norm(defect[:,bulk])==0 and np.linalg.matrix_rank(edge)==2
    dyn = norm(comm(electric,A)[:,bulk],2)
    assert dyn>.1
    # Static flat links: every eigenmode is unitary. Test background flux relabeling.
    pos = np.array([s[0] for s in states])
    twist = np.diag(np.tile(np.exp(-2j*pi*pos/L),2))
    assert norm(model(T*np.exp(2j*pi/L))[0]-twist@h@adj(twist))<1.e-12
    # Nonzero shift parameter c in overlap polar B=c I-T. Check full-chain jump.
    c = .5
    U,small = polar(c*I-T)
    hp,ap,gwp = model(-U)
    assert norm(gwp)<1.e-11 and norm(comm(hp,ap))<1.e-11
    # Map from the terminal site of the T-chain back to its start.
    start = np.argmax(np.diag(I-T@adj(T)))
    end = np.argmax(np.diag(I-adj(T)@T))
    jump = abs(U[start,end])
    lower = (1-c*c)*2/pi*np.arctan(c**(-n/2))*(1+c**n/(1-c)**2)**(1-n)
    assert small <= 1.001*c**n and jump>=lower
    rows.append((n,small,jump))
    print(f"M={M} dim={n} static wall={norm(defect,2):.3f} interior electric={dyn:.4g} "
          f"polar gap={small:.3g} jump={jump:.5f}")
check("exact Gauss subspace, one partial-shift chain of length 2ML+1", [r[0] for r in rows]==[9,17,25,33])
check("GW and axial defects at the two endpoints, norm one", norm(edge,2)==1)
check("static one-link axial conservation in the interior, broken by electric dynamics",True)
check("2pi background covariance survives hard truncation",True)
check("polar repair conserves fermion axial charge but jumps across electric chain",True)
check("resolvent lower bound on long jump approaches 1-c²",lower>.749)
# T sum_k depends on decomposition: polar operator norm one at any nonzero gap,
# while spectral locality in link shifts cannot have a uniform exponential rate.
for L in (5,9,13):
    T = np.roll(np.eye(L),1,axis=1)
    H,A,G = model(T)
    assert norm(G)==norm(comm(H,A))==0
    U,gap = polar(.5*np.eye(L)-T)
    assert abs(gap-.5)<1.e-12
check("unitary periodic shift controls in 1D", True)
print(f"{len(checks)}/{len(checks)} checks passed")
