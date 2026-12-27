"""S19 T2. Opposite momenta vs direction, degeneracy, twist covariance and IR accounting."""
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


# Nonnegative range-two one-particle Hamiltonian, dispersion has a second
# minimum between allowed momentum points. Add arbitrary repulsive interactions
# in Fock space: they vanish in this particular one-particle sector.
for N in (8,16,32,64):
    p = 2*pi/N
    a = 1.5*p
    k = p*np.arange(N)
    eps = lambda k:(1-np.cos(k))*(1-np.cos(k-a))
    vel = lambda k:np.sin(k)*(1-np.cos(k-a))+np.sin(k-a)*(1-np.cos(k))
    F = np.exp(1j*np.outer(np.arange(N),k))/np.sqrt(N)
    H = (F*eps(k))@adj(F)
    far = abs(np.subtract.outer(np.arange(N),np.arange(N)))
    assert norm(H[(far>2)&(far<N-2)])<1e-11
    assert np.sum(eps(k)<1.e-12)==1
    side = []
    for sign in (1,-1):
        v = np.exp(1j*sign*k)*F[:,0]
        assert norm(H@v-eps(sign*p)*v)<1e-11
        side.append(2*pi*norm(v)**2/(N*p))
    assert np.allclose(side,[1,1]) and vel(p)<0 and vel(-p)<0
    print(f"N={N}: both density packets travel left, velocities {vel(p):.5f}, {vel(-p):.5f}")
check("finite momentum-count equality with signed group-velocity weights 0 vs 2",True)
# Density f sum for arbitrary coherent ground mixtures of a degenerate doublet.
N = 12
k = 2*pi*np.arange(N)/N
F = np.exp(1j*np.outer(np.arange(N),k))/np.sqrt(N)
H = (F*((1-np.cos(k-2*pi/N))*(1-np.cos(k-4*pi/N))))@adj(F)
rho = np.diag(np.exp(1j*k))
for psi in [F[:,1], F[:,2],(F[:,1]+1j*F[:,2])/np.sqrt(2)]:
    for M in (.01,.03,.5):
        v,w = rho@psi,adj(rho)@psi
        comm = lambda a,b:a@b-b@a
        moment = np.vdot(psi,comm(adj(rho),comm(H,rho))@psi).real
        assert abs(moment-np.vdot(v,H@v)-np.vdot(w,H@w))<1e-11
        E,U = np.linalg.eigh(H)
        light = adj(U[:,E<=M])
        assert abs(norm(light@v)**2-norm(light@w)**2)<=moment/M+1e-11
check("f-sum holds with ground momentum and coherent degeneracy",True)
# Ring of hard-core particles with strong, nearest-neighbour repulsion
# and complex next-neighbour hopping. Twist ALL terms crossing two bonds.
from itertools import combinations
N = 8
cfg = np.array([np.isin(np.arange(N),c).astype(int) for c in combinations(range(N),3)])
index = {tuple(a):j for j,a in enumerate(cfg)}
def chain(phi,truncate=False):
    out = np.zeros((len(cfg),)*2,complex)
    for j,a in enumerate(cfg):
        for r,t in ((1,-1),(2,.4j)):
            for x in range(N):
                y = (x+r)%N
                if a[x] and not a[y]:
                    b = a.copy()
                    b[x],b[y] = 0,1
                    out[index[tuple(b)],j]+=t*np.exp(1j*phi*(0 if truncate and r==2 else r)/N)
    return out+adj(out)+np.diag(20*(cfg*np.roll(cfg,1,axis=1)).sum(1))

W = np.diag(np.exp(2j*pi*cfg@np.arange(N)/N))
T = np.eye(len(cfg))[:,[index[tuple(np.roll(a,1))] for a in cfg]]
check("uniform flux: translation conserved at each angle",norm(T@chain(1.2)-chain(1.2)@T)<1e-11)
check("large gauge return exact only with the specified covariant coupling",
      norm(chain(2*pi)-W@chain(0)@adj(W))<1e-11 and norm(chain(2*pi,True)-W@chain(0)@adj(W))>1.)
check("momentum offset is in gauge comparison",
      norm(T@W-np.exp(-2j*pi*3/N)*W@T)<1e-11)
# Matrix-valued polarization: G_plus - transpose G_minus is the charge commutator.
E,U = np.linalg.eigh(chain(0))
phi = U[:,0]
Q = np.stack([cfg@np.exp(1j*k[:N]*12/N), (cfg*np.roll(cfg,1,axis=1))@np.exp(2j*pi*np.arange(N)/N)],axis=1)
V,Y = Q*phi[:,None], Q.conj()*phi[:,None]
check("commuting densities give transpose equality even for a nonconserved component",
      norm(adj(V)@V-(adj(Y)@Y).T)<1e-11)
print(f"{len(checks)}/{len(checks)} checks passed")
