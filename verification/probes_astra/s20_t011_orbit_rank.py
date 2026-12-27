"""S20 T11. Orbit rank for arbitrary clocks and the exact mixed-input cost."""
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


from scipy.linalg import block_diag

def distance(A,B):
    return abs(np.linalg.eigvalsh(A-B)).sum()/2


def orbit(rho,levels,weights,period):
    dates = np.arange(len(weights))
    z = np.exp(2j*pi*np.outer(dates,levels)/period)
    return rho*((z.T*weights)@z.conj())


rng = np.random.default_rng(20)
for mult in ([2,1],[3,2,1],[1,1,1,1],[2,2,2],[5]):
    L,D = len(mult),sum(mult)
    levels = np.repeat(np.arange(L),mult)
    u = np.eye(D)/D
    B = block_diag(*(np.ones((m,1))/np.sqrt(m) for m in mult))
    P = B@B.T
    v = B@np.ones(L)/np.sqrt(L)
    rho = np.outer(v,v)
    m = rng.random(31)
    R = orbit(rho,levels,m/m.sum(),L)
    check("any positive date weights obey rank and distance floor",
          norm(P@R-R)<1.e-12 and np.linalg.matrix_rank(R,tol=1.e-10)<=L and
          distance(R,u)>=1-L/D-1.e-12)
    even = orbit(rho,levels,np.ones(L)/L,L)
    check("one ray per block attains both sharp floors",
          norm(even-P/L)<1.e-12 and abs(distance(even,u)-(1-L/D))<1.e-12)
    # Stack rectangular identities. Within each block rows are orthogonal.
    W = np.vstack([np.eye(max(mult))[:m] for m in mult])/np.sqrt(D)
    for r in range(1,max(mult)+1):
        A = W[:,:r]@W[:,:r].T
        A /= np.trace(A)
        check("tracial time average iff all rows represented in this construction",
              (norm(orbit(A,levels,np.ones(L)/L,L)-u)<1.e-12)==(r==max(mult)))
# A common clock need not correlate disjoint spectral gaps. Identical
# gaps resonate even when each marginal is exactly tracial.
w = np.ones(7)/7
u = np.eye(4)/4
a = np.ones((4,4))/4
separate_gaps = orbit(a,np.array([0,2,1,3]),w,7)
mirror = orbit(a,np.array([0,-1,1,0]),w,7)
check("common dates, disjoint gaps, exactly product marginals",
      norm(separate_gaps-u)<1.e-12)
check("common dates, mirror pair, invisible to either marginal",
      distance(mirror,u)>.24 and
      all(norm(mirror.reshape(2,2,2,2).trace(axis1=j,axis2=j+2)-np.eye(2)/2)<1.e-12
          for j in (0,1)))
# Degenerate phases on a Bell state. The complete orbit is far from
# tracial, yet every protocol confined to A sees the tracial input.
v = np.array([1,0,0,1])/np.sqrt(2)
R = orbit(np.outer(v,v),np.array([0,0,1,1]),w,7)
check("closed global rank obstruction is invisible on a restricted algebra",
      abs(distance(R,u)-.5)<1.e-12 and
      norm(R.reshape(2,2,2,2).trace(axis1=1,axis2=3)-np.eye(2)/2)<1.e-12)
# Sample aliasing: H eigenvalues 0 and 2*pi become one phase each tick.
v = np.ones(2)/np.sqrt(2)
rho = np.outer(v,v)
check("a discrete clock can merge distinct energies",
      norm(orbit(rho,np.array([0,1]),w,1)-rho)<1.e-12 and
      norm(orbit(rho,np.array([0,1]),w,7)-np.eye(2)/2)<1.e-12)
print(f"{len(checks)}/{len(checks)} checks passed")
