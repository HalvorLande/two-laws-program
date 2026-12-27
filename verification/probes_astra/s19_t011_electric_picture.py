"""S19 T11. D7 on moving electric links, and two numerical constants."""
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


from scipy.optimize import brentq

for L in (2,5,16):
    A = np.tril(np.ones((L,L)))@(np.eye(L)-np.ones((L,L))/L)
    a = norm(A,2)
    check("prefix constant exceeds L/pi but is below L",
          L/pi<a<L and abs(a-1/(2*np.sin(pi/(2*L))))<1.e-12)
y = brentq(lambda x: np.exp(x)-1-2*x,.01,2)
K = 2*(-np.expm1(-y))/np.sqrt(y)
print("Gaussian K for sigma=.5",K)
check("K lies below 1.277",1.276<K<1.277)

# The ground space carries one mobile charge and a static compensator
# at 0. Ring of N wall sites, each with a separate pendant bulk site.
# Variables are ordered as ring links followed by cut links, oriented out.
N = 7
p = 2*pi/N
edges = [(x,(x+1)%N) for x in range(N)]+[(x,N+x) for x in range(N)]
Q = np.eye(2*N,dtype=int)
B = np.column_stack([Q[a]-Q[b] for a,b in edges])
for M in (1,3,8):
    states = []
    for x,q in enumerate(Q-Q[0]):
        cut = -q[N:]
        for w in range(-M,M+1):
            E = np.r_[w+np.cumsum(q[:N]-cut),cut]
            if max(abs(E))<=M:
                states.append((x,tuple(E)))
    index = {s:i for i,s in enumerate(states)}
    x = np.array([s[0] for s in states])
    E = np.array([s[1] for s in states])
    check("exact Gauss, wall flux equals wall charge",
          np.array_equal(E@B.T,Q[x]-Q[0]) and
          np.array_equal(E[:,N:].sum(1),(x<N).astype(int)-1))
    hop,across = np.zeros((2,len(x),len(x)),complex)
    for j,(a,b) in enumerate(edges):
        T = hop if j<N else across
        for i in np.flatnonzero(x==b):
            e = E[i].copy()
            e[j] += 1
            if e[j]<=M:
                T[index[a,tuple(e)],i] = -1 if j<N else -.6
    # The interaction picture multiplies each raising matrix element by
    # the same local phase function of the source link, independent of M.
    V = .85*(E*E).sum(1)
    phase = np.exp(.38j*V)
    T = hop+across
    W = phase[:,None]*T*phase.conj()
    i,j = np.nonzero(T)
    field = (E[j]*(E[i]-E[j])).sum(1)
    check("one-link phase and unchanged singular values",
          np.allclose(W[i,j],T[i,j]*np.exp(.38j*.85*(2*field+1))) and
          abs(norm(W,2)-norm(T,2))<1e-10)
    H = np.diag(V)+T+adj(T)
    e,u = np.linalg.eigh(H)
    g = u[:,0]
    gap = e-e[0]
    kin = lambda t:-2*np.vdot(g,t@g).real/N
    ell,C = kin(across),kin(hop)
    D = []
    err = []
    for q in p*np.arange(N):
        rho = (x<N)*np.exp(1j*q*x)-1
        a,b = [abs(adj(u)@(g*r))**2 for r in (rho,rho.conj())]
        total = (a+b)@gap/N
        err.append(abs(total-ell-2*(1-np.cos(q))*C))
        D.append((a-b)@np.exp(-(gap/.5)**2)/N)
        assert abs(D[-1])<=1.277*total+1.e-12
    check("all Fourier signs obey the cut sum rule",
          max(err)<1e-11 and ell>0 and C>0)
    print(f"M={M}, dim={len(e)}, max V={max(V):.2f}, leak/site={ell:.9f}")
    # For one bare ladder, norm continuity is not uniform in the cut.
    dt = pi/(.85*(2*M-1))
    check("small-time orbit can differ by two at the last bond",
          abs(np.exp(1j*dt*.85*(2*M-1))-1)>1.9999)
print(f"{len(checks)}/{len(checks)} checks passed")
