"""S18 T11. Exact continuum Hardy creator frontier and finite bandwidth comparison.
The finite model retains n Fourier modes. It is not the two-Fermi-point hopping ring.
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


from scipy.linalg import toeplitz
from scipy.optimize import brentq


def frontier(h, lam):
    r = lam/(1+lam)
    G = r**h/lam
    return G, h*G/(1+lam), r**h*(1-h+h*r)


def finite_moments(h, n, lam):
    lag = np.arange(n)
    A = toeplitz(h*np.sinc(h*lag))
    k = np.eye(n)[0]
    v = np.linalg.solve(A+lam*np.eye(n),k)
    return v[0], v@A@v, lam**2*(v@v)


worst = 0
for h in (.07,.25,.5,.85):
    for lam in (.015,.15,1.5):
        G, M2, e2 = frontier(h,lam)
        assert abs(lam*(G-M2)-e2)<1e-12
        vals = np.array([finite_moments(h,n,lam) for n in (8,32,128,512)])
        assert np.all(np.diff(vals[:,0])>=-1e-12) and vals[-1,0] <= G+1e-12
        assert max(abs(vals[:,2]-lam*(vals[:,0]-vals[:,1])))<1e-11
        worst=max(worst,max(abs(vals[-1]/np.array([G,M2,e2])-1)))
check("penalty optimum and variational monotonicity of finite sections",True)
check(f"512-mode moments vs analytic continuum frontier, max relative deviation {worst:.5f}",worst<.06)
for h in (.045,.1,.23):
    def err(M):
        z = brentq(lambda z: np.log(h)+(h-1)*z-(h+1)*np.log1p(np.exp(z))-2*np.log(M),-100,10)
        return np.sqrt(frontier(h,np.exp(z))[2])
    exponent = np.log(err(1e5)/err(1e8))/np.log(1e3)
    assert abs(exponent-h/(1-h))<1e-9
check("exact asymptotic amplitude exponent h/(1-h) for the indicated kernel",True)
# Real-space finite circle of L sites, normalized plane-wave target mode 0.
# Compare penalized minimum via the Gram matrix with the analytic finite section.
for n in (4,12,32):
    for L in (128,512,2048):
        j = np.arange(-L//8,L//8)+.5
        A = np.exp(-2j*pi*np.outer(np.arange(n),j)/L)/np.sqrt(L)
        k = np.eye(n)[0]
        lam = .2
        T = A@adj(A)
        exact = toeplitz(.25*np.sinc(.25*np.arange(n)))
        g = np.linalg.solve(T+lam*np.eye(n),k)
        f = adj(A)@g
        assert norm(A@f-k+lam*g)<1e-11 and norm(f)>0
        G0 = finite_moments(.25,n,lam)[0]
        assert abs(g[0]-G0)<=norm(T-exact,2)/lam**2+1e-12
        assert norm(T-exact,2) <= n*.25*(2*pi*(n-1))**2/(24*L**2)
check("finite lattice arc midpoint error and resolvent comparison",True)
# Uniform half-price is not sufficient for remote target at fixed h.
h, lam = .125,.01
G,M2,e2 = frontier(h,lam)
lower = lam*(finite_moments(h,128,lam)[0]-M2)
check("positive finite-band error squared lower bound at continuum budget",
      0<lower<=e2 and lower>.95*e2)
print(f"{len(checks)}/{len(checks)} checks passed")
