"""Finite bridge stress tests. Dimensionless charges unless scaled. Run with -B -X utf8 -W error."""
import numpy as np
from scipy.linalg import expm
from scipy.optimize import linprog

checks = []
def check(label, ok, *data):
    assert ok, (label, data)
    checks.append(label)
    print("PASS", label, *data)


def entropy(p):
    v = p[p > 1e-14]
    return -v @ np.log(v)


def S(a):
    return entropy(np.linalg.eigvalsh(a))


def outer(v):
    return np.outer(v, np.conj(v))


def unit(v):
    return v / np.linalg.norm(v)


def norm(a):
    return np.linalg.norm(a, 2)


def pin(a, charges):
    return a * np.equal.outer(charges, charges)


n = 12
b = np.log(2.)
k = np.arange(n)
x = np.concatenate([k, k+1])
clock = np.tile(k, 2)
m = x-clock
w = 2**(n-x)
p = w * 2.**clock
p /= p.sum()
g = p.reshape(2, n).sum(0)
leak = p[(x == 0) | (x == n)].sum()
check("W4 uniform clock, integer W, exact slope", np.ptp(g) == 0 and
      np.isclose(leak, 1/n) and leak < b/6 < g[0]+g[-1], leak, b/6, g[0]+g[-1])
X = np.array([[0, 1], [1, 0]])
Z = np.diag([1, -1])
Y = 1j*X@Z


def hat(a):
    return pin(np.kron(a, np.ones((n,n))), x)


a, z = hat(X), hat(Z)
v = np.zeros(2*n, complex)
v[[1,n]] = unit([1,1j])
check("noncommuting word in one shell and endpoint operator defect",
      np.isclose(v.conj()@a@z@v, -1j) and norm(a@a-np.eye(2*n)) == 1
      and np.isclose(1-p@np.diag(a@a), leak))
dp = np.zeros_like(p)
dp[[3, n+3]] = [-1, 1]
K = -np.log(p/w)
Kr = -np.log(p)
check("W5 center term, fixed g comparison", abs(dp@K)<1e-13 and
      np.isclose(dp@Kr, b) and np.isclose(dp@(b*m), b))
# Classical product minimax LP with physical weights. J = longest residue chain length.
for N, d, r, theta in [(13,3,.05,.09), (25,2,.2,.4), (12,1,1/3,.1), (32,3,.4,.02)]:
    J = (N+d-1)//d
    I = np.eye(N)
    U = np.vstack([I[d:]-np.exp(theta)*I[:-d], I[:-d]-np.exp(theta)*I[d:]])
    costs = (1-r)*I[:d].sum(0)+r*I[-d:].sum(0)
    ans = linprog(costs, U, np.zeros(len(U)), [np.ones(N)], [1.])
    # one cheap end alone controls the full chain, or grow from both ends
    bound = max((1-r)/np.exp(theta*np.arange(J)).sum(),
                r/np.exp(theta*np.arange((J+1)//2)).sum())
    check("weighted LP floor", ans.success and ans.fun >= bound-1e-10, ans.fun, bound)

# Entangled mixtures at complete X. Wide, smooth energy readings do not imply a phase.
for N in (8,32,96):
    t = np.arange(1,N)
    q = np.sin(np.pi*t/N)**2 * 2/N
    bell = np.vstack([np.eye(N)[:,1:],1j*np.eye(N)[:,:-1]])/np.sqrt(2)
    joint = (bell*q)@bell.conj().T
    rr = joint.reshape(2,N,2,N)
    rm = np.trace(rr,axis1=1,axis2=3)
    gc = np.diag(np.trace(rr,axis1=0,axis2=2)).real
    err = S(joint)-S(rm)-entropy(gc)
    check("entanglement deficit survives full shells", err <= -b+1e-12 and
          np.isclose(err,entropy(q)-b-entropy(gc)) and abs(joint[1,N])>0, N, err)

# Exchange force splits |01>, |10> into +/- eigenstates for any 0 < h < 1.
V = X
P = (np.eye(2)+Z)/2
plus = (np.eye(2)+X)/2
minus = np.eye(2)-plus
for h in (0.1,1.e-5,1.e-10):
    first = plus@P@plus+minus@P@minus
    time = 1.7
    U = expm(1j*time*h*V)
    check("exact averaging discontinuous, finite time stable", norm(P-first)==.5 and
          norm(U@P@U.conj().T-P)<=2*time*h and norm(first@X-X@first)==0)
for lo,hi in [(3,4),(99,100),(2,8)]:
    u = np.eye(hi,lo)
    defect = np.eye(hi)-u@u.T
    check("unequal fibers, product defect", norm(defect)==1 and
          np.isclose(np.trace(defect)/hi,1-lo/hi),lo,hi)

# Phase POVM readout bound for arbitrary product mixed inputs.
rng = np.random.default_rng(16002)
def mixed(d, rank):
    A = rng.standard_normal((d,rank))+1j*rng.standard_normal((d,rank))
    return A@A.conj().T/np.linalg.norm(A)**2


def test_phase(M, C, e):
    # Canonical covariant phase POVM. Fourier coefficients are sums along diagonals.
    N = len(C)
    dt2 = 2-2*np.trace(C,offset=1).real
    diff = np.subtract.outer(e,e)
    gram = np.array([[np.trace(C,offset=int(d)) for d in row] for row in diff])
    pM = M.diagonal().real
    variance = pM@e**2 - (pM@e)**2
    f = (pM@gram@pM).real
    r = len(set(e))
    delta = min(1-1/r, max(0., variance*dt2))
    bound = entropy(np.array([delta,1-delta]))+delta*np.log(r-1)
    tot = np.add.outer(e,np.arange(N)).ravel()
    E = S(pin(np.kron(M,C),tot))-S(M)-entropy(C.diagonal().real)
    gain = S(gram*M)-S(M)
    assert 1-f <= variance*dt2+1e-10 and -1e-10 <= E <= gain+1e-10 <= bound+2e-10
    return E, gain, bound


e = np.array([0,1,1,3])
M = mixed(4,2)
rows = []
for N in (5,13,32,54):
    fc = unit(np.sin(np.pi*(np.arange(N)+1)/(N+1)))
    for mix in (0.,.001,.04,.75,1.):
        C = (1-mix)*outer(fc)+mix*mixed(N,3)
        rows.append(test_phase(M, C, e))
check("POVM resolution bound, mixed clock and matter", len(rows)==20 and
      min(t[0] for t in rows)>0, rows[-4])
sharp = test_phase(outer(unit(np.ones(3))),np.diag([1.,0.,0.]),np.arange(3))
check("binary entropy cap fails for 3 energies", sharp[0]>b,sharp)
N = 12
s = 20.
c = np.arange(N)-(N-1)/2
g = unit(np.exp(-c*c/(4*s*s)))**2
E = entropy(np.convolve(g,[.5,.5]))-entropy(g)
check("finite truncated Gaussian exceeds continuum estimate", E>.5*np.log1p(.25/s**2), E)
# Grid-controlled tails. Use true F at best full site and true restricted weights.
S0 = 500.
nar = 2*S0/(3*np.sqrt(3))
for top in (50,188,191):
    j = np.arange(top+2)
    rho = 2/np.sqrt(3)*np.cos(np.arccos(-j/nar)/3)
    for center in (0,25,top-1):
        slope = 2*rho[center]/(3*rho[center]**2-1)
        F = S0*(rho*rho-1)+slope*j
        mass = np.exp(F-F.max())
        true = (mass[0]+mass[-1]*np.exp(-slope))/(mass[:-1].sum()+mass[1:].sum()*np.exp(-slope))
        J = np.arange(1,top+1)
        edge = np.array([0,top+1])
        cap = np.exp(-(edge-center)**2/(2*S0))@np.array([1,np.exp(-slope)])
        assert true <= cap/(np.exp(F[J]-F[center]).sum()*(1+np.exp(-slope)))+1e-13
check("outer entropy finite bound near top", True)
# P2-B. Reusing an entangled clock on both wings violates even expectation positivity.
joint = .92*outer(unit(np.array([0,1,1j,0])))+.08*np.eye(4)/4
check("overlapping clock obstruction", 2*(S(joint)-b)<0,2*(S(joint)-b))
# One clock on left A, traveling bit X, right bit B. Total charge blocks.
Q = np.indices((3,2,2)).sum(axis=0).ravel()
sig = pin(mixed(12,12),Q)
def reduce(t,keep):
    d = [3,2,2]
    a = t.reshape(d+d)
    for i in sorted(set(range(3))-set(keep),reverse=True):
        a = np.trace(a,axis1=i,axis2=i+len(d))
        d.pop(i)
    return a.reshape(np.prod(d),-1)


def function(A,f):
    lam,u = np.linalg.eigh(A)
    return (u*f(lam))@u.conj().T


K = lambda indices: -function(reduce(sig,indices),np.log)
O = (np.kron(K([0,1]),np.eye(2))+np.kron(np.eye(3),K([1,2]))
     -np.kron(K([0]),np.eye(4))-np.kron(np.eye(6),K([2])))
mu = np.trace(sig@O).real
R = function(sig,np.sqrt)
T = pin(mixed(12,4),Q)
T -= np.eye(12)*np.trace(T@sig)
T /= norm(T)
slope = np.trace(R@T@R@O).real
check("one clock on left, relative slope", np.linalg.eigvalsh(O).min()>=-1e-12
      and norm(T@sig-sig@T)>1e-4 and abs(slope)<=mu and norm(pin(O,Q)-O)<1e-12, slope,mu)
# Rare bit X, degenerate physical energy. A clock and B spectators.
eps = 1e-10
rare = np.diag([1-eps,eps])
obs = -2*function(rare,np.log)
mu = np.trace(rare@obs)
T = outer(unit(np.array([1,1j])))-rare
check("bounded energy, bounded trace norm, divergent directional slope",
      mu<1e-8 and np.trace(T@obs).real>20 and np.linalg.norm(T,ord='nuc')<=2,mu,np.trace(T@obs))
print(f"{len(checks)}/{len(checks)} checks passed")
