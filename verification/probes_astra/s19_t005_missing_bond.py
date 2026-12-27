"""S19 T5. Full versus rest electric energies on a periodic graph."""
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


from scipy.optimize import linprog
import scipy.sparse as sp


def dipole(shape):
    b = np.zeros(shape)
    b.flat[0] = 1
    b[1] -= (np.indices(shape[1:]).sum(axis=0) == 0)
    lap = sum(4*np.sin(pi*k/L)**2 for k,L in zip(np.ogrid[tuple(slice(L) for L in shape)],shape))
    lap.flat[0] = 1
    u = np.fft.ifftn(np.fft.fftn(b)/lap).real
    D = np.array([np.roll(u,-1,axis=j)-u for j in range(len(shape))])
    D.flat[0] += 1
    return u, D


for shape in ((5,4),(6,9),(7,3,5),(8,6,4),(11,7,4,3)):
    L = shape[0]
    u, D = dipole(shape)
    div = sum(v - np.roll(v,1,axis=j) for j,v in enumerate(D))
    check(f"{shape} closed, median zero, exact sawtooth sum",
          norm(div)<1e-12 and abs(np.median(u))<1e-12 and
          abs(abs(u).sum()-(L*L-L%2)/(4*L))<1e-12)

for d,L in ((2,64),(3,32)):
    u,D = dipole((L,)*d)
    Q = 1
    r = 1-D.flat[0]
    penalty = abs(D.ravel()[1:]).sum()/2
    lower = (Q*L/4-penalty)/r
    print(f"{d}D L={L} rest m >= {lower:.4f}, full mean <= {Q*L/4+penalty+D.flat[0]/2:.4f}")
    check("rest lower bound exceeds L/4 even with rounding",
          lower>L/4 and abs(r-(1-L**(-d))/d)<1e-12)


# Independent exact certificate. Split the cost into unit arcs, then verify
# primal and dual in integers for ALL levels, including omitted arcs.
L = 12
x = np.arange(L*L).reshape(L,L)
I = sp.eye(L*L,format="csr")
B = sp.hstack([I-I[np.roll(x,1,axis=j).ravel(),:] for j in (0,1)],format="csr")
q = np.where(((np.indices(x.shape)[0]-1)%L) >= L//2,1,-1).ravel()
u,D = dipole(x.shape)
check("half-room source maximises electrostatic projection", abs(q@u.ravel()-L/4)<1e-12)
T = L
A = sp.hstack([B,-B]*T,format="csr")
c = np.repeat(2*np.arange(T)+1,2*B.shape[1])
c[::B.shape[1]] = 0
res = linprog(c,A_eq=A,b_eq=q,bounds=(0,1),method="highs")
assert res.success
e = np.rint(res.x.reshape(T,2,-1)).astype(int).sum(axis=0)
e = e[0]-e[1]
p = np.rint(res.eqlin.marginals).astype(int)
s = B.T@p
check("integer primal feasible for Gauss", np.array_equal(B@e,q))
check("dual certificate for unrestricted optimum",
      s[0]==0 and np.all(abs(s[1:]-2*e[1:])<=1))
# Bond 0 free. For every dual-optimal p all minimizers minimize E^2-s E
# on each other bond. Bound the free flux by Gauss at the source.
lo,hi = (s-1+1)//2,(s+1)//2
row = B.toarray()[0].astype(int)
row[0] = 0
m_min = int(q[0] - np.maximum(row*lo,row*hi).sum())
print(f"L={L}, full continuous {L/4}, rest integer {e[0]}, certified min >= {m_min}")
check("no optimum near the claimed full value", m_min>L/4)
print(f"{len(checks)}/{len(checks)} checks passed")
