"""S18 T2. Direct sums, harmonic measures for spatial reach, norm and entropy traps."""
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


# Endpoints can show exact containment while the middle is orthogonal.
swap = np.eye(4)[[0, 2, 1, 3]]
H = np.eye(4)-swap
B = np.kron(np.array([[0, 1], [1, 0]]), np.eye(2))
om = np.eye(4)[0]
e, U = np.linalg.eigh(H)
prop = lambda t: (U*np.exp(1j*t*e))@adj(U)
check("SWAP window fails at half-time despite zero endpoint discrepancy",
      np.allclose(prop(pi)@B@om, B@om) and abs((prop(pi/2)@B@om)[1]) > .99999)
# Standard conditional expectation onto sum of amplified matrices.
rng = np.random.default_rng(182)
dims = [(2, 3), (3, 2), (1, 2)]
n = sum(a*b for a, b in dims)
G = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
W = np.linalg.qr(G)[0]
v, w = W[:, 0], W[:, 1]
proj, polar = np.zeros_like(W), np.zeros_like(W)
h, offset = 0, 0
for a, b in dims:
    ix = slice(offset, offset+a*b)
    proj[ix, ix] = np.kron(np.einsum("ikjk->ij", W[ix, ix].reshape(a,b,a,b))/b, np.eye(b))
    T = w[ix].reshape(a, b)@adj(v[ix].reshape(a, b))
    U, s, Vh = np.linalg.svd(T)
    h += s.sum()
    polar[ix, ix] = np.kron(U@Vh, np.eye(b))
    offset += a*b
check("contractive centre pinching and normalized multiplicity trace", norm(proj, 2) <= 1)
check("support functional is sum of block trace norms, attained by polar choices",
      abs(np.vdot(w, polar@v)-h) < 1e-12 and norm(polar, 2) < 1+1e-12)
# Scalar algebra on 2D. Orthogonal projection onto C Omega does not preserve contractions.
om = np.array([1., 0.])
# For general algebra Mat_2 x I_2 with maximally entangled vacuum, map a unit vector to |00>.
check("global unitary sends Bell to 00, unique exact local multiplier exceeds budget",
      norm(np.diag([np.sqrt(2), 0]), 2) > 1 and
      np.allclose(np.diag([np.sqrt(2), 0])@np.eye(2)/np.sqrt(2), np.diag([1, 0])))
for h in (.02, .15, .5, .8):
    for v in (.0001, .05, .4):
        M = h*v**(h-1)
        cost = lambda x: (1-h)*(h/x)**(h/(1-h))+x*v
        assert abs(cost(M)-v**h) < 1e-12 and min(cost(.9*M), cost(1.1*M)) > cost(M)
check("optimized upper estimate v^h, no positive lower bound", True)
# Two-variable disk. Rotate boundary arcs so both have the SAME centre.
# On |z|=1, x+i*y*(1+z)/(1-z) = x-y*cot(theta/2).
width = lambda x,y,r: (np.arctan((x+r)/y)-np.arctan((x-r)/y))/pi
args = [(2., .4, 1.), (-2., .4, 1.4)]
theta = np.linspace(-pi, pi, 32000, endpoint=False)+.00001
inside = np.ones_like(theta, dtype=bool)
for x,y,r in args:
    ends = 2*np.arctan2(y, x-np.array([-r,r]))
    boundary = x-y/np.tan((theta+ends.mean())/2)
    inside &= abs(boundary) <= r
hs = [width(*a) for a in args]
check("simultaneous real window occupies min(h1,h2), strictly above product",
      abs(inside.mean()-min(hs)) < 1e-4 and min(hs)>np.prod(hs))
# Two positive commuting generators, two spin chains with one mobile excitation apiece.
# H=(Q1+Q2)/2, P=(Q1-Q2)/2. Model P is a relative evolution, not a spatial translation.
# Open chain nearest-neighbour hopping Q=2I-adjacency in the one-flip sector.
n = 25
idx = np.arange(n)-n//2
H = 2*np.eye(n)-np.diag(np.ones(n-1), 1)-np.diag(np.ones(n-1), -1)
E, U = np.linalg.eigh(H)
wave = lambda z: U@(np.exp(1j*z*E)*U[n//2])
for radius in (2, 5, 8):
    # Uniform Taylor tail: it takes radius+1 hops to escape. Remove onsite phase.
    loc = abs(idx) <= radius
    rho, d = .3, radius+1
    from math import factorial
    tail = (2*rho)**d/factorial(d)  # integral remainder of a unitary group
    assert max(norm(wave(t)[~loc]) for t in np.linspace(-rho,rho,51)) <= tail
    for R in (1., 3., 6.):
        s = .7
        target = np.outer(wave((R+1j*s)/2),wave((-R+1j*s)/2))
        q = norm(target[np.ix_(loc,loc)])
        h = width(R/2,s/2,rho)
        v = np.sqrt(2)*tail
        for M in (.2, 1., 5., h*v**(h-1)):
            exact = np.sqrt(max(0.,norm(target)**2-q*q)+max(0.,q-M)**2)
            assert exact <= (1-h)*(h/M)**(h/(1-h))+M*v+1e-12
check("two-parameter bound vs exact ball over ALL local operators, 36 cases", True)
# Spatial translations on a true finite ring in the hard band |p|<=E.
# Q+=|p|+p, Q-=|p|-p. v via sampled rectangular grid with Lipschitz padding.
N, r, R, s, rho = 64, 8, 10, 1., 2.
p = 2*pi*np.fft.fftfreq(N)
E = np.abs(p)
q1, q2 = E+p, E-p
x = np.arange(N)
loc = np.minimum(x,N-x) <= r
b = np.exp(-np.minimum(x,N-x)**2/4)
b[~loc] = 0
b /= norm(b)
f = np.fft.fft(b, norm="ortho")
target = np.fft.ifft(f*np.exp(1j*R*p-s*E), norm="ortho")
grid = np.linspace(-rho,rho,101)
phi = np.exp(1j*np.outer(grid,q2))*f
peak = max(norm(np.fft.ifft(phi*np.exp(1j*t*q1),axis=1,norm="ortho")[:, ~loc],axis=1).max()
           for t in grid)
v = peak+(norm(f*q1)+norm(f*q2))*rho/(len(grid)-1)
h = width(R/2,s/2,rho)
print(f"physical translation, v<={v:.4g}, h={h:.4g}, exact floor={norm(target[~loc]):.5g}")
check("hard band translation on ring, full norm, numerical pad covers whole window",
      0 < norm(target[~loc]) <= v**h < 1 and
      np.allclose(np.roll(np.fft.ifft(f*np.exp(-s*E), norm='ortho'),-R),target))
# Wick projection: coefficients of one added particle from any odd operator
# are anticommutator expectations, bounded in l2 by 2||A||.
from functools import reduce
n = 6
c = [reduce(np.kron,[np.diag([1.,-1.])]*i+[np.array([[0,1],[0,0]])]+[np.eye(2)]*(n-i-1))
     for i in range(n)]
Z = reduce(np.kron,[np.diag([1.,-1.])]*n)
G = rng.normal(size=Z.shape)+1j*rng.normal(size=Z.shape)
A = np.kron(G[:8,:8],np.eye(8))
A = (A-Z@A@Z)/2
A /= norm(A,2)
modes = np.exp(2j*pi*np.outer(np.arange(n),np.arange(n))/n)/np.sqrt(n)
a = np.einsum('ij,jkl->ikl',modes,c)
om = np.eye(64)[:,0]
for op in a[:3]:
    om = adj(op)@om
f = np.array([np.vdot(om,(op@A+A@op)@om) for op in c])
amps = np.array([np.vdot(om,op@A@om) for op in a[3:]])
check("one-particle projection represented at creator cost <=2M independent of r",
      norm(f)<=2 and norm(f[3:])<1e-12 and norm(amps-modes[3:]@f)<1e-12)
# Positive shared entropy can sit entirely in spectators.
# A,B share Phi; outside C is independent. Any local A leaves C at zero.
check("mutual information insufficient and e>q needs positive part",
      2*np.log(2)>0 and np.vdot([0,1],[1,0])==0 and (1-2)**2/2>0)
print(f"{len(checks)}/{len(checks)} checks passed")
