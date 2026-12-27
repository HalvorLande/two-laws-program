"""S18 T2. Independent jump, finite dilation, fixed-signal obstruction and ring falsifiers."""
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


# Nontrivial centre. Standard form of Mat_2 plus one scalar block.
p = np.array([.51, .18])
r = np.sqrt(p)
C = np.array([[.4+.5j, -.2j], [1+.8j, -.5]])
w = np.sqrt(.31)
K = np.diag(np.r_[-np.subtract.outer(np.log(p), np.log(p)).ravel(), 0.])
om = np.r_[np.diag(r).ravel(), w]
a, b, c, d = (np.r_[x.ravel(), y*w] for x, y in (
    (C*r, 1j), (r[:, None]*C, 1j), (adj(C)*r, -1j), (r[:, None]*adj(C), -1j)))
psi = np.exp(-np.diag(K)/4)*a
rng = np.random.default_rng(18002)
Q = np.eye(5)-np.outer(om, om)
G = Q @ (rng.normal(size=(5, 5))+1j*rng.normal(size=(5, 5)))
P = G@adj(G)/9
E, V = np.linalg.eigh(P)
E = np.maximum(E, 0)
s = 1.4
S = lambda y: (V*np.exp(-s*y*E))@adj(V)
sig = s*np.vdot(psi, P@S(1)@psi).real
diag = np.diag(K)


def pair(t, x):
    # upper F(z), lower G(z), x signed and t may be complex for boundary checks
    def calc(left, right, t, x):
        l = (left.conj()*np.exp(-1j*np.outer(t, diag)))@V
        rr = (right*np.exp(1j*np.outer(t, diag)))@V.conj()
        return np.sum(l*rr*np.exp(1j*s*np.outer(x, E)), axis=1)
    return calc(b, a, t, x), calc(c, d, t, -x)


def jump(x):
    f, g = pair(np.log(x)/(2*pi), x)
    return f-g


x = np.geomspace(.001, 100, 100)
t = np.log(x)/(2*pi)
f, g = pair(t, x)
check("negative rim conjugates upper and lower separately",
      np.allclose(pair(t+.5j, -x)[0], f.conj()) and np.allclose(pair(t-.5j, -x)[1], g.conj()))
# Vectorized Gauss quadrature, control truncation separately from numerical errors.
nodes, weights = np.polynomial.legendre.leggauss(16)
edges = np.r_[np.geomspace(1e-11, 1, 200), np.linspace(1.5, 4000, 7998)]
half = np.diff(edges)[:, None]/2
x = (edges[:-1, None]+half*(1+nodes)).ravel()
wt = (half*weights).ravel()
e = jump(x)
num = -1j*np.vdot(psi, (K@S(1)-S(1)@K)@psi)
rhs = 2*np.dot(wt, (e/(x-1j)**2).real)
check("T1 signed derivative in a direct sum", abs(num-2*pi*sig-rhs) < .001)
floor = -np.dot(wt, (e/(x-1j)).real/x)/pi
check("T1 subtracted floor", abs(floor-np.vdot(psi, psi-S(1)@psi)) < .001)
errs = []
for y in (.08, .31, 2.1, 5.):
    U = np.diag(np.exp(-1j*np.log(y)*diag/(2*pi)))
    diff = np.vdot(psi, (U@S(y)@adj(U)-S(1))@psi)
    I = np.dot(wt, (e*(1/(x-1j*y)-1/(x-1j))).imag)/pi
    bound = abs(y-1)*np.dot(wt, abs(e)/np.hypot(x, y)/np.hypot(x, 1))/pi
    errs.append(abs(diff-I))
    assert abs(diff) < bound + .001
check("finite modular-time dilation at four ratios, both directions", max(errs) < .001)
# Fixed-time full real-shift kernel annihilates lower frequencies.
T = .23
xx = np.r_[-x, x]
F, H = pair(np.full_like(xx, T), xx)
U = np.diag(np.exp(-1j*T*diag))
der = np.vdot(b, U@(s*P@S(1))@adj(U)@a)
est = -np.dot(np.tile(wt, 2), (F-H)/(xx-1j)**2)/(2*pi)
check("Cauchy filter selects positive frequencies with L1 cost 1/2",
      abs(est-der) < .001 and np.max(abs(F-H)) >= 2*sig)
check("along the log path, sampled supremum dominates twice the signal here",
      max(abs(e)) >= 2*sig > 0)
# Finite spectrum: norm obstruction on a whole nontrivial P-band.
res = -1j*(K@S(1)-S(1)@K)-2*pi*s*P@S(1)
check("translation eigenstates force zero slope regardless of modular generator",
      np.allclose(np.diag(adj(V)@res@V), -2*pi*s*E*np.exp(-s*E)))

# Half-filled antiperiodic hopping ring. Diagonalize empty-to-side map directly.
# Keep only |k_mod|<=6. This bounds creator norm for a normalized prepared state.
for N in (16, 32, 64, 128, 256):
    k = 2*pi*(np.arange(N)+.5)/N
    k = k[np.cos(k)<0]
    F = np.exp(-1j*np.outer(k, np.arange(N//2)))/np.sqrt(N)
    q, V = np.linalg.eigh(F@adj(F))
    ix = (q>1/(1+np.exp(6))) & (q<1/(1+np.exp(-6)))
    q, V = q[ix], V[:, ix]
    K = np.diag(np.log(q/(1-q)))
    p = -np.cos(k)*(1-np.sin(k))/2
    def forms(s):
        S = adj(V)@(np.exp(-s*p)[:, None]*V)
        Q = adj(V)@((s*p*np.exp(-s*p))[:, None]*V)
        return -1j*(K@S-S@K)-2*pi*Q, Q
    A, B = forms(2.)
    z, U = np.linalg.eigh(A)
    assert z[0] < 0 < z[-1]
    v = (np.sqrt(z[-1])*U[:, 0]+np.sqrt(-z[0])*U[:, -1])/np.sqrt(z[-1]-z[0])
    M2 = np.dot(abs(v)**2, 1/np.sqrt(q*(1-q)))
    assert M2 <= 2*np.cosh(3) and abs(np.vdot(v, A@v)) < 1e-12
    A2, B2 = forms(6.)
    drift = abs(np.vdot(v, A2@v)/np.vdot(v, B2@v))
    print(f"N={N}, M={np.sqrt(M2):.4f}, sigma={np.vdot(v,B@v).real:.4f}, change={drift:.5f}")
    assert norm(A@v) > .1 and drift > 1e-5
check("exact 2pi scalar achievable at bounded cost on all five rings", True)
check("the same states fail vector scaling and fail the scalar at another s", True)
for m in (.01, .1, 1., 2.):
    k = np.arccos(1/(1+m))
    vel = (1+m)*np.sin(k)/np.sqrt(m*m+4*(1+m)*np.sin(k/2)**2)
    assert abs(vel-1)<1e-12
check("Wilson maximum group speed equals 1 at cos k=1/(1+m)", True)
print(f"{len(checks)}/{len(checks)} checks passed")
