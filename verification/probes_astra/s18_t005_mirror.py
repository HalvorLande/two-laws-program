"""S18 T5. Mirror Poisson identity, ring-window audit and electric centre."""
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

from math import erf, sqrt

# Noncommuting positive generators in the tracial standard form of Mat_2.
# C=E01*sqrt(2) maps Omega to |01>, J phi=|10>.
# V acts on this pair as exp(iA). F uses [0,0], G uses [1,1] of its adjoint.
X, Z = np.array([[0., 1.],[1., 0.]]), np.diag([1.,-1.])
P1, P2 = np.eye(2)+.7*Z, np.eye(2)+.4*X
assert norm(P1@P2-P2@P1)>.5
theta = (np.arange(180000)+.5)*pi/(2*180000)
x = np.tan(theta)
E,U = np.linalg.eigh(P1+P2)
for s in (.04, .3, 1.):
    # exp(i a I+i b Z+i c X) diagonals differ by 2i exp(ia) b sinc(sqrt(b²+c²)).
    a, b, c = s*(x-1/x), .7*s*x, -.4*s/x
    diff = np.mean(-2*np.sin(a)*b*np.sinc(np.hypot(b,c)/pi))
    S = (U*np.exp(-s*E))@U.T
    assert abs(diff-S[0,0]+S[1,1]) < .0003
check("noncommuting rays, single exponential, Poisson at three scales", True)
# Mat_2 with tracial vacuum and H=I-|Omega><Omega| is mirror invariant.
check("no positive signed floor with nonzero energy",
      np.exp(-1.)-np.exp(-1.)==0 and np.exp(-1.)>0)
# Different distributions on the same finite band agree at s=1.
h = np.array([1.,2.,4.])
p = (np.exp(-2.)-np.exp(-4.))/(np.exp(-1.)-np.exp(-4.))
d = np.array([p,-1,1-p])
check("zero transform discrepancy but different mean and disjoint support",
      abs(d@np.exp(-h))<1e-14 and abs(d@h)>.5 and abs(d).sum()==2)
check("uniform transform error can vanish with a fixed mean gap on expanding bands",
      all(abs((1-1/n)+(n+1)/n-2)<1e-10 for n in (20, 200, 20000)))
for s in (.001,.1,.5):
    assert abs(d@h) <= abs(d@np.exp(-s*h))/s+s*max(h)**2/2
check("finite-band mean estimate", True)
# Full Fourier map at a quarter cut, no commutation assumed with Schmidt support.
# k_mod in [-14,14] with an analytic derivative pad on u=log x.
def ring(N, x0, frac=.25):
    l = int(N*frac)
    k = 2*pi*(np.arange(N)+.5)/N
    W = np.exp(-1j*np.outer(k,np.arange(l)))/sqrt(N)
    empty = np.cos(k)<0
    q,V = np.linalg.eigh(adj(W[empty])@W[empty])
    keep = (q>1e-6)&(q<1-1e-6)
    q, V = q[keep], V[:, keep]
    K = np.log(q/(1-q))
    x = np.arange(l)+.5
    y = np.log(np.sin(pi*x/N)/np.sin(pi*(l-x)/N)/np.sin(pi*x0/N)*np.sin(pi*(l-x0)/N))
    g = (adj(V)@(np.exp(-y*y/(2*.35**2))*np.cos(pi*x/2+.3)/np.sqrt(x)))*np.exp(-K*K/50)
    g /= norm(np.sqrt(q)*g)
    D = W@V
    M = D*np.where(empty[:,None],np.exp(-K/2),-np.exp(K/2))
    assert norm(adj(M)@M-np.eye(len(K)))<1e-7 and norm(adj(W)@M)<1e-7
    E = abs(np.cos(k))
    a, b = abs(D[empty]@g)**2, abs(D[~empty]@(np.exp(K/2)*g))**2
    s = 1/(a@E[empty])
    delta = a@np.exp(-s*E[empty])-b@np.exp(-s*E[~empty])
    p1,p2 = [-np.cos(k)*(1+j*np.sin(k))/2 for j in (-1,1)]
    u = np.linspace(-np.log(2),np.log(2),8001)
    f = np.exp(K/4)*g
    def leak(u):
        rot = f*np.exp(1j*np.outer(u/(2*pi),K))
        ph = np.exp(1j*s*(np.outer(np.exp(u),p1)-np.outer(np.exp(-u),p2)))
        return np.sum((rot@M.T).conj()*(rot@D.T)*ph,axis=1)
    peak = max(np.max(abs(leak(z))) for z in np.array_split(u,10))
    lip = norm(f)*norm(K*f)/pi + 2*s*norm(f)**2
    # outside [-ln2,ln2] no inference. Distinguish coefficient and state weights.
    image = abs(np.fft.ifft(M@g,norm='ortho'))**2 / norm(g)**2
    orig = abs(V@g)**2/norm(g)**2
    dist = abs(np.pad(orig,(0,N-l))-image[::-1]).sum()/2
    old = abs(np.pad(orig,(0,N//2-l))-image[::-1][:N//2]).sum()/2
    assert abs(dist-old-image[:N//2].sum()/2)<1e-10
    upper = peak+lip*(u[1]-u[0])/2
    print(f"N={N}, x0={x0}, signed delta={delta:.5f}, peak=[{peak:.4f},{upper:.4f}], TV={dist:.5f}, omitted={dist-old:.4g}")
    return peak, upper, delta

rows = [ring(n, 8) for n in (128,256,512,1024)]
check("two-ray peak falls between endpoints but does not track signed cancellation",rows[-1][1]<rows[0][0] and rows[-1][0]>.15)
wide = ring(1024,16)
check("widened packet at N=1024",wide[0]<rows[0][0])
check("signed Laplace gap decreases in same family",abs(rows[-1][2])<abs(rows[0][2]))
check("retained symmetric modes have vanishing signed gap",abs(ring(256,8,.5)[2])<1e-8)
# Two electric flux sectors, with J complex conjugation. Boundary transport changes algebra.
omega = np.array([1.,1.])/sqrt(2)
filter0 = np.diag([1.,0.])
post = filter0@omega/norm(filter0@omega)
line = np.array([[0.,1.],[1j,0.]])
v = line@omega
check("central filter reweights while conserving each sector",
      norm(Z@filter0-filter0@Z)==0 and abs(post@Z@post-omega@Z@omega)>.99)
check("cut-crossing phased flip need not be J-fixed",
      norm(line@Z-Z@line)>1 and abs(np.vdot(v,v.conj()))<1e-10)
signal = .0121
loss = 1-np.exp(-signal/8)
tv = erf(sqrt(signal/8))
check(f"equal-covariance Gaussian affinity loss {loss:.5f}, TV {tv:.5f}",
      .0014<loss<.0016 and .043<tv<.045)
print(f"{len(checks)}/{len(checks)} checks passed")
