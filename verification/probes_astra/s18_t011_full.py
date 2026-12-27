"""S18 T11. Check positivity both blocks, retained packets with finite-step tails,
and untruncated polar maps in the 2D rotation test. Floating point, no interval arithmetic.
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

from scipy.linalg import eigh_tridiagonal
from scipy.sparse import diags, kron, eye
from scipy.sparse.linalg import expm_multiply

# Real-space generator including wraparound at N=4. Test every nonempty proper cut.
for N in range(4,53,4):
    h = 2*pi/N
    x = np.arange(N)+.5
    k = h*x
    E = np.cos(k)<0
    F = np.exp(1j*np.outer(x,k))/np.sqrt(N)
    for l in range(1,N):
        mat = np.zeros((N,N),complex)
        for j in (1,2):
            w = (np.cos(j*h/2)-np.cos(h*(l-x-j/2)))/2  # omit common positive factor
            step = np.roll(np.eye(N),j,axis=1)
            step[-j:] *= -1
            mat += (-.25 if j==1 else -.125j)*w[:,None]*step
        B = adj(F)@(mat+adj(mat))@F
        assert norm(B[~E][:,E])<1.e-12
        a,b = (np.linalg.eigvalsh(B[t][:,t]) for t in (E,~E))
        assert abs(a[0])<1e-12 and a[1]>1e-9 and norm(a+b[::-1])<1e-12
check("all 351 nonempty cuts up to N=52: both signs, single zero per block",True)
# One-body delta scales like h² csc²(pi*l/N), not uniform in l.
d = lambda N,l:(1-np.cos(pi/N))/(np.sin(pi*l/N)**2)
check("fixed l=1 does not have a vanishing weight change",d(4096,1)>.49 and d(4096,2048)<1e-6)

def dilation(N):
    n = N//2
    h = 2*pi/N
    x = np.arange(n)+.5
    # Keep well-conditioned modes of the commuting Jacobi matrix only.
    m = min(60,n//2)
    _, V = eigh_tridiagonal(np.zeros(n),np.sin(h*np.arange(1,n)),
                         select='i',select_range=(n//2-m,n//2+m-1))
    W = np.fft.fft(V*np.exp(-.5j*h*x[:,None]),n=N,axis=0)*np.exp(-.5j*h*np.arange(N)[:,None])/np.sqrt(N)
    ok = np.cos(h*(np.arange(N)+.5))<0
    q, p = [np.sum(abs(W[j])**2,axis=0) for j in (ok,~ok)]
    keep = np.minimum(q,p)>1e-20
    kmod = np.log(q[keep]/p[keep])
    V = V[:,keep]
    approx = W[ok][:,keep]/np.sqrt(q[keep])
    # In the empty Fourier arc the extended sine Jacobi matrix is a phased
    # copy of the site matrix. Use that eigenbasis even when q is tiny.
    E = (1j**(np.arange(n)%4))[:,None]*V
    phase = np.sum(E.conj()*approx,axis=0)
    E *= phase/abs(phase)
    assert norm(E-approx)<5e-5 and norm(adj(E)@E-np.eye(len(kmod))) < 1e-9
    def packet(at,width):
        y = np.log(np.tan(pi*x/N)/np.tan(pi*at/N))
        raw = adj(V)@(np.exp(-.5*(y/width)**2-.5j*pi*x)/np.sqrt(x))
        v = raw*np.sqrt(q[keep])*np.exp(-kmod**2/50)
        return v/norm(v)
    T = np.stack([packet(i*N/16,.4) for i in np.linspace(1,7,9)],axis=1)
    Q,sv,_ = np.linalg.svd(T,full_matrices=False)
    Q = Q[:,sv>1e-3*sv[0]]
    assert Q.shape[1]==5
    cost = np.sqrt(2*np.cosh(kmod/2))
    assert np.allclose(cost*np.exp(-kmod/4)*np.sqrt(q[keep]),1.)
    L = norm(cost*packet(N/5,.5))
    M = norm(cost[:,None]*Q,2)
    link = np.sin(h*np.arange(n+1))*(1-np.cos(h*np.arange(n+1)))/8
    P = diags((link[1:-1],link[:-1]+link[1:],link[1:-1]),(-1,0,1),format='csr')
    S = lambda y,f:expm_multiply((-y*N/40)*P,f)
    B = E@Q
    SB = S(1,B)
    vals = []
    for y in (.5,2.,4.):
        phase = np.exp(1j*kmod*np.log(y)/(2*pi))[:,None]
        A = S(1,E@(phase.conj()*Q))
        R = S(y,B)
        # Unknown omitted phases have modulus one. Lower output norm from retained columns.
        diff = phase*(adj(E)@A)-adj(E)@R
        spill = A-E@(adj(E)@A)
        spillR = R-E@(adj(E)@R)
        _,z = np.linalg.qr(R-SB,mode='reduced')
        inv = np.linalg.inv(z)
        bound = lambda Z:norm(Z@inv,2)
        worst = np.hypot(bound(diff),bound(spill)+bound(spillR))
        vals.append(worst)
    print(f"N={N}, creator={L:.6f}, family M={M:.3f}, per-vector upper=",
          np.round(vals,6))
    return L,M,vals

rows = [dilation(n) for n in (128,256,512,1024,2048)]
check("creator cost correctly inverts modular preparation",max(r[0] for r in rows)<10)
check("bounded cost in five retained directions at sampled sizes",max(r[1] for r in rows)<100)
check("relative finite steps include omitted phases and per-vector denominator",
      np.all(np.diff([r[2] for r in rows],axis=0)<0) and max(rows[-1][2])<.02)
# T9 rotation. Compute the off-diagonal polar via direct SVD, not via q(1-q).
# Diagonalize only along y. Index x first, spin last.
sx,sy,sz = np.array([[0.,1.],[1.,0.]]),np.array([[0,-1j],[1j,0]]),np.diag([1.,-1.])
def rotation(L):
    n = L//2
    k = 2*pi*(np.arange(L)+.5)/L
    F = np.exp(1j*np.outer(np.arange(L),k))/np.sqrt(L)
    C, maps, mins = [],[],[]
    for y in k:
        d = np.array([np.sin(k),np.full(L,np.sin(y)),2/L+2-np.cos(k)-np.cos(y)])
        P = .5*(np.eye(2*L)-sum(np.kron((F*t)@adj(F),op) for t,op in zip(d/norm(d,axis=0),(sx,sy,sz))))
        u,s,v = np.linalg.svd(P[L:,:L])
        C.append(P)
        maps.append(u@v)
        mins.append(min(s))
    def apply(v,mirror=False):
        p = np.einsum('xyc,yk->kxc',v,F.conj()).reshape(L,2*L)
        out = np.zeros_like(p)
        for j in range(L):
            if mirror:
                out[j,L:] = maps[j]@p[j,:L]
            else:
                out[j] = p[j]-C[j]@p[j]
        return np.einsum('kxc,yk->xyc',out.reshape(L,L,2),F)
    M = lambda v:apply(v,True)
    R = lambda v:1j*v[::-1,::-1,:]*np.array([1.,-1.])
    g = np.zeros((L,L,2),complex)
    g[:n,:,0] = np.outer(np.sin(pi*(np.arange(n)+.5)/n)**2,np.sin(pi*(np.arange(L)+.5)/L)**2)
    assert g[0,:,0].max()>0
    g /= norm(apply(g))
    j = diags(np.arange(L)-(L-1)/2)
    p = np.roll(np.eye(L),1,axis=1)
    p[-1,0] = -1
    p = (p-p.T)/(2j)
    rot = kron(kron(j,p)-kron(p,j),eye(2))+kron(eye(L*L),sz/2)
    U = lambda w,a:expm_multiply(1j*pi*a*rot,w.ravel()).reshape(L,L,2)
    u = apply(U(g,1))
    jr = apply(M(R(M(g))))
    rev = U(M(g),-1)
    spill = norm(rev[n:])
    ju = -apply(M(rev))
    defect = norm(apply(R(g))-jr)
    upper = norm(apply(R(g))-u)+norm(u-ju)+norm(ju-jr)+2*spill
    print(f"L={L} min singular={min(mins):.2e}, direct defect={defect:.3g}, triangle={upper:.6f}")
    assert abs(norm(apply(R(g)))-1)<1e-12
    return min(mins),defect,upper

rot = [rotation(L) for L in (8,12,16)]
check("full cross-polar mirror numerically resolved",min(r[0] for r in rot)>1.e-14)
check("independent profile triangle below two at both larger sizes",max(r[2] for r in rot[1:])<2)
print(f"{len(checks)}/{len(checks)} checks passed")
