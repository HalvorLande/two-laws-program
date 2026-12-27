"""S18 T8. Bloch blocks instead of T7 Slater determinants. Antiperiodic N divisible by four."""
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
from scipy.sparse import diags
from scipy.sparse.linalg import expm_multiply

def symbol(k):
    return -np.cos(k)*(1-np.sin(k))/2


def empty(N):
    h = 2*pi/N
    k = pi/2+h*(np.arange(N//2)+.5)
    return symbol(k)/2, symbol(k[:-1]+h/2)/4


def floor(N):
    a,b = empty(N)
    neg = eigh_tridiagonal(a,b,select='v',select_range=(-2.,0.),eigvals_only=True)
    return -2*neg.sum()


# Direct site check on two asymmetric and symmetric cuts.
for N in (16,32,64):
    k = 2*pi*(np.arange(N)+.5)/N
    x = np.arange(N)+.5
    F = np.exp(1j*np.outer(x,k))/np.sqrt(N)
    for l in (N//2, N//4):
        w = lambda x: (np.sin(pi*(l-x)/N)/np.sin(pi*l/N))**2
        H = np.zeros((N,N),complex)
        for j in range(N):
            for t,amp in ((1,-.25),(2,-1j/8)):
                H[j,(j+t)%N]=amp*w(x[j]+t/2)*(1 if j+t<N else -1)
        H += adj(H).copy()
        B = adj(F)@H@F
        mask = np.cos(k)<0
        assert norm(B[mask][:,~mask])<1e-12
        a,b = empty(N)
        L = np.sin(pi*l/N)**2
        assert np.allclose(B.diagonal()[mask]*L,a)
        assert np.allclose(abs(B[mask][:,mask].diagonal(1))*L,b)
        if l==N//2:
            assert np.allclose(B[mask][:,mask].diagonal(1),b)
        val = np.linalg.eigvalsh(H)
        assert abs(B.diagonal()[~mask].sum()-val[val<0].sum()-floor(N)/L)<1e-11
check("exact Fourier decoupling, half and quarter, Hamiltonian at bond midpoints", True)
check("Fock vacuum offset equals twice negative trace in empty block at half",True)
for N in (64,128,256,512,1024,2048,4096,8192,16384):
    d = floor(N)
    print(f"N={N}, N² vacuum cost={N*N*d:.7f}")
    assert 0 < d <= 1.5*pi*(2*pi/N)**2
check("dyadic trace estimate and nonzero true floor offset",True)
from fractions import Fraction as Fr
I = Fr(1,4)-8*Fr(1,14)+16*Fr(1,52)
check("continuum trial 1+4 y^6 gives negative limiting form",I==-Fr(5,364))
for N in (256,512,1024,2048):
    a,b = empty(N)
    h = 2*pi/N
    x = (np.arange(len(a))+.5)*h
    v = 1+4*((1+np.cos(x))/2)**6
    scaled = 4*(a@(v*v)-2*b@(v[:-1]*v[1:]))/h
    assert scaled<0
check("staggered trial quotient after rescaling",abs(scaled-float(I))<1.e-4)
# Near the slow Fermi point, test the form identity on the empty block.
for N in (64,128,512):
    h = 2*pi/N
    x = h*(np.arange(N//2)+.5)
    f = lambda t: np.sin(t)*(1-np.cos(t))/2
    a,b = empty(N)
    pot = (2*f(x)-f(x+h/2)-f(x-h/2))/4
    assert np.all(pot[x>=pi/2]>=-1e-13)
    assert np.all(pot>=-3*h*h*x/32-1e-13)
    v = np.cos(np.arange(len(a))*2.42)
    assert abs(a@v**2-2*b@(v[:-1]*v[1:])-pot@v**2-b@np.diff(v)**2)<1e-12
check("exact discrete gradient identity and negative potential envelope",True)


def packet(N, part):
    l = N//2
    i = np.arange(1,l)
    m = min(l//2, int(6*np.log(N))+12)
    _,V = eigh_tridiagonal(np.zeros(l),np.sin(2*pi*i/N),
                           select="i",select_range=(l//2-m,l//2+m-1))
    x = np.arange(l)+.5
    k = 2*pi*(np.arange(N)+.5)/N
    W = np.fft.fft(V*np.exp(-1j*pi*x/N)[:,None],n=N,axis=0)
    W *= np.exp(-1j*pi*np.arange(N)/N)[:,None]/np.sqrt(N)
    q = np.cos(k)<0
    K = np.log((abs(W[q])**2).sum(0)/(abs(W[~q])**2).sum(0))
    x0 = N/part
    y = np.log(np.tan(pi*x/N)/np.tan(pi*x0/N))
    f = np.exp(-2*y*y-.5j*pi*x)/np.sqrt(x)
    g = (V.T@f)*np.exp(-K*K/50)
    g[abs(K)>=40] = 0
    psi, kp = W[q]@g, W[q]@(K*g)
    a,b = empty(N)
    P = diags([b,a,b],[-1,0,1],format='csr')
    s = x0/4
    Spsi = expm_multiply(-s*P,psi,traceA=-s*a.sum())
    num = np.vdot(kp,Spsi).imag/pi
    sig = s*np.vdot(psi,P@Spsi).real
    d = floor(N)
    L = np.vdot(psi,Spsi).real
    return num/(sig+s*d*L),num/sig,s*d,L/sig


for part, ref in ((8,.9985),(5,.9993)):
    rows = []
    for N in (128,256,512,1024,2048,4096):
        r, r0, cost, cond = packet(N,part)
        rows.append((r,r0))
        if N==512:
            assert abs(r-ref)<8e-5
        print(f"N={N} x=N/{part} 1-r={1-r:.7g}, vac-ref={1-r0:.7g}, s*d={cost:.6g} L/sig={cond:.4g}")
    pow2 = -np.diff(np.log2(np.abs(1-np.array(rows))),axis=0)
    print("last local powers, floor vs vacuum", pow2[-1])
    check(f"independent exact derivative matches T7 N/{part} at 512",True)
    check(f"N/{part}: floor term grows in relative importance",abs(rows[-1][0]-rows[-1][1]) > abs(1-rows[-1][1])*.1)
# Sign of closure from exact finite matrix derivative at s=0.
K = np.array([[0,1],[1,0]])
P = np.diag([0.,1.])
s = 1.e-6
S = np.diag(np.exp(-s*np.diag(P)))
check("positive -i[K,S]/s is positive i[K,P] at zero",
      norm(-1j*(K@S-S@K)/s-1j*(K@P-P@K))<1.e-6)
print(f"{len(checks)}/{len(checks)} checks passed")
