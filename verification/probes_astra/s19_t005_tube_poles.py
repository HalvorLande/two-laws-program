"""S19 T5. Fixed velocity window and an exactly dressed one-flux tube."""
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

for N in (16,256,4096):
    p = 2*pi/N
    k = p*(np.arange(N)+.5)
    e = np.sin(k)*(1+.5*np.cos(k))
    d = [f[(e<0)&(f>0)]-e[(e<0)&(f>0)] for f in (np.roll(e,-1),np.roll(e,1))]
    check(f"length {N}, A=1 sees one sign, A=2 both",
          [np.count_nonzero(x<p) for x in d]==[0,1] and
          [np.count_nonzero(x<2*p) for x in d]==[1,1])

# Charge-one two-band Weyl tube, transverse flux one. Tune transverse
# Wilson mass so the two finite-tube crossings occur at +- pi/2 exactly.
L = 5
I = np.eye(L*L)
a = 2*pi/L**2
x,y = np.divmod(np.arange(L*L),L)
tx = I[:,((x+1)%L)*L+y]*np.exp(-1j*a*L*y*(x==L-1))
ty = I[:,x*L+(y+1)%L]*np.exp(1j*a*x)
check("one unit of background flux", norm(ty@tx-np.exp(1j*a)*tx@ty)<1e-12)
s = lambda t:(t-adj(t))/(2j)
c = lambda t:(t+adj(t))/2
z = np.kron(np.diag([1,-1]),I)
h = np.kron([[0,1],[1,0]],s(tx))+np.kron([[0,-1j],[1j,0]],s(ty))
h += np.kron(np.diag([1,-1]),2*I-c(tx)-c(ty))
f = lambda m:np.linalg.eigvalsh(h+m*z)[L*L-1]
idx = np.argmin(abs(np.linalg.eigvalsh(h)))
m0 = brentq(lambda m: np.linalg.eigvalsh(h+m*z)[idx],-.3,.1)
roots = np.linalg.eigvals(-z@h)
check("one transverse crossing for the full cosine range",
      np.count_nonzero((abs(roots.imag)<1e-9)&(abs(roots.real-m0)<=1))==1)
# Add an empty high-energy copy for each orbital, then rotate the two
# copies by a range-one unitary. Dress the second by a controlled flip.
X = np.array([[0,1],[1,0]])
P = np.diag([0,1])
U = np.kron(1*np.eye(2)-P,np.eye(2))+np.kron(P,X)
b = np.kron(np.array([[0,1],[0,0]]),np.eye(2))
check("onsite charge unchanged, bare b flips a gapped spin, composite restores b",
      np.array_equal(U@b@U,b@np.kron(np.eye(2),X)) and
      np.array_equal(U@adj(b)@b@U,adj(b)@b) and (U@b@U)[0,2]==0)


def mix(k):
    r = np.exp(1j*(k-pi/2))
    return np.array([[1+r,1-r],[1-r,1+r]])/2


def band(k):
    e,v = np.linalg.eigh(h+(m0+np.cos(k))*z)
    i = np.argmin(abs(e))
    return e[i],v[:,i],mix(k)[:,0]


for N in (32,128,512):
    p = 2*pi/N
    weights,residues,signs = [],[],[]
    for k in (pi/2,-pi/2):
        e,v,a0 = band(k-p/2)
        f,w,a1 = band(k+p/2)
        assert e*f<0 and abs(f-e)<2*p
        signs.append(np.sign(f-e))
        weights.append(abs(np.vdot(v,w)*np.vdot(a0,a1))**2)
        residues.append(abs(a0[0])**2)
    print(N, weights, residues)
    check("balanced density crossings and asymmetric bare residues",
          signs[0]!=signs[1] and min(weights)>.98 and abs(weights[0]-weights[1])<1e-12
          and residues[0]>.99 and residues[1]<p**2/16)
print(f"{len(checks)}/{len(checks)} checks passed")
