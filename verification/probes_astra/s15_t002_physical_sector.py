"""Sprint 15 T002. Black-box frozen predicate tests plus independent physical-sector calculations."""
import math
from pathlib import Path
import numpy as np
from scipy.linalg import expm

src = Path(__file__).resolve().parents[1]/"probes_opus"/"s15_t001_consistency_and_facts.py"
code, marker, _ = src.read_text(encoding="utf8").partition('print("--- 1. F1a')
assert marker
lib = {}
exec(compile(code,str(src),"exec"),lib)
Round, Grid = lib["Round"],lib["Grid"]
def audit(w, expected=()):
    c = lib["clauses"](w)
    fail = {k for k,L in c.items() if not all(test for _,test in L)}
    print(w.name, "literal failures",sorted(fail))
    assert len(c)==11 and fail==set(expected)

norm = np.linalg.norm
for r in (Round(1),Round(3,ground=lambda j:j==0)):
    audit(r)
    P = r.P
    lam = np.trace(r.h@P)/np.trace(P)
    assert norm(P@P-P)<1e-10 and norm(r.h@P-lam*P)<1e-10
    assert norm(P-r.sector)<1e-10 if r.k==1 else norm(P-r.sector)>1
    amp = r.after(.7)
    outside = norm(amp-amp.T)**2/4
    print("allowed rank, scalar residual, illegal exchange probability",np.trace(P).real,norm(r.h@P-lam*P),outside)
    assert outside>.1
# The fundamental Spin(5) test is not the actual turn in even symmetric powers.
r = Round(2)
assert r.small_turns()[1]<1e-10
assert norm(expm(2j*np.pi*r.J[1,2])-np.eye(r.d))<1e-9

# Same law on all bosonic input states for every singlet coefficient.
w = Grid(3)
trip = (np.eye(4)+w.spin_swap)/2
sing = np.eye(4)-trip
for coeff,fail in [(-.4,()),(0.,("2b",))]:
    w.h = .8*trip+coeff*sing
    audit(w,fail)
    assert norm(w.h@trip-.8*trip)<1e-12
# Genuine two-mode repair for point contact, both statistics.
# Two site wave packets A=(L+R)/sqrt2, B=(L-R)/sqrt2.
# One particle per MODE. E embeds two spin registers in the exchange sector.
I = np.eye(2)
A,B = np.array([1.,1.])/np.sqrt(2),np.array([1.,-1.])/np.sqrt(2)
kron = np.kron
z = np.diag([1.,-1.])
x = I[::-1]
y = np.array([[0.,-1j],[1j,0.]])
for stat in (1,-1):
    E = np.zeros((16,4))
    for j in range(4):
        f = kron(A,I[j//2])
        g = kron(B,I[j%2])
        E[:,j] = (kron(f,g)+stat*kron(g,f))/math.sqrt(2)
    swap = np.eye(16).reshape(4,4,4,4).transpose(1,0,2,3).reshape(16,16)
    assert norm(E.T@E-np.eye(4))<1e-12 and norm(swap@E-stat*E)<1e-12
    touch = np.diag([float(i//2==j//2) for i in range(4) for j in range(4)])
    K = E.T@touch@E
    assert norm(touch@E-E@K)<1e-12 and norm(K-(np.eye(4)+stat*w.spin_swap)/2)<1e-12
    def rate(b):
        rho = kron((I+z)/2,b)
        return np.trace(-1j*(K@rho-rho@K).reshape(2,2,2,2),axis1=1,axis2=3)
    assert norm(rate(I/2))<1e-12 and norm(rate((I+x)/2))>.3
    psi = expm(-.5j*np.pi*K)[:,1]
    # CHSH with A0=Z, A1=X and B0,B1=(-Z +/- stat*Y)/sqrt(2) up to sign.
    vals = [np.vdot(psi,math.sqrt(2)*(-kron(z,z)+s*kron(x,y))@psi).real for s in (-1,1)]
    print("statistics, steering norm, CHSH",stat,norm(rate((I+x)/2)),max(vals))
    assert abs(max(vals)-2*math.sqrt(2))<1e-10

# Smooth, positive and permutation-equivariant odds distortion equal to Born
# on all probes in fair(), despite non-additivity at a different partition.
def bad(p):
    if len(p)==2:
        p = p*(1+(p-.2)**2*(p-.8)**2*(1+p))
    return p/p.sum()
w = Grid(3)
w.odds = bad
audit(w)
assert abs(sum(bad(np.array([.1,.2,.7]))[:2])-bad(np.array([.3,.7]))[0])>1e-5
print("illegal lumping",bad(np.array([.3,.7]))[0])
# Grid's unconditioned two-spin conditional probability uses exchange multiplicities.
n = 27
d = 2*n
assert w.D()==d*(d+1)//2
assert w.D("triplet")==3*n*(n+1)//2
print("two-up conditional, empty and triplet",(n+1)/(2*n+1),2/3)
# Check exact finite clock revival, translation reach and two equal speed magnitudes.
for N in (3,31):
    S,V,F = Grid(N).axis()
    assert norm(np.linalg.matrix_power(F,N)-np.eye(N))<1e-10
    assert np.allclose(abs(F)**2,1/N)
    assert norm(np.linalg.matrix_power(V,N)-np.eye(N))<1e-10
    print("N, one tick nonzero outputs on a localized axis input",N,np.count_nonzero(abs(F[:,0])>1e-8))
assert len({min(b,3-b) for b in range(3)})==2
# A product step preserves arbitrary initial sharing. Local quotient cannot see the relative phase.
for dim in (2,10,84):
    p = np.eye(dim)/np.sqrt(dim)
    q = np.diag(np.exp(2j*np.pi*np.arange(dim)/dim))@p
    assert abs(np.vdot(p,q))<1e-10
    assert norm(p@p.T-q@q.conj().T)+norm(p.T@p-q.conj().T@q)<1e-10
    assert math.isclose(.5*sum(abs(np.eye(dim)[0]-1/dim)),1-1/dim)
    print("twin D, mutual information nats, trace distance from any pure state",dim,2*math.log(dim),1-1/dim)
# a=b=c=0 escapes trace claim if 'do something' only means nonzero.
K,H,P = [np.diag(np.roll([1.,-1.,0.,0.],i)) for i in range(3)]
assert np.linalg.matrix_rank(np.stack([q.ravel() for q in [K,H,P]]))==3
assert all(norm(i@j-j@i)==0 for i,j in ((K,H),(K,P),(H,P)))
print("PASS")
