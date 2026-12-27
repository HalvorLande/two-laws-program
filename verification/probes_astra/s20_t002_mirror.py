"""Sprint 20 T2. Pair a rule with its conjugate. Test what does the work."""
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


from scipy.linalg import expm
from itertools import permutations

I = np.eye
def trnorm(A):
    return np.linalg.svd(A,compute_uv=False).sum()


def thermal(H,b):
    A = expm(-b*H)
    return A/np.trace(A)


def joint(A,B):
    return np.kron(A,I(len(B)))+np.kron(I(len(A)),B)


def blend(H):
    return (thermal(H,1)+thermal(H,-1))/2


H = np.diag([-2.,0.,3.])
G = np.diag([0.,1.])
A = blend(H)
B = blend(G)
J = blend(joint(H,G))
check("mirror-symmetric assignment can be nontracial",
      norm(blend(-H.conj())-A.conj())<1.e-13 and norm(A-I(3)/3)>.15)
check("all single-factor marginals consistent with the same assignment",
      norm(J.reshape(3,2,3,2).trace(axis1=1,axis2=3)-A)<1.e-13 and
      norm(J.reshape(3,2,3,2).trace(axis1=0,axis2=2)-B)<1.e-13)
check("common random sign violates independence", norm(J-np.kron(A,B))>.1)
# Local factor structure retained. The global mirror swap is not local.
M = joint(H,-H.conj())
S = I(9)[[4,1,2,3,0,5,6,7,8]]
P = np.kron(A,A.conj())
check("fixed decomposition: factorwise product fails entangling symmetry",
      norm(M@S-S@M)<1.e-13 and norm(S@P@S.T-P)>.1)
check("joint blend passes even the entangling symmetry",
      norm(S@blend(M)@S.T-blend(M))<1.e-13)
# |00>+|01> is mapped to |11>+|01>, still separable. A third label
# yields an entangled output and certifies that the swap is nonlocal.
v = (I(9)[0]+I(9)[2])/np.sqrt(2.)
check("swap changes the subsystem question structure",
      np.linalg.matrix_rank((S@v).reshape(3,3))==2)

for d in (2,3,4,5):
    p = np.arange(1,d+1,dtype=float)**2
    p /= p.sum()
    # Mismatch of the complete diagonal against EACH permutation.
    delta = max(abs(p*p-p[list(idx)]**2).sum()/2 for idx in permutations(range(d)))
    tv = abs(p-1/d).sum()/2
    check("mirror product detects all unequal weights, approximate TV bound",
          delta>0 and tv<=np.sqrt(d*delta/2)+1.e-12)

# An order-generating channel can fail robustness at an exceptional input.
# Measure a qutrit. Outputs for 0,1,2 are respectively 0,0,2.
T = np.array([[1.,1.,0.],[0.,0.,0.],[0.,0.,1.]])
u = np.ones(3)/3
x = T@u
check("one-step order does not imply input-independent preparation",
      norm(x-u)>.3 and np.array_equal(T@I(3)[:,2],I(3)[:,2]) and np.array_equal(T@T,T))
# For primitive nonunital maps the long-time output
# need not be the state prepared in one step.
E = np.array([[.9,.4],[.1,.6]])
check("attractor distinct from a one-step output",
      norm(E@np.array([.8,.2])-[.8,.2])<1.e-12 and
      norm(E@np.array([.5,.5])-[.8,.2])>.2)
# Equal random choices of one common or independent orthogonal birth rule.
for m in (2,4,8):
    states = np.arange(2**m)
    same = ((states==0)|(states==2**m-1)).astype(float)/2
    independent = np.ones(2**m)/2**m
    entropy = lambda r:-np.sum(r[r>0]*np.log(r[r>0]))
    check("common binary rule costs log 2, not log(m+1)",
          abs(entropy(same)-np.log(2))<1.e-12 and
          abs(entropy(independent)-m*np.log(2))<1.e-12 and
          abs(entropy(same)-np.log(m+1))>.3)
print(f"{len(checks)}/{len(checks)} checks passed")
