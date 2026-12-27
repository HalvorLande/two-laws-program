"""S20 T8. What a tracial assignment says about histories."""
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


I = np.eye
D = 6
# A stationary ensemble with tracial barycenter. Conditional on a
# specified pure member, a trace can select a very different past.
U = np.roll(I(D),1,axis=0)
trace = np.diag([0.,1.,0.,1.,0.,0.])
past = np.diag([1.,0.,0.,0.,0.,0.])
posterior = lambda rho:np.trace(trace@U@past@rho@past@U.T)/np.trace(trace@U@rho@U.T)
check("ensemble counting vs a selected pure history",
      posterior(I(D)/D)==.5 and posterior(past)==1)
check("purity forbids identifying these two states",
      np.isclose(np.trace((I(D)/D)@(I(D)/D)),1/D) and np.trace(past@past)==1)

# Equal weights of matched pair states, not of arbitrary joint rays by
# symmetry alone. On a mirror pair all matched energies cancel.
E = np.array([0,2,7])
joint = np.diag((E[:,None]-E).ravel())
swap = lambda i,j:I(9)[[j if x==i else i if x==j else x for x in range(9)]]
check("only matched pair swap is guaranteed",
      norm(joint@swap(0,4)-swap(0,4)@joint)==0 and
      norm(joint@swap(0,3)-swap(0,3)@joint)>1)
# Histories are tested against the same measurement procedure. Bare
# projection ranks cease to be enough if the past operation is a reset.
P = np.diag([1.,0.,0.])
K = [np.outer(I(3)[0],v) for v in I(3)]
rho = sum(a@I(3)@a.T/3 for a in K)
check("trace-preserving reset violates rank-counting shortcut",
      np.allclose(sum(a.T@a for a in K),I(3)) and np.allclose(rho,P))
# Periodic evolution can preserve degenerate-block coherences and let
# time-varying questions have a nontrivial record advantage.
U = np.diag([1.,1.,-1.])
v = np.ones(3)/np.sqrt(3)
r = np.outer(v,v)
mean = (r+U@r@U.T)/2
check("zero-frequency block carries coherence",
      norm(U@mean@U.T-mean)<1.e-12 and mean[0,1]>.3)
A = np.outer(v,v)
check("time-dependent question can read conserved block information",
      norm(A@U-U@A)>.1 and np.trace(A@mean)>np.trace(A)/3+.2)
# Zero individual mass and equal fixed finite interval weights coexist
# with a biased mean concentrated on even dates.
for N in (20,2000):
    w = (np.arange(N)%2==0).astype(float)*2/N
    check("atom bound tends to zero, parity bias persists",
          w.max()==2/N and np.isclose(w[::2].sum(),1) and w[1::2].sum()==0)
print(f"{len(checks)}/{len(checks)} checks passed")
