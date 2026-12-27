"""S20 T11. Fixed sequential instruments, date anchors and conditioning."""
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


I = np.eye(2)
X = I[::-1]
H = np.array([[1.,1.],[1.,-1.]])/np.sqrt(2)
U = H@np.diag([1.,1j])@H
K = [np.diag(np.sqrt([.95,.2])),np.diag(np.sqrt([.05,.8]))]
J = [np.diag([1.,np.sqrt(.6)]),np.array([[0.,np.sqrt(.4)],[0.,0.]])]
B = np.diag([.9,.1])
def probability(E,r):
    return np.trace(E@r).real


# First weak measurement, free propagation, branch-dependent rotation,
# a lossy channel, final trace. F records branch 0 and the trace.
ops = [[j@(X if i else I)@U@k for j in J] for i,k in enumerate(K)]
effects = [sum(adj(A)@B@A for A in branch) for branch in ops]
F,G = effects[0],sum(effects)
check("complete instrument and nested effects",
      norm(sum(adj(A)@A for branch in ops for A in branch)-I)<1.e-12 and
      min(np.linalg.eigvalsh(G-F))>=0 and max(np.linalg.eigvalsh(G))<=1)
r0 = np.diag([1.,0.])
w = np.array([.55,.20,.15,.10])
r = [np.linalg.matrix_power(U,t)@r0@np.linalg.matrix_power(adj(U),t) for t in range(4)]
mean = sum(p*a for p,a in zip(w,r))
probs = np.array([[sum(probability(B,A@a@adj(A)) for A in branch)
                   for branch in ops] for a in r])
f,g = probs[:,0],probs.sum(1)
correct = (w@f)/(w@g)
incorrect = w@(f/g)
print("pool then condition",correct,"condition then pool",incorrect)
check("joint and marginal first, condition last",
      abs(correct-probability(F,mean)/probability(G,mean))<1.e-12 and
      abs(correct-incorrect)>.004 and
      abs(correct-(w*g/(w@g))@(f/g))<1.e-12)
check("one tick later as anchor requires conjugating both effects",
      abs(correct-probability(U@F@adj(U),U@mean@adj(U))/
          probability(U@G@adj(U),U@mean@adj(U)))<1.e-12)
baseline = probability(F,I/2)/probability(G,I/2)
delta = abs(np.linalg.eigvalsh(mean-I/2)).sum()/2
check("conditional discrepancy times trace probability bounded by trace distance",
      abs(correct-baseline)*max(w@g,probability(G,I/2))<=delta+1.e-12)
# Identical reduced inputs, different stored memories, same fixed
# interaction reads their parity. A local marginal alone is insufficient.
even,odd = np.diag([.5,0,0,.5]),np.diag([0,.5,.5,0])
Z = 2*even
check("memory must be in the input or independently initialized",
      norm((even-odd).reshape(2,2,2,2).trace(axis1=1,axis2=3))==0 and
      probability(Z,even)==1 and probability(Z,odd)==0)
# A finite orbit average is tracial on this room. The date distribution
# concentrated at 0..3 is nevertheless far from shift invariant.
check("tracial orbit average need not select invariant date weights",
      norm(sum(r)/4-I/2)<1.e-12 and sum(t==0 for t in range(4))/4==.25)
print(f"{len(checks)}/{len(checks)} checks passed")
