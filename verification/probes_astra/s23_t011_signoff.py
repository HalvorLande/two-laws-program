"""S23 T11. Direct optimizations, graph growth, collective rates and cut trace."""
from scipy.optimize import minimize_scalar,brentq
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


def peak(f):
    # f=energy ratio relative to fill-one at fixed initial temperature
    sol=minimize_scalar(lambda x:1-(1-x)**.75-f*x*x,
                        bounds=(.8,1),method='bounded',options={'xatol':1e-13})
    return sol.x,-sol.fun


def crit(power):
    return brentq(lambda e:peak(e**power)[1],.95,1)


a,b=crit(1),crit(1.25)
print('subbox fraction',a,'fixed V fraction',b,'hole fraction at crossover',peak(a)[0])
check('E3: same T, varying volume',abs(a-.985763)<5e-7)
check('E3: reduced energy at fixed V',abs(b-.988594)<5e-7 and abs(a**.8-b)<1e-12)
check('same 98.7% gives opposite decisions',peak(.987)[1]>0>peak(.987**1.25)[1])
check('different optimal hole masses',abs(peak(1)[0]-.978422)<1e-6 and abs(peak(a)[0]-.977016)<1e-6)

# dust H² times a³ at equality
r=1/np.sqrt(3)
v=np.geomspace(.01,3,500)
check('E4: double zero, log time divergence',max(abs(v**3-v+2/np.sqrt(27)-(v-r)**2*(v+2*r)))<1e-13)
# E5: two arrows, or two arrows from the same vertex?
P=np.array([[0,1],[1,0]])
F=np.array([[0,1],[1,1]])
check('two arrows can be a cycle',P.sum()==2 and (np.linalg.matrix_power(P,100)==np.eye(2)).all())
check('one vertex with two internal successors',np.linalg.matrix_power(F,30)[0,1]==832040)
M=np.zeros((86,86))
M[np.arange(85),np.arange(1,86)]=1
M[[26,85],0]=1
lam=max(abs(np.linalg.eigvals(M)))
print('two return paths',lam)
check('strict lower rounding',1.013763<lam<1.013764 and abs(lam**-27+lam**-86-1)<1e-11)
# D9: invariant state and dynamics, both variances positive, zero speed.
X=np.array([[0.,1.],[1.,0.]])
Y=np.array([[0,-1j],[1j,0]])
Z=np.diag([1.,-1.])
I=np.eye(2)
H=np.kron(X,I)+np.kron(I,X)
A=np.kron((X+Z)/np.sqrt(2),I)+np.kron(I,(X+Z)/np.sqrt(2))
psi=np.eye(4)[:,0]
speed=abs(1j*psi@(H@A-A@H)@psi)/2
sd=lambda B:norm(B@psi-psi*(psi@B@psi))
upper=sd(H)*sd(A)
check('strict Robertson at equal sites',speed==0 and upper>1)
check('small mean-density variance permits motion',all(1/n<.01 and
      abs(1j*(X@Y-Y@X)[0,0])==2 for n in (200,1000,2000)))
# D14 isometry on N: V|0>=(|0>+|1>)/sqrt2, V|j>=|j+1> for j>=1.
V=np.zeros((6,5))
V[0:2,0]=2**-.5
V[np.arange(2,6),np.arange(1,5)]=1
check('orthogonal columns',norm(V.T@V-np.eye(5))<1e-12)
check('first output projection sees half a missing way',
      abs(norm(V[1:,0])**2-norm(V[0,1:])**2-.5)<1e-12 and
      abs((np.eye(6)-V@V.T)[0,0]-.5)<1e-12)
print(f"{len(checks)}/{len(checks)} checks passed")
