"""S23 T5. A supercritical deterministic subtree in the T4 high-n regime."""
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

A,B,A2,B2 = 50581,41589,74994299,9135345
X,share = 124,16


def mix(x,k,a,b):
    h = (k*a+b)%(1<<x)
    return x,h^(h>>(x//2+1))


def nxt(x,k):
    if x<3:
        x,k = {(0,0):(1,0),(1,0):(0,0),(1,1):(2,0),(2,0):(1,1),(2,3):(3,0)}.get((x,k),(x,k))
    elif k%4==3:
        x,k = x+1,k//4*8
    elif k%8==0:
        x,k = x-1,k//8*4+3
    return mix(x,k,A,B)


def children(x,k):
    yield nxt(x,k)
    if x>=13 and k%4 in (1,2) and (k//8)%1024<share:
        yield mix(x,k^(k>>1),A2,B2)


path = [(0,0)]
for j in range(1177):
    assert path[-1][0]<X
    path.append(nxt(*path[-1]))
check('root path exits',path[-1][0]==124 and len(set(path))==len(path))
for source,target in ((262,236),(328,243)):
    c = list(children(*path[source]))
    print('step',source,path[source],'birth to',target,path[target])
    check(f'back-edge {source}->{target}',len(c)==2 and c[1]==path[target] and path[target][0]==29)
# Track only descendants moving along path or those two return edges.
# Every traversal from 243 gives fresh copies at 243 after 27 and 86 steps.
from scipy.optimize import brentq
rate = brentq(lambda z:z**-27+z**-86-1,1,1.1)
births = [1]
for j in range(1,3001):
    births.append(sum(births[j-d] for d in (27,86) if j>=d))
print('lower rate',rate,'visits to 243 at 3000',births[-1])
check('exponential subtree',rate>1.01 and sum(births[-86:])>10**16)
# Compare the homogeneous two-wall and actual freshly flattened shell means.
def critical(X,actual):
    up = np.full(X,.25)
    down = np.full(X,.125)
    eligible = np.ones(X)
    if actual:
        up[:2] = [1,.5]
        down[:3] = [0,.5,.25]
        eligible[:13] = 0
    h = np.sqrt(up[:-1]*down[1:])
    def r(b):
        return eigh_tridiagonal(1-up-down+b*eligible,h,eigvals_only=True,
                                select='i',select_range=(X-1,X-1))[0]
    return np.log(2)/8/brentq(lambda b:r(b)-1,0,.99),r(share/2048)


for x in (16,40,124):
    a,b = critical(x,False),critical(x,True)
    print(x,'threshold and mean Perron factor',a,b)
    check(f'fresh mean subcritical at X={x}',max(a[1],b[1])<1)
    if x==16:
        check('floor and birth gate matter',abs(a[0]-3.15)<.03 and abs(b[0]-a[0])>.5)
print(f"{len(checks)}/{len(checks)} checks passed")
