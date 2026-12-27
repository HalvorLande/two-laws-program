"""S23 T2. Joint Haar tail via heavy product outcomes. Clipped angle."""
from scipy.optimize import brentq
from scipy.special import xlogy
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


def H(p):
    return -xlogy(p,p).sum(axis=-1)


def deficit(p,q):
    v = np.full(q,(1-p)/q)
    v[0] += p
    return np.log(q)-H(v)


for q in (2,3,8):
    mass = brentq(lambda p: deficit(p,q)-.1*np.log(q),0,1)
    print('q',q,'critical mass',mass,'joint rate',-np.log1p(-mass))
    check('tail inversion '+str(q),abs(deficit(mass,q)-.1*np.log(q))<1e-12)
    # Sine rotation from |00> to a sum of distinct excited pairs.
    cut = np.arccos(q**-.5)
    for a in np.linspace(0,cut,100):
        v = np.diag([np.cos(a)]+[np.sin(a)/np.sqrt(q-1)]*(q-1))
        w = np.linalg.eigvalsh(v@v.T)
        x = np.sin(a)**2
        assert abs(H(w)-H(np.array([x,1-x]))-x*np.log(q-1))<1e-12
    check('sharp before clipping '+str(q),True)
bell = np.diag([1,1j])/np.sqrt(2)*np.exp(-.75j*pi)
check('angle pi after idling under ZZ',np.sin(pi)**2<1e-20 and
      abs(H(np.linalg.eigvalsh(bell@adj(bell)))-np.log(2))<1e-12)

rng = np.random.default_rng(2323)
for q,N in ((2,14),(3,8),(5,6)):
    D = q**N
    def marg(p):
        return np.array([np.moveaxis(p.reshape([q]*N),i,0).reshape(q,-1).sum(1) for i in range(N)])

    for m in (0,.1,.4,.8):
        p = rng.exponential(size=D)
        p *= (1-m)/p.sum()
        p[:3] += m*np.array([.2,.5,.3])
        heavy = p>np.exp(N**.5)/D
        h = p[heavy].sum()
        r = (p*(~heavy))/(1-h)
        assert H(r)>=np.log(D)-np.sqrt(N)+np.log1p(-h)-1e-10
        assert np.mean(np.sum(abs(marg(r)-1/q),axis=1)**2)<=2*(np.log(D)-H(r))/N+1e-10
        proxy = marg(p*heavy)+(1-h)/q
        assert min(H(proxy))>=np.log(q)-deficit(h,q)-1e-10
    check(f'heavy-light entropy sandwich q={q}',True)
    # The exact Beta(h_count,D-h_count) tail is a binomial sum.
    y = .35
    for count in (1,2,5):
        ratios = [(D-i)/i*y/(1-y) for i in range(1,count)]
        logtail = (D-1)*np.log1p(-y)+np.log(1+np.cumprod(ratios).sum())
        assert abs(logtail/D-np.log1p(-y))<.005
    check(f'fixed small subspace rate q={q}',True)
print(f"{len(checks)}/{len(checks)} checks passed")
