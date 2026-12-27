"""S19 T8. A genuine low branch and a sharp-filter impostor."""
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




def measure(H,cut,M):
    N,dim,_ = H.shape
    assert np.max(abs(H-H.conj().swapaxes(1,2)))<1e-12
    e,v = np.linalg.eigh(H)
    a,b = v[:,:cut,:dim//2],v[:,:cut,dim//2:]
    assert e[:,dim//2-1].max()<0<e[:,dim//2].min()
    D = a@v[:,cut:,:dim//2].conj().swapaxes(1,2)
    leak = -2*np.einsum('ijk,ikj->',D,H[:,cut:,:cut]).real
    light,full = [],[]
    fsum = 0.
    for shift in (1,-1):
        w = abs(np.roll(b,-shift,axis=0).conj().swapaxes(1,2)@a)**2
        gap = np.roll(e[:,dim//2:],-shift,axis=0)[:,:,None]-e[:,None,:dim//2]
        light.append(float(w[gap<M].sum()))
        full.append(w.sum())
        fsum += (w*gap).sum()
    hop = H[:,:cut,:cut]
    along = np.einsum('ijk,ikj->',a@a.conj().swapaxes(1,2),
                      np.roll(hop,1,axis=0)+np.roll(hop,-1,axis=0)-2*hop).real
    check("complete weights and double commutator",
          abs(full[0]-full[1])<1e-9 and abs(fsum-leak-along)<1e-9 and
          M*abs(light[0]-light[1])<=fsum+1.e-10)
    print(N,'M',round(M,6),'light',np.round(light,7),'leak/site',leak/N)
    return light,leak/N


for N in (384,1536,6144):
    p = 2*pi/N
    k = p*(np.arange(N)+.5)
    # Four modes: a right mover, its left mirror, the opposite pair.
    # A small transverse hopping gaps the inner two only. Wilson term
    # 1-cos k pairs the two modes of each layer at the zone boundary.
    lam = np.sqrt(p)
    H = np.sin(k)[:,None,None]*np.diag([1.,-1,1,-1])
    H[:,0,1] = H[:,1,0] = H[:,2,3] = H[:,3,2] = 1-np.cos(k)
    H[:,1,2] = H[:,2,1] = lam
    w,ell = measure(H,2,2*p)
    check("true low branch below 2p despite vanishing cut energy density",
          abs(w[0]-1)<.002 and w[1]<1.e-5 and 0<ell<=lam)
    # M fixed. Parallel tilted bands split by M + vp(1+cos k).
    # Mixing angle chosen for sin²(theta)*cos²(theta)=3/N.
    M,s = 1.,.2
    r = (1-np.sqrt(1-12/N))/2
    u = np.sqrt([r,1-r])
    H = (s*np.sin(k)-M/2)[:,None,None]*np.eye(2)
    H += (M+s*p*(1+np.cos(k)))[:,None,None]*np.outer(u,u)
    w,ell = measure(H,1,M)
    check("fixed sharp threshold sees weight near one even in an insulator",
          abs(w[0]-1)<.02 and w[1]<1.e-9 and abs(N*ell-6*(M+s*p))<1.e-9)
    check("no genuine soft transitions", np.min(np.linalg.eigvalsh(H)[:,1])>.29)
print(f"{len(checks)}/{len(checks)} checks passed")
