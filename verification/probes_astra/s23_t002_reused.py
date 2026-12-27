"""S23 T2. Exact window geometry for a fixed split and a fixed intervening gate."""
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


rng = np.random.default_rng(2302)


def unitary(n):
    z = rng.normal(size=(n,n)) + 1j*rng.normal(size=(n,n))
    q,r = np.linalg.qr(z)
    return q*(np.diag(r)/abs(np.diag(r)))


def window(V,U):
    # Left-to-right sites 0...5. Outside gates miss each retained triple.
    T = np.kron(V,np.kron(V,V))
    T = np.kron(np.eye(2),np.kron(np.kron(U,U),np.eye(2))) @ T
    result = []
    for j in [1,2]:
        A = T.reshape((2,)*6+(8,)).transpose(
            [j,j+1,j+2]+[a for a in range(6) if a not in range(j,j+3)]+[6]
        ).reshape(8,8,8)
        result.append(np.einsum('aei,bej->abij',A,A.conj()).reshape(64,64))
    return sum(result)/2


def average(psi,n):
    windows = []
    for j in range(n):
        a = psi.reshape((2,)*n).transpose(np.roll(np.arange(n),-j)).reshape(8,-1)
        windows.append(a@adj(a))
    return sum(windows)/n


def full(psi,n,V,U):
    for i in range(n):
        psi = np.einsum("ai,bij->baj",V,psi.reshape(4**i,2,-1))
    psi = np.moveaxis(psi.reshape((2,)*(2*n)),0,-1)
    for i in range(n):
        psi = np.einsum("ai,bij->baj",U,psi.reshape(4**i,4,-1))
    return np.moveaxis(psi.reshape((2,)*(2*n)),-1,0)


def reduce1(v):
    return np.trace(v.reshape(2,4,2,4),axis1=1,axis2=3)


id8 = np.eye(8).ravel()
P = np.outer(id8,id8)/8
I = np.eye(64)
for label,V,U in [('reset',np.eye(4)[:,::2],np.eye(4)),
                  ('copy',np.eye(4)[:,::3],np.eye(4)),
                  ('fixed',unitary(4)[:,:2],unitary(4))]:
    M = window(V,U)
    check(label+' trace preserved',norm(id8@M-id8)<1e-12)
    choi = M.reshape((8,)*4).transpose(0,2,1,3).reshape(64,64)
    check(label+' completely positive',np.linalg.eigvalsh(choi)[0]>-1e-12)
    psi = unitary(16)[:,0]
    initial = average(psi,4).ravel()
    predicted = M@initial
    for n in (4,8):
        psi = full(psi,n,V,U)
        check(label+f' window matches {2*n} sites',norm(predicted-average(psi,2*n).ravel())<1e-12)
        predicted = M@predicted
    radius = max(abs(np.linalg.eigvals(M@(I-P))))
    if label == 'copy':
        check('exceptional fixed facts',abs(radius-1)<1e-10)
        continue
    check(label+' decays on traceless subspace',radius<.999)
    fixed = np.linalg.solve(I-M+P,id8/8)
    bias = norm(reduce1(fixed)-np.eye(2)/2)**2
    print(label,'radius',radius,'lower bound in nats',bias)
    check(label+' fixed point has bias',bias>1e-5 and norm(M@fixed-fixed)<1e-12)
    check(label+' stable on iteration',norm(np.linalg.matrix_power(M,150)@initial-fixed)<1e-10)
    if label=='reset':
        check('reset witness',abs(bias-.5)<1e-12 and abs(radius-.5)<1e-10)
print(f"{len(checks)}/{len(checks)} checks passed")
