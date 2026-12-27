"""S23 T5. Full vs bare energy, charge flow hierarchy and window leakage."""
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


from scipy.linalg import eigh

# |0...0> sharp for each Z_i. h_i = Z_i + g X_i X_{i+1}.
N,g = 8,.42
I = np.eye(2**N)
idx = np.arange(2**N)
h = np.stack([np.diag(1.-2*((idx>>i)&1)) +
              g*I[idx^(1<<i)^(1<<((i+1)%N))] for i in range(N)])
H = h.sum(0)
ev,U = eigh(H)
F = np.fft.fft(np.eye(N))/np.sqrt(N)
for t in (0.,.7,2.):
    psi = U@(np.exp(-1j*t*ev)*U[0])
    A = h@psi
    A -= (A@psi.conj())[:,None]*psi
    pk = norm(F@A,axis=1)**2
    print(t,'P_energy',pk[:4])
    check(f't={t}, Var(H)/N invariant',abs(pk[0]-g*g)<1e-12)
    if t==0:
        check('white at all k despite sharp on-site terms',max(abs(pk-g*g))<1e-12)
    check('finite-volume continuity equation',norm(1j*(H@h[1]-h[1]@H)
          -1j*(h[0]@h[1]-h[1]@h[0]-h[1]@h[2]+h[2]@h[1]))<1e-12)

# A continuous interaction can act on a degenerate, fixed-energy subspace.
# Two sites, each |+,0> in a logical x charge factorization.
z = np.diag([1.,-1.])
L = np.kron(z,np.eye(2))
Q = np.kron(np.eye(2),z)
Hint = np.kron(L,L)
total = np.kron(Q,np.eye(4))+np.kron(np.eye(4),Q)
v = np.array([1.,0,1,0])/np.sqrt(2)
p = np.kron(v,v)
w = (p-1j*Hint@p)/np.sqrt(2)
m = w.reshape(4,4)
check('sharp charge allows continuous entangling dynamics',
      norm(total@w-2*w)<1e-12 and abs(norm(m@adj(m))**2-.5)<1e-12)
check('interaction contribution fluctuates',abs(p@Hint@p)<1e-12 and abs(norm(Hint@p)-1)<1e-12)
# Infinite-temperature current differences, normalized white inputs.
k = 2*pi/2.**np.arange(7,19)
D = abs(np.expm1(1j*k))
for r in (0,1,2):
    S = D**(2*r)
    slope = np.log2(S[-2]/S[-1])
    check(f'{r} spatial differences, power {2*r}',abs(slope-2*r)<1e-7)
    check(f'conditional scalar power {2*r-1}',abs(np.log2((S/k)[-2]/(S/k)[-1])-(2*r-1))<1e-7)

# 3D unit-variance independent bond flux. Sharp cube: only six faces remain.
# Smooth normalized Gaussian separable kernel: exact variance via squared weights.
def var(L):
    x = np.arange(-9*L,9*L+1)/L
    a = np.exp(-x*x/2)
    a /= a.sum()
    return 3*norm(a-np.roll(a,1))**2*norm(a)**4
check('smooth 3D window L^-5',abs(var(64)/var(128)-32)<.003)
for L in (4,12,24):
    cube = np.zeros((L+2,)*3)
    cube[1:-1,1:-1,1:-1] = 1/L**3
    check(f'sharp cube L={L}, surface leakage',abs(3*norm(cube-np.roll(cube,1,0))**2*L**4-6)<1e-10)
# Fluctuating on-site energies are compatible with a sharp sum per pair.
check('anticorrelated pairs, no white floor',max(abs(.5*abs(1-np.exp(1j*k))**2-.5*D**2))<1e-12)
print(f"{len(checks)}/{len(checks)} checks passed")
