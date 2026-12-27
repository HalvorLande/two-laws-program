"""S23 T8. Short ties and slow motion despite vanishing thermodynamic floor."""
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


def local(M,j,N):
    return np.kron(np.eye(2**j),np.kron(M,np.eye(2**(N-j-1))))


def product(phi,N):
    v=np.array([1.])
    for _ in range(N):
        v=np.kron(v,phi)
    return v


X=np.array([[0.,1.],[1.,0.]])
Z=np.diag([1.,-1.])
Y=1j*X@Z
for N in (3,5,7):
    eps=1/N
    x,z=([local(M,j,N) for j in range(N)] for M in (X,Z))
    ops=np.array([x[i]@z[(i+1)%N]-z[i]@x[(i+1)%N]+eps*x[i] for i in range(N)])
    H=ops.sum(axis=0)
    k=2*pi*np.arange(N)/N
    v=product([1.,0.],N)
    pk=norm(np.fft.fft(ops@v,axis=0),axis=1)**2/N
    check(f'N={N} exact initial spectrum',max(abs(pk-eps**2-(1+eps)*4*np.sin(k/2)**2))<1e-12)
    allY=sum(local(Y,j,N) for j in range(N))
    check('local speed saturates',abs(2*abs(np.vdot(H@v,allY@v).imag)/N-2*eps)<1e-12)
    for theta in (.2,.4,pi/2):
        state=product(np.array([np.cos(theta),-1j*np.sin(theta)]),N)
        assert norm(H@state-eps*sum(x)@state)<1e-12
    w,U=np.linalg.eigh(H)
    end=U@(np.exp(-1j*w*N*pi/2)*(adj(U)@v))
    check(f'N={N} orthogonal product at pi*N/2',abs(abs(end[-1])-1)<1e-12)
# Even period two: one-place Robertson bound fails if translated derivatives differ.
H=np.kron(X,np.eye(2))+np.kron(np.eye(2),X)
psi=np.kron([1.,0.],[0.,1.])
A=np.kron(Y,np.eye(2))
B=np.kron(np.eye(2),Y)
check('one-site derivatives can cancel',abs(np.vdot(H@psi,(A+B)@psi))<1e-12 and abs(np.vdot(H@psi,A@psi))==1)
# Here the global bound controls the average only. Rotate X on even sites,
# let odd sites have generator zero. Same product input; S_H=.5, S_A=1.
H=np.kron(X,np.eye(2))
psi=np.kron([1.,0.],[1.,0.])
check('cell-average cannot be assigned to a single sublattice',
      abs(np.vdot(H@psi,A@psi))>norm(H@psi)*norm((A+B)@psi)/2)
# At the next moment a sharp time-dependent generator need not stay sharp.
v=np.array([1.,0.])
check('initially sharp then driven',norm(Z@v-v)==0 and abs(v@X@v)==0)
# h_i has support span 3 but only two occupied sites. N=4 aliases the two offsets.
for n in (4,5,6):
    h=sum(local(X,i,n)@local(X,(i+2)%n,n) for i in range(n))
    check(f'span matters N={n}',abs(norm(h[:,0])**2/n-(2 if n==4 else 1))<1e-12)
print(f"{len(checks)}/{len(checks)} checks passed")
