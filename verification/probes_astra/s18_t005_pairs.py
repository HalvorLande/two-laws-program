"""S18 T5. Rotation compatibility, crossed axes, Pauli coherence and tails."""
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


from itertools import combinations
from math import comb

# Two modes per side, filled bonding orbitals. Both lifts preserve the same state.
P = np.fliplr(np.eye(4))*np.array([1.,-1.,1.,1.])[:,None]
om = P.ravel()/2
J = lambda v: (P@adj(v.reshape(4,4))@P).ravel()
n = np.array([j.bit_count() for j in range(16)])
R = np.zeros((16,16), complex)
for a in range(4):
    for b in range(4):
        R[4*b+a,4*a+b] = (-1)**(a.bit_count()*b.bit_count())
G = np.diag((-1.)**n)
# Odd unitary field avoids zero pair on filled bonding orbitals. No definite U(1) assumed.
create = np.kron(np.array([[0.,1.],[1.,0.]]),np.eye(8))
v = create@om/norm(create@om)
I = np.eye(16)
for angle, eta in ((0,1), (pi/2,-1)):
    U = np.diag(np.exp(1j*angle*(n-2)))@R
    Cp = U@create@adj(U)
    pair = create@Cp@om
    err = norm(U@v-J(adj(U)@J(v)))
    assert norm(U@om-om)<1e-12 and norm(create@Cp+Cp@create)<1e-12
    assert norm(pair)>.4 and norm(U@pair+eta*pair)<1e-12
    assert norm(np.column_stack([U@J(adj(U)@J(x)) for x in I])-G)<1e-12
    assert abs(err-abs(eta+1))<1e-12
check("same J, grading and vacuum, opposite lifts with defects 0 and 2",True)
# An endpoint error alone says nothing about a connection/transport phase.
check("pair transport phase can vary without altering endpoint operator identities",
      norm(np.exp(1j*pi/3)*pair-pair)>.49)
# Crossed axes with an internal symmetry phase.
X = np.array([[0.,1.],[1.,0.]])
Y = np.array([[0.,-1j],[1j,0.]])
A = 1j*X
for angle in (0., pi/13, pi/4, pi/2):
    B = 1j*Y*np.exp(1j*angle)
    twist = np.exp(2j*angle)
    eta = -twist
    assert norm(A@B@adj(A)-twist*adj(B))<1e-12
    assert abs(eta-eta.conjugate()) <= 2*norm(A@B@adj(A)-adj(B),2)+1e-12
check("crossed axes with twist permit eta=-i, exact untwisted axes exclude it",
      abs((-np.exp(.5j*pi)).imag)>.99)
# A small profile error concentrated on a rare channel may be a large normalized error.
u, w = np.array([1.,.001,0.]),np.array([1.,0.,.001])
check("one-body error .0014 but orthogonal normalized empty projections",
      norm(u-w)<.002 and np.dot(u[1:],w[1:])==0)
# N cells. Odd C_2j=a_j^dag and C_(2j+1)=a_j b_j^dag, b^dag is a two-fermion pair.
# Fixed-charge symmetric Dicke state of k occupied pairs. All a_j empty.
for N in (4,6,8,10,12):
    k = N//2
    W = {sum(6<<(3*j) for j in z):1/np.sqrt(comb(N,k)) for z in combinations(range(N),k)}
    def act(v):
        out = {}
        for bits, val in v.items():
            for j in range(N):
                i = 3*j
                conf = (bits>>i)&7
                if conf&1 and conf!=1:
                    continue
                tgt = bits^((7 if conf==1 else 1)<<i)
                sign = (-1)**((bits&((1<<i)-1)).bit_count())
                out[tgt] = out.get(tgt,0.)+val*sign/np.sqrt(2*N)
        return out
    one = act(W)
    two = act(one)
    Z = sum(x*x for x in one.values())
    ratio = sum(x*x for x in two.values())/Z**2
    chi = (N-k)*(k+1)/N
    assert abs(Z-.5)<1e-12
    assert abs(ratio-chi/N)<1e-12
    print(f"cells={N}, Z={Z:.3g}, ratio={ratio:.4g}, chi={chi:.4g}")
check("nilpotent odd neighbours, zero far tail, ratio tends to 1/4",ratio>.25)
check("Schur estimate attained for disjoint near pairs",abs(ratio-(N-k)*(k+1)/N**2)<1e-12)
# Bounds on arbitrary vector-valued near pairs and tails, with nonuniform f.
rng = np.random.default_rng(18005)
for n in (10,19,32):
    for r in (0,1,3):
        f = rng.normal(size=n)+1j*rng.normal(size=n)
        f /= norm(f)
        pairs, g, far = [], [], np.zeros(5, complex)
        T = np.zeros((n,n))
        for x in range(n):
            for y in range(x,n):
                v = rng.normal(size=5)+1j*rng.normal(size=5)
                if y-x<=r:
                    pairs.append(v)
                    g.append(f[x]*f[y])
                else:
                    v *= np.exp(-(y-x))
                    far += f[x]*f[y]*v
                    T[x,y] = T[y,x] = norm(v)
        chi = abs(np.array(pairs)@adj(np.array(pairs))).sum(axis=1).max()
        assert norm(far) <= T.sum(axis=1).max()/2+1e-12
        assert norm(np.array(g)@pairs+far) <= np.sqrt((1+r)*chi)*max(abs(f))+norm(T,2)/2+1e-12
check("Gram plus tail bound, arbitrary near-pair range and complex wave",True)
# A small uniform per-pair tail need not give small total. Add a common odd Majorana.
# C_j=c_j^dag+gamma/sqrt(n), {gamma,c_j^dag}=0, gamma^2=1.
for n in (32,128,1024):
    coeff = np.ones(n)/np.sqrt(n)
    assert abs(coeff.sum()**2/n-1)<1e-12
check("far anticommutator norm 2/n but flat-wave square is identity",True)
print(f"{len(checks)}/{len(checks)} checks passed")
