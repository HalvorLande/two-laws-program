"""Finite operational witness for transfer, storage and copying of a classical label.
No vacuum, Lorentz invariance, gravitational UV completion or endogenous controls inferred.
"""
from functools import reduce
from scipy.linalg import expm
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
X = np.array([[0.,1],[1,0]])
Y = np.array([[0.,-1j],[1j,0.]])
Z = np.diag([1.,-1])
N = (I-Z)/2
kron = lambda *ops: reduce(np.kron,ops)
P = kron(Z,Z)
H = -.85*kron(X,X) - .15*kron(Y,Y) - .1*P + .075*(kron(N,I)+kron(I,N))
swap = (np.eye(4)+kron(X,X)+kron(Y,Y)+P)/2
write = kron(I-N,I,I)+kron(N,X,X)


def act(v, gate, sites):
    rest = [i for i in range(6) if i not in sites]
    order = sites+rest
    x = v.reshape((2,)*6).transpose(order).reshape(2**len(sites),-1)
    return (gate@x).reshape((2,)*6).transpose(np.argsort(order)).reshape(-1)


def marginal(v, sites):
    order = sites+[i for i in range(6) if i not in sites]
    a = v.reshape((2,)*6).transpose(order).reshape(2**len(sites),-1)
    return a@adj(a)


if __name__ == "__main__":
    basis = [kron(s,I) for s in (X,Y,Z)]+[kron(I,s) for s in (X,Y,Z)]
    B = np.column_stack([(H@q-q@H).ravel() for q in basis])
    check("no traceless additive single-site generator for this allowed gate family",
          np.linalg.matrix_rank(B)==6 and norm(P@H-H@P)==0)
    check("copy unitary and parity even",norm(write@write-np.eye(8))==0 and
          norm(write@kron(Z,Z,Z)-kron(Z,Z,Z)@write)==0)
    for gate in (write,swap):
        check("continuous local interpolation",
              norm(expm(-.5j*pi*(np.eye(len(gate))-gate))-gate)<1e-12)
    # Local classical bit |00> or |11> passes from first pair to last, via middle.
    results = []
    for b in (0,1):
        v = np.eye(64)[48*b]
        v = act(v,write,[1,2,3])
        v = act(v,write,[3,4,5])
        check(f"three equal records of {b}",abs(v[63*b])==1)
        for left in (0,2,4):
            v = act(v,expm(-1j*12345*P),[left,left+1])
        check("phase storage",abs(abs(v[63*b])-1)<1e-10)
        results.append(marginal(v,[4,5]))
    check("perfect readout",norm(results[0]-results[1],ord="nuc")>1.999999)
    v = act(np.eye(64)[48],swap,[1,2])
    check("single-step strict locality",norm(marginal(v,[4,5])-np.diag([1,0,0,0]))==0)
    # Opposite-site density commutator for a range-one Hamiltonian on T3's ring.
    c = (X+1j*Y)/2
    a = [kron(*([Z]*i+[c]+[I]*(5-i))) for i in range(6)]
    n = [adj(u)@u for u in a]
    h = np.zeros((64,64),complex)
    for i,u in enumerate(a):
        j=(i+1)%6
        term = -adj(u)@a[j]+.7*u@a[j]
        h += term+adj(term)+.35*n[i]-.4*n[i]@n[j]
    for t in (.025,.05,.1):
        u = expm(-1j*t*h)
        y = adj(u)@n[3]@u
        signal = norm(n[0]@y-y@n[0])
        print(t,signal)
        check("tiny but nonzero outside nominal cone",1e-9<signal<.05)
    for phi in (pi/2,pi):
        mat = np.diag(np.ones(3),1).astype(complex)
        mat[3,0] = np.exp(1j*phi)
        check("plaquette spectrum",np.allclose(np.linalg.eigvalsh(mat+adj(mat)),
              np.sort(2*np.cos((phi+2*pi*np.arange(4))/4))))
    print(f"{len(checks)}/{len(checks)} checks passed")
