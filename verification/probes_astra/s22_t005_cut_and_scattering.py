"""Separating graph, transfer, and spinless label hypotheses."""
from itertools import combinations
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


if __name__=="__main__":
    # Complete 4-clique in product with independent other cliques.
    # Exact Markov condition for non-touching differences, no pair cut formula.
    s=lambda mask:int(0 < mask < 15)
    touch=lambda x,y:bool(x and y)
    check("clique Markov for separated differences",
          all(touch(a&~b,b&~a) or s(a)+s(b)==s(a|b)+s(a&b)
              for a in range(16) for b in range(16)))
    weights={(i,j):(s(1<<i)+s(1<<j)-s((1<<i)+(1<<j)))/2
             for i,j in combinations(range(4),2)}
    check("GHZ4 singleton cut incompatible with forced pair weights",
          sum(w for (i,j),w in weights.items() if i==0)==1.5 and s(1)==1)
    # Positive matrix-valued spectral weight can have an identically vanishing
    # cross channel. The diagonal propagators still have genuine poles.
    U=np.array([[1.,1.],[1.,-1.]])/np.sqrt(2)
    for q in [.1,1.,10.]:
        G=U@np.diag([1/(q*q+1)]*2)@U.T
        check("degenerate exchange cancellation",G[0,0]>0 and abs(G[0,1])<1e-14)
    # n independent massive denominators can select forward scattering on n bins.
    for n in (3,5,7):
        q2=np.arange(n,dtype=float)
        den=1.+np.arange(n)
        w=np.array([np.prod(-x-q2[1:])/np.prod(np.delete(den-x,i))
                    for i,x in enumerate(den)])
        A=lambda s: np.sum(w/(s+den))
        check(f"signed residues select forward on {n} sampled bins",
              abs(A(0))>.01 and max(abs(A(s)) for s in q2[1:])<1e-8 and abs(A(.4))>1e-6)
    # A projector block constrains the difference of internal labels.
    for n in range(2,6):
        I=np.eye(n)
        W=np.eye(n*n).reshape(n,n,n,n).swapaxes(0,1).reshape(n*n,n*n)
        for sign in (-1,1):
            P=(np.eye(n*n)+sign*W)/2
            B=np.array([((np.kron(E,I)-np.kron(I,E))@P).ravel()
                        for E in np.eye(n*n).reshape(n*n,n,n)])
            check(f"kernel scalar for n={n}, symmetry {sign}",np.linalg.matrix_rank(B)==n*n-1)
    print(f"{len(checks)}/{len(checks)} checks passed")
