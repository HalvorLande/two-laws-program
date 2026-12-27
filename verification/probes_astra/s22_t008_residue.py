"""Single-pole forward residues, transverse light and cross-channel cancellations."""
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


def em(p,e,q,f,G):
    F=np.outer(p,e)-np.outer(e,p)
    H=np.outer(q,f)-np.outer(f,q)
    return -(F@G@H.T+H@G@F.T)+.5*G*np.sum(F*(G@H@G))


def residue(p,q,G):
    D=len(p)
    return 4*((p@G@q)**2-(p@G@p)*(q@G@q)/(D-2))


if __name__=="__main__":
    for d in range(3,9):
        I=np.eye(d+1)
        G=np.diag([1]+[-1]*d)
        p=I[0]+I[1]
        q=I[0]-I[1]
        for i in range(2,d+1):
            for j in range(2,d+1):
                T=em(p,I[i],p,I[j],G)
                assert np.allclose(T,2*(i==j)*np.outer(p,p))
        check(f"Maxwell forward tensor diagonal d={d}",residue(p,q,G)==16)
        check("parallel rays exceptional",residue(p,p,G)==0)
        t=.05
        out=I[0]+np.cos(t)*I[1]+np.sin(t)*I[2]
        T=em(p,I[2],out,np.cos(t)*I[2]-np.sin(t)*I[1],G)
        check("Maxwell conserved off-forward",norm((p-out)@G@T)<1.e-11)
        a,b=2*I[0],3*I[0]
        check("rest residue positive yet fixed elastic channel at threshold has no angle",
              residue(a,b,G)>0 and np.isclose(((a+b)@G@(a+b))-(2+3)**2,0))
    # A common pole in a particular basis need not survive projection.
    V=np.array([[1,1],[1,-1]],float)
    check("shared nonzero entries, zero cross residue",np.all(V!=0) and (V@V.T)[0,1]==0)
    W=V@V.T/np.sqrt(2)
    check("same physics in disjoint basis",norm(V@V.T-W@W.T)<1e-12 and W[0,1]==0)
    # Positive-residue vectors with coupling equality on every nonzero Gram edge.
    R=np.array([[1,1,0],[1,1,0],[0,0,1],[2,-2,0],[0,0,0]])
    check("distinct interacting vectors orthogonal",
          all(np.array_equal(x,y) or x@y==0 for x,y in combinations(R,2)))
    # Lower-spin polynomials cannot cancel a genuine quadratic on an interval.
    for x in [0.,1.,20.]:
        z=x+np.arange(3)
        check("second difference isolates spin-two coefficient",np.diff(4*z*z+3*z-7,2)[0]==8)
    print(f"{len(checks)}/{len(checks)} checks passed")
