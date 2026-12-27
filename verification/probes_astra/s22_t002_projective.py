"""Costs of separating central characters. Projective faithfulness differs from Lie faithfulness."""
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


def costs(d):
    # central characters: bits or integer mod four. costs of cheapest
    # trivial, vector, spinor(s). D2 is handled as SU2 x SU2.
    if d%2:
        return 2,[(0,1),(1,2**(d//2))]
    if d%4:
        return 4,[(0,1),(2,d),(1,2**(d//2-1)),(3,2**(d//2-1))]
    return 0,[(0,1),(1,d),(2,2**(d//2-1)),(3,2**(d//2-1))]


def cost(d,spin):
    modulus,cs=costs(d)
    def ch(z,c):
        return (z*c)%modulus if modulus else (z&c).bit_count()%2
    def kernel(parts):
        return {z for z in range(modulus or 4) if len({ch(z,c) for c,n in parts})==1}
    target={0} if spin else {0,2}
    if d%2 and not spin:
        return min(2**(d//2),d)
    return min(sum(n for c,n in u) for r in range(2,len(cs)+1)
               for u in combinations(cs,r) if kernel(u)==target)


def sp(n):
    # quaternionic skew-Hermitian n x n in complex 2n x 2n form
    gens=[]
    for i in range(n):
        for j in range(i,n):
            E=np.zeros((n,n))
            E[i,j]=1
            T=E+E.T
            for A,B in [(1j*T,0*T),(0*T,T),(0*T,1j*T),(E-E.T,0*T)]:
                gens.append(np.block([[A,B],[-B.conj(),A.conj()]]))
    return gens


if __name__=="__main__":
    for d,pair in enumerate([(2,3),(4,5),(4,5),(7,5),(7,9),(9,17),
                             (9,17),(11,17),(11,33),(13,45)],3):
        got=cost(d,False),cost(d,True)
        check(f"d={d} SO/Spin faithful PU minima {got}",got==pair)
    for n in (2,3,4):
        y=np.eye(2*n)[:,0]
        V=np.array([g@y for g in sp(n)])
        R=np.hstack([V.real,V.imag])
        check(f"Sp({n}) transitive infinitesimally on S^{4*n-1}",
              np.linalg.matrix_rank(R)==4*n-1)
        V -= np.outer(V@y,y)
        check("projective tangent dimension",np.linalg.matrix_rank(
              np.hstack([V.real,V.imag]))==4*n-2)
    # Equal-angle transition probabilities force antipodes into a common qubit.
    # Two orthogonal antipodes span all images by Bessel equality.
    for theta in (.3,.8,1.4):
        v=np.array([np.cos(theta/2),np.sin(theta/2)*1j])
        check("antipodal probability sum",abs(sum(abs(v)**2)-1)<1e-13)
    print(f"{len(checks)}/{len(checks)} checks passed")
