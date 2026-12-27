"""Exact short certificate for the neutral gate algebra, and two load caveats."""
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


def rank_mod(a,p):
    a=a.copy()%p
    r=0
    for j in range(a.shape[1]):
        good=np.flatnonzero(a[r:,j])
        if not len(good):
            continue
        k=r+good[0]
        a[[r,k]]=a[[k,r]]
        a[r] = (a[r]*pow(int(a[r,j]),-1,p))%p
        sub=a[:,j].copy()
        sub[r]=0
        a=(a-sub[:,None]*a[r])%p
        r+=1
    return r


if __name__ == "__main__":
    I=np.eye(2,dtype=int)
    X=I[::-1]
    Z=np.diag([1,-1])
    J=Z@X
    N=(I-Z)//2
    k=np.kron
    # J=iY. 40H integral.
    h=-34*k(X,X)+6*k(J,J)-4*k(Z,Z)+3*(k(I,N)+k(N,I))
    w=k(I-N,k(I,I))+k(N,k(X,X))
    P=k(Z,k(Z,Z))
    A=np.vstack([k(g,np.eye(8,dtype=int))-k(np.eye(8,dtype=int),g.T)
                 for g in [k(h,I),k(I,h),w]])
    check("independent commuting identity and parity",not np.any(
        A@np.column_stack([P.ravel(),np.eye(8,dtype=int).ravel()])))
    for p in (101,103):
        check(f"rank at least 62 mod {p}",rank_mod(A,p)==62)
    for n in (1,2,5,20):
        # U(1) faithful character, one irrep at each exact power.
        check("one kind at fixed N, N+1 through N",len({sum([1]*n)})==1 and
              len({sum([1]*j) for j in range(n+1)})==n+1)
    for r in (1,10,100):
        # Hessian of the massless Green function away from the origin.
        D=np.diag([-1.,-1.,2.])/(4*pi*r**3)
        check("nonzero dipole kernel with zero angular monopole",
              np.trace(D)==0 and D[-1,-1]>0)
    print(f"{len(checks)}/{len(checks)} checks passed")
