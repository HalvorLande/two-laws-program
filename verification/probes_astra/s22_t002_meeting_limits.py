"""Three separate hypotheses: shift symmetry, compact support in time, genuine transfer."""
from math import gcd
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


def ring(n,f):
    # Local controlled phase dependent ONLY on the relative displacement.
    r=np.arange(n)
    o=(r*f)%n
    allowed=set(map(int,o))
    mask=np.array([int(j in allowed) for j in r])
    reach=max(min(j,n-j) for j in allowed)
    assert np.array_equal(mask,np.roll(mask,f))
    return len(allowed),reach


def delay(n):
    # Two mobile position registers with spectator positions. A bit can be
    # broadcast via a reversible local CNOT circuit, then uncomputed.
    # A global parity controls every B bit. Occupied only at x and y.
    def run(x,y,b):
        a = [0]*n
        c = [0]*n
        output = [0]*n
        a[x] = b
        for i in range(1,n):
            a[i] ^= a[i-1]
        c[-1] ^= a[-1]
        for i in range(n-2,-1,-1):
            c[i] ^= c[i+1]
        for i in range(n):
            output[i] ^= c[i]
        for i in range(n-1):
            c[i] ^= c[i+1]
        c[-1] ^= a[-1]
        assert not any(c)
        for i in range(n-1,0,-1):
            a[i] ^= a[i-1]
        return a, output[y]
    return all(run(x,y,b)==([b*int(j==x) for j in range(n)],b)
               for b in [0,1] for x in range(n) for y in range(n))


if __name__=="__main__":
    for n,f in [(7,1),(12,4),(12,12),(30,10)]:
        count,dist=ring(n,f)
        check(f"ring n={n}, shift={f}, orbit={count}, required reach={dist}",
              count==n//gcd(n,f) and dist==gcd(n,f)*(count//2))
    for n in [4,7,13]:
        check("local circuit can relay a bit once time exceeds diameter",delay(n))
    # Momentum registers unchanged. Same controlled flip at every position
    # implemented by local routing and un-routing (not separate-shift invariant midroute).
    I,X=np.eye(2),np.eye(2)[::-1]
    Z=np.diag([1.,-1])
    C=np.kron((I+Z)/2,I)+np.kron((I-Z)/2,X)
    W=np.kron(np.eye(9),C)
    T=np.roll(np.eye(3),1,axis=0)
    check("endpoint commutes with both shifts", all(norm(W@u-u@W)==0 for u in
          (np.kron(np.kron(T,np.eye(3)),np.eye(4)),np.kron(np.kron(np.eye(3),T),np.eye(4)))))
    b=np.kron(np.eye(9),np.kron(I,Z))
    a=np.kron(np.eye(9),np.kron(X,I))
    bt=adj(W)@b@W
    check("endpoint signal",norm(bt@a-a@bt,2)>1.9)
    # Three distinct collinear massless rays exchange energy; one constraint
    # for each independently conserved spin-two charge.
    p=np.array([2,3,2])
    q=np.array([3,1,3])
    D=(q-p)[:,None]*np.array([[1,0,0,1]])
    F=np.array([[1,1,1],[1,2,3]])
    check("three-leg cancellation despite different f",not (F@D).any() and (p!=q).all())
    check("another independent charge can block it",(np.array([1,1,2])@D).any())
    # Degenerate forward spin channels retain arbitrary internal steering.
    # In an equal-mass backscatter, momentum/spin swap intertwines every additive table.
    sw = np.eye(4)[[0,2,1,3]]
    u,v = X+Z,2*Z-X
    check("nonforward permutation intertwines all one-body tables",
          norm(sw@(np.kron(u,I)+np.kron(I,v))-(np.kron(v,I)+np.kron(I,u))@sw)==0)
    print(f"{len(checks)}/{len(checks)} checks passed")
