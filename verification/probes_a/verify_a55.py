"""A55. Exact finite audits of the orbit bound, group characters and routing controls."""
from itertools import permutations, product, combinations
from fractions import Fraction as Q
import numpy as np


def parity(p):
    return (-1)**sum(i>j for i,j in combinations(p,2))


def proper(d):
    for p in permutations(range(d)):
        for signs in product((-1,1),repeat=d):
            if parity(p)*np.prod(signs)==1:
                yield p,signs,np.eye(d,dtype=int)[:,p]*np.array(signs)


def det4(m):
    # Determinants in parallel, using only small signed integers.
    return sum(parity(p)*np.prod(m[:,range(4),p],axis=1) for p in permutations(range(4)))


def orbit():
    I = np.eye(4,dtype=np.int64)
    X = np.vstack((2*I,-2*I,np.array(list(product((-1,1),repeat=4)))))
    assert len(set(map(tuple,X)))==24
    assert np.all(np.diag(X@X.T)==4)
    # Polar vertices via Cramer on four active inequalities X u <= 2.
    A = X[np.array(list(combinations(range(24),4)))]
    det = det4(A)
    A,det = A[det!=0],det[det!=0]
    nums = []
    for k in range(4):
        B = A.copy()
        B[:,:,k] = 2
        nums.append(det4(B))
    N = np.array(nums).T*np.sign(det)[:,None]
    D = abs(det)
    ok = (N@X.T<=2*D[:,None]).all(axis=1)
    N,D = N[ok],D[ok]
    assert np.all(N%D[:,None]==0)
    polar = set(map(tuple,N//D[:,None]))
    assert polar=={x for x in product((-1,0,1),repeat=4) if sum(t*t for t in x)==2}
    assert len(polar)==24
    for axis in polar:
        v = np.array(axis)
        H = 2*I-np.outer(v,v)
        assert np.array_equal(H@H,2*H) and np.trace(H)==6
        assert np.max(abs(X@H@X.T-2*X@X.T))==4  # units 1/8
    assert np.max(abs(X@np.ones((4,4),dtype=int)@X.T))==16  # B56, units 1/16
    orbits = [{tuple(g@v) for _,_,g in proper(4)} for v in (X[0],X[8])]
    assert list(map(len,orbits))==[8,16] and orbits[0]|orbits[1]==set(map(tuple,X))
    print("24 vertices, 24 polar vertices with squared norm 2, 24 sharp projections at 1/2")


def characters():
    # Realize both three-dimensional blocks of exterior square by Hodge projection.
    pairs = list(combinations(range(4),2))
    star = np.zeros((6,6),dtype=int)
    for i,p in enumerate(pairs):
        q = tuple(j for j in range(4) if j not in p)
        star[pairs.index(q),i] = parity(p+q)
    assert np.array_equal(star@star,np.eye(6,dtype=int))
    def wedge(p,s):
        a = np.zeros((6,6),dtype=int)
        for k,(i,j) in enumerate(pairs):
            q = (p[i],p[j])
            a[pairs.index(tuple(sorted(q))),k] = parity(q)*s[i]*s[j]
        return a
    G = list(proper(4))
    Ch = []
    labels = set()
    for p,s,g in G:
        W = wedge(p,s)
        assert np.array_equal(W@star,star@W)
        a,b = int(W.trace()),int((W@star).trace())
        assert (a-b)%2==0
        plus,minus = (a+b)//2,(a-b)//2
        perm = parity(p)
        standard = sum(i==j for i,j in enumerate(p))-1
        fixed_partitions = 0
        for j in (1,2,3):
            fixed_partitions += ({p[0],p[j]} in ({0,j},set(range(4))-{0,j}))
        ch = (1,perm,fixed_partitions-1,standard,standard*perm,
              plus,plus*perm,minus,minus*perm)
        Ch.append(ch)
        if p==(0,1,2,3):
            labels.update(tuple(s[j] for j in sub) for sub in [(0,1,2)])
        if np.array_equal(g,-np.eye(4)):
            assert ch==(1,1,2,3,3,3,3,3,3)
    Ch = np.array(Ch,dtype=int)
    assert len(labels)==8 and len(G)==192
    assert np.array_equal(Ch.T@Ch,192*np.eye(9,dtype=int))
    assert np.array_equal(np.sum(Ch==np.array([1,1,2,3,3,3,3,3,3]),axis=0),
                          [192,96,32,8,8,8,8,8,8])
    # Label orbits of even flips, subset modulo complement.
    def rep(c):
        return min(tuple(c),tuple(1-i for i in c))
    orbits = {frozenset(rep([c[j] for j in p]) for p in permutations(range(4)))
              for c in product((0,1),repeat=4)}
    assert sorted(len(o) for o in orbits)==[1,3,4]
    assert all((sum(v)%2==1)==(len(o)==4) for o in orbits for v in o)
    print("192 rotations, flip orbits 1+3+4, 9 orthonormal characters, kernel sizes",
          (Ch==[1,1,2,3,3,3,3,3,3]).sum(axis=0).tolist())


def shift_controls():
    # Order five plane rotations represented symbolically by integers mod 5.
    for d in (3,4):
        G = list(proper(d))
        E = np.eye(d,dtype=int)
        # g acts on exponents. The corresponding real action permutes
        # 2-planes and reflects a plane on a minus sign.
        for p,s,g in G:
            for i in range(d):
                assert np.array_equal((g@E[i])%5,(s[i]*E[p[i]])%5)
        # All non-real Fourier label orbits for this finite torus.
        unseen = set(product(range(5),repeat=d))-{(0,)*d}
        sizes = []
        while unseen:
            a = np.array(next(iter(unseen)))
            orb = {tuple((k*g@a)%5) for _,_,g in G for k in (1,-1)}
            unseen -= orb
            sizes.append(len(orb))
        assert min(sizes)==2*d
        print(f"D={d}: smallest signed real frequency orbit on period 5 is {min(sizes)}")
    # Commuting order-two half turns on a 3D carrier lose the sense of a shift.
    half = [2*np.outer(x,x)-np.eye(3,dtype=int) for x in np.eye(3,dtype=int)]
    for p,s,g in proper(3):
        for i,t in enumerate(half):
            assert np.array_equal(t@t,np.eye(3,dtype=int))
            assert np.array_equal(g@t@g.T,half[p[i]])
            assert all(np.array_equal(t@z,z@t) for z in half)


def audit():
    def K(p):
        return sum(Q(i*j,2)*p(i,j) for i,j in product((1,-1),repeat=2))
    for h in (-1,1):
        assert K(lambda i,j: Q(1+h,2))==0
        assert K(lambda i,j: Q(1+h*i*j,2))==h
    # The cyclic coordinate word is a constructive clock schedule.
    for b in range(2,7):
        deltas = []
        for cap in range(1,5):
            ticks = {}
            for d in range(1,5):
                steps = b**(12//d)-1
                k = min(cap,d)
                n = d*steps
                ticks[d] = (n+k-1)//k
                assert n<=k*ticks[d] and k*(ticks[d]-1)<n
                assert all(len({(s+i)%d for i in range(k)})==k for s in range(d))
            deltas.append(ticks[3]-ticks[4])
        if b==2:
            assert deltas==[17,9,5,8]
        if b==5:
            assert deltas[2]==458 and 458>100+50*4*Q(2,3)
    print("signed four-probability spoof ±1, constant tag 0, clock switches and worst-cost margin OK")


if __name__ == "__main__":
    audit()
    orbit()
    characters()
    shift_controls()
