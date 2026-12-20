"""A45. Finite checks for leakage, real channels and reset audits."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, log2, prod, sqrt

import numpy as np


pairs = list(combinations(range(3), 2))
terms = [(k, i, v, -1 if v and i == pair[1] else 1)
         for k, pair in enumerate(pairs) for i in pair for v in (0, 1)]
reports = [s for s in product((-1, 1), repeat=3) if prod(s) == -1]


def leakage():
    # Bob and the hidden bit are each independent of the setting.
    joint = {}
    for x, (_, i, _, sign) in enumerate(terms):
        for t, b in product((-1, 1), reports):
            if b[i] * t * sign == 1:
                joint[x, t, b] = F(1, 48)
    assert len(joint) == 48 and sum(joint.values()) == 1
    for x in range(12):
        for t in (-1, 1):
            assert sum(joint.get((x,t,b), 0) for b in reports) == F(1,24)
        for b in reports:
            assert sum(joint.get((x,t,b), 0) for t in (-1,1)) == F(1,48)
    # Explicitly tilt deterministic local tables. Fix Bob=(-1,-1,-1).
    # Alice outputs -a[i]. Under each pair one Charlie choice is free.
    tables = []
    for a, free in product(product((-1,1), repeat=3), repeat=2):
        c = [(a[i], free[k]) if a[i] == a[j] else (free[k], a[i])
             for k, (i,j) in enumerate(pairs)]
        tables.append([int(s*a[i]*c[k][v] == 1) for k,i,v,s in terms])
    assert len(tables) == 64 and all(sum(r)==9 for r in tables)
    assert all(sum(col)==48 for col in zip(*tables))
    pc = (2+sqrt(2))/4
    # Rational targets test both endpoints and the interior exactly.
    for p in [F(3,4), F(17071,20000), F(7,8), F(1)]:
        P = [[(p/9 if win else (1-p)/3)/64 for win in row] for row in tables]
        assert all(sum(row)==F(1,64) for row in P)
        assert all(sum(col)==F(1,12) for col in zip(*P))
        assert sum(q*w for r,t in zip(P,tables) for q,w in zip(r,t))==p
        assert sum(abs(q-F(1,768)) for r in P for q in r)/2 == p-F(3,4)
        info = sum(q*log2(q*768) for r in P for q in r if q)
        assert abs(info-binary_kl(float(p),.75)) < 1e-12
    print("48 collider atoms all win. 64 local tables attain TV and information costs.")
    for cap in [0.5+124*sqrt(2)/504, .5+(1+sqrt(3))/8, .75]:
        print("cap %.9f, TV %.9f, mixture %.9f, bits %.10f" %
              (cap, pc-cap, (pc-cap)/(1-cap), binary_kl(pc,cap)))
    assert 99*1737+2048+89==100*1741
    assert 2*31075**2+2401426==43974**2 and 128*(99*849+1000)+13472==109*100000


def binary_kl(p,q):
    return p*log2(p/q) + ((1-p)*log2((1-p)/(1-q)) if p<1 else 0)


def channels():
    # Work in integer numerators. The three maps have denominator two.
    I = np.eye(2, dtype=int)
    J = np.array([[0,-1],[1,0]])
    Z = np.diag([1,-1])
    X = np.array([[0,1],[1,0]])
    twirl = lambda a: a + J@a@J.T
    replace = lambda a: np.trace(a)*I
    dephase = lambda a: a + Z@a@Z
    eq = np.array_equal
    for x,y,z in product(range(-2,3), repeat=3):
        a = x*I+y*X+z*Z
        assert eq(twirl(a), replace(a))
    assert eq(twirl(J),2*J) and not replace(J).any() and not dephase(J).any()
    assert eq(dephase(Z),2*Z)
    II, JJ = np.kron(I,I), np.kron(J,J)
    omega = II-JJ  # numerator over four
    assert eq(omega@omega, 2*omega) and omega.trace()==4
    for k in range(9):
        # k/8 twirl, remainder complete replacement. Local action identical.
        out = np.kron(k*twirl(I)+(8-k)*replace(I),I) - np.kron(k*twirl(J)+(8-k)*replace(J),J)
        assert eq(out,16*II-2*k*JJ)
        assert F(int((out@JJ).trace()),64) == -F(k,8)
    # Each one-wire marginal dephases. A common control protects J tensor X.
    ZZ, Q = np.kron(Z,Z), np.kron(J,X)
    assert eq(Q.T,-Q) and eq(Q@Q,-II) and eq(ZZ@Q@ZZ.T,Q)
    assert not np.kron(dephase(J),dephase(X)).any()
    bus = np.kron(Q,J)
    rho8 = np.eye(8,dtype=int)-bus
    assert eq(rho8@rho8,2*rho8) and rho8.trace()==8
    ctrl = np.kron(ZZ,I)
    assert eq(ctrl@rho8@ctrl.T,rho8) and (rho8@bus).trace()==-8
    print("Local replacement twins, 9 orientation transmissions and shared-control bypass passed.")
    # An independent source swap can give a perfect Bob sector with mass 1/16.
    # Alice and Charlie are maximally mixed before the report.
    A = [np.kron(Z,I),np.kron(X,I),JJ]
    phi = II.flatten()  # squared norm four
    first = np.outer(phi,phi)
    rest = 4*np.eye(16,dtype=int)-first
    assert np.array_equal(rest@rest,4*rest) and rest.trace()==60
    b = (-1,-1,-1)
    for i,j in pairs:
        u,v = b[i]*A[i]+b[j]*A[j], b[i]*A[i]-b[j]*A[j]
        assert eq(u@u,2*II) and eq(v@v,2*II)
        # sqrt(2) times each CHSH operator has expectation four on normalized phi.
        op = np.kron(b[i]*A[i],u+v)+np.kron(b[j]*A[j],u-v)
        assert phi@op@phi==16 and op.trace()==0
    print("Bob sector scores 6 sqrt(2) inside a fully mixed product state.")


def reference_tests():
    # Scalar sensitivities to each independent skew-block perturbation.
    def axes(n):
        for i,j in combinations(range(n),2):
            a = np.zeros((n,n),dtype=int)
            a[j,i],a[i,j] = 1,-1
            yield a
    J = next(axes(2))
    for d,m in [(2,2),(3,4),(4,4)]:
        coords = list(product(axes(d),axes(m)))
        rows = []
        for A,B in coords:
            j,i = (a.item() for a in np.where(A==1))
            phi = np.zeros(2*d,dtype=int)
            phi[2*i],phi[2*j+1]=1,1
            # The adjoint of the perturbation indexed by C,D takes B to
            # (tr D^T B)/2 times C. phi has squared norm two.
            rows.append([int((phi @ np.kron(C,J) @ phi)*np.sum(D*B))
                         for C,D in coords])
        assert np.array_equal(rows,4*np.eye(len(coords),dtype=int))
    print("Trusted reference response matrices are identities at sizes 1, 18 and 36.")


def vector_bound():
    # Middle-axis sum inversion, in a common Hilbert space.
    vectors = list(product(range(-1,2),repeat=2))
    norm2 = lambda v: sum(x*x for x in v)
    for vs in product(vectors,repeat=3):
        total = tuple(map(sum,zip(*vs)))
        ys = [tuple(t-2*x for t,x in zip(total,v)) for v in vs]
        assert sum(norm2(y) for y in ys)==4*sum(norm2(v) for v in vs)-norm2(total)
        assert min(norm2(y) for y in ys)*3<=4*sum(norm2(v) for v in vs)
    print("729 vector inversions passed.")
    # Verify the triple identity on all ordered triples from a noncommuting
    # family of 4x4 real reflections. Opposite multiplication orders matter.
    eye = np.eye(4,dtype=int)
    vectors = [np.array(v)[:,None] for v in product((-1,0,1),repeat=4)
               if sum(x*x for x in v)==2 and next(x for x in v if x)==1]
    pool = [eye-v@v.T for v in vectors]
    assert len(pool)==12
    for abc in product(pool,repeat=3):
        vs = []
        ts = []
        for i in range(3):
            a,b,c = abc[i],abc[(i+1)%3],abc[(i+2)%3]
            vs.append(a@(b@c+c@b))
            ts.append(b@a@c)
        for v,t in zip(vs,ts):
            x = sum(vs)-2*v
            assert np.array_equal(x+x.T,2*(t+t.T))
    print("1728 ordered real reflection triples passed.")


def audits():
    # Each prefix mask has an accepting complementary suffix unique at its layer.
    tested = 0
    for n in range(1,10):
        full = (1<<n)-1
        layers = [[x for x in range(full+1) if x.bit_count()==k] for k in range(n+1)]
        for k,layer in enumerate(layers):
            assert len(layer)==comb(n,k)
            for x,y in product(layer,repeat=2):
                suffix = full ^ x
                assert ((y|suffix)==full) == (x==y)
                tested += 1
    n,deadline = 32,8
    lanes = (n+deadline-1)//deadline
    assert (lanes-1)*deadline<n<=lanes*deadline
    peak = max(comb(n,k)+int(k>=2) for k in range(0,n+1,lanes))
    assert peak==601080391 and (peak-1).bit_length()==30
    print(tested,"subset-pair checks. 32 ports, 8 slots, 4 lanes, 30 persistent bits.")


if __name__ == "__main__":
    leakage()
    channels()
    reference_tests()
    vector_bound()
    audits()
