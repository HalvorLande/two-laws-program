"""A34. Exact small-integer controls, no sampling. Run with assertions enabled."""
from collections import Counter
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Assertions are required")


def handshake():
    # Brute force all nonempty set-valued messages for 00,01,10,11.
    # A common raw transcript has no fixed word under complement.
    results = []
    for q in (2,4):
        sets = [frozenset(i for i in range(q) if mask >> i & 1)
                for mask in range(1,1 << q)]
        flip = {s:frozenset(i ^ (q-1) for i in s) for s in sets}
        valid = []
        for a,b,c in product(sets,repeat=3):  # 00, 01=10, 11
            if a & b or b & c or flip[a]!=c or flip[b]!=b:
                continue
            valid.append((a,b,c))
        results.append(len(valid))
    assert results[0] == 0 < results[1]
    print("Anonymous decodable menus, one/two raw bits:", results)
    for t in range(1,8):
        n = 1<<t
        for x,y,r in product(range(n),range(n),(0,1)):
            mask = r*(n-1)
            msg = (r,x^y^mask)
            assert (msg[1]^mask^x, msg[1]^mask^y) == (y,x)
            assert ((1-r),(x^(n-1))^(y^(n-1))^((1-r)*(n-1))) == (1-r,msg[1]^(n-1))
    # Anonymous shared cell with a FIXED output under complement.
    for x,y in product(range(2),repeat=2):
        s = x+y
        assert s-x==y and s-y==x and (1-x)+(1-y)==2-s
    # Two live writers share a three-slot medium. Reserving the spare
    # slot displaces no writes. Saturation is a different assumption.
    assert [min(2,3-b) for b in (0,1)] == [2,2]
    assert [min(2,2-b) for b in (0,1)] == [2,1]


# All complex entries below are Gaussian integers. No tolerance tests.
def star(a):
    return [[z.conjugate() for z in row] for row in zip(*a)]


def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def outer(x,y):
    return [[a*b.conjugate() for b in y] for a in x]


def tensor(x,y):
    return [a*b for a in x for b in y]


def pair(x,y):
    return sum(a.conjugate()*b for a,b in zip(x,y))


def basis(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def probes(n):
    e = basis(n)
    return e + [[a+phase*b for a,b in zip(e[i],e[j])]
                for i,j in combinations(range(n),2) for phase in (1,1j)]


def partial(w,n):
    # Transpose Bob within each block.
    return [[w[i-i%n+j%n][j-j%n+i%n] for j in range(len(w))] for i in range(len(w))]


def controlled(w,m,n,phase):
    v = [1]*(m*n-1)+[phase]
    return [[v[i]*a*v[j].conjugate() for j,a in enumerate(row)] for i,row in enumerate(w)]


def calibration():
    for m,n in ((2,2),(2,3),(3,2),(3,3)):
        anchors = [tensor(a,b) for a,b in product(basis(m),probes(n))]
        anchors += [tensor(a,b) for a,b in product(probes(m)[m:],basis(n))]
        assert len(anchors)==m*n*(m+n-1)
        # A transpose-twisted model agrees at the real phase and
        # disagrees at the quarter turn on an axis-anchored probe.
        mismatch = []
        for phase in (-1,1j):
            def differ(z):
                w = outer(z,z)
                return controlled(w,m,n,phase) != partial(
                    controlled(partial(w,n),m,n,phase),n)
            mismatch.append(sum(map(differ,anchors)))
        assert mismatch[0]==0 < mismatch[1]
        print(f"{m}x{n}: {len(anchors)} anchor probes, twist differences (-1,i) {mismatch}")
        # In a two-dimensional slice where phases differ, the mixed
        # coefficients are fixed by diagonal data. Nonzero minors.
        for phase in (1j,-1j):
            for u,v in product((1,2,3),repeat=2):
                det = u*v*(phase.conjugate()-phase)
                assert det != 0
        # With a real phase no such separation occurs.
        assert (-1).conjugate()-(-1)==0

    # Sufficient product positivity is strictly weaker than positivity.
    phi = [1,0,0,1]
    swap = partial(outer(phi,phi),2)
    for a,b in product(probes(2),repeat=2):
        z = tensor(a,b)
        assert pair(z,[sum(u*v for u,v in zip(row,z)) for row in swap]) == pair(a,b)*pair(b,a)
    anti = [0,1,-1,0]
    assert pair(anti,[sum(u*v for u,v in zip(row,anti)) for row in swap]) == -2


def modular_rank(rows):
    # Map Gaussian integers into F5 via i -> 2. Full rank here is
    # a lower bound on rank in characteristic zero.
    base = {}
    for row in rows:
        r = [(int(z.real)+2*int(z.imag))%5 for z in row]
        for j in range(len(r)):
            x = r[j]
            if x:
                if j not in base:
                    base[j] = [(v*pow(x,-1,5))%5 for v in r]
                    break
                r = [(v-x*w)%5 for v,w in zip(r,base[j])]
    return len(base)


def offblock():
    # Homogeneous conditions on an arbitrary complex off-diagonal block.
    # Equal diagonals and vanishing compressions to u-perp and v-perp.
    for n in range(2,7):
        for phase in (-1,1j):
            equations = [tensor(z,z) for z in basis(n)]
            for p in (1,phase):
                unit = [1]*(n-1)+[p]
                ker = [e[:-1]+[-p] for e in basis(n)[:-1]]
                assert all(pair(unit,z)==0 for z in ker)
                equations += [tensor([z.conjugate() for z in a],b)
                              for a,b in product(ker,repeat=2)]
            rank = modular_rank(equations)
            assert rank == n*n - int(phase==-1)
    print("Off-block equations n=2..6: full rank at i, one missing direction at -1.")


def synthesis():
    # U = diag(1,...,i). Squaring gives a single-cell sign.
    # R = [[3,-4],[4,3]] / 5 on Bob's last pair. S R S R^-1
    # cancels on all but the selected row and implements R^-2 there.
    for m,n in ((2,2),(2,3),(3,3)):
        d = m*n
        sign = basis(d)
        sign[-1][-1] = 1j**2
        r = [[5*x for x in row] for row in basis(d)]
        for j in range(n-2,d,n):
            r[j][j:j+2] = [3,-4]
            r[j+1][j:j+2] = [4,3]
        word = mm(mm(mm(sign,r),sign),star(r))
        expected = [[25*x for x in row] for row in basis(d)]
        expected[-2][-2:] = [-7,24]
        expected[-1][-2:] = [-24,-7]
        assert word == expected
    print("Conditional rotation word isolated exactly on a single pair.")


# Coordinates 0..2 Alice, 3..5 Bob, 6..14 correlations.
def corr(i,j):
    return 6+3*i+j


def generator(p,q,mu,nu):
    # F_pq=mu, G_qp=nu. Cross product with axis p or q.
    out = [[0]*15 for _ in range(15)]
    for t,s in ((1,1),(2,-1)):
        i,j = (p+t)%3,(p-t)%3
        out[j][corr(i,q)] = out[corr(j,q)][i] = s*mu
        i,j = (q+t)%3,(q-t)%3
        out[3+j][corr(p,i)] = out[corr(p,j)][3+i] = s*nu
    return out


def generator_test():
    axes = range(3)
    signs = [u for u in product((-1,1),repeat=3) if u[0]*u[1]*u[2]==1]
    # Symmetric under double antisymmetry, skew under reversibility:
    # no residual correlation-to-correlation block. Test dimensions.
    rows = []
    for i,j,k,l in product(axes,repeat=4):
        idx = lambda a,b,c,d: 27*a+9*b+3*c+d
        for pos in ((i,l,k,j),(k,j,i,l),(k,l,i,j)):
            row = [0]*81
            row[idx(i,j,k,l)] += 1
            row[idx(*pos)] += 1
            rows.append(row)
    assert modular_rank(rows) == 81
    # Each double-flip character filters one paired entry of F and G.
    for p,q,r,s in product(axes,repeat=4):
        v = sum(a[p]*b[q]*a[r]*b[s] for a,b in product(signs, repeat=2))
        assert v == 16*int((p,q)==(r,s))
    # Equal x readouts at the product xx force equal curvatures.
    for mu,nu in product(range(-3,4),repeat=2):
        g = generator(2,2,mu,nu)
        start = [int(i in (0,3,corr(0,0))) for i in range(15)]
        deriv = [[sum(a*b for a,b in zip(row,start))] for row in g]
        second = [x[0] for x in mm(g,deriv)]
        assert (second[0],second[3],second[corr(0,0)]) == (-mu*mu,-nu*nu,0)
        assert (second[0]==second[3]) == (mu==nu or mu==-nu)
    # Closure of the nine couplings. Modular rank gives 15 independent
    # generators. Check the opposite convention by Bob's Y reflection.
    refl = [1,-1,1]
    diag = [1]*3 + refl + refl*3
    for sign in (-1,1):
        generators = [generator(p,q,1,sign) for p,q in product(axes,repeat=2)]
        def flat(g):
            return [x for row in g for x in row]
        span = [flat(g) for g in generators]
        for g,h in combinations(generators,2):
            span.append([x-y for x,y in zip(flat(mm(g,h)),flat(mm(h,g)))])
        assert modular_rank(span)==15
    for p,q in product(axes,repeat=2):
        plus,minus = generator(p,q,1,1),generator(p,q,1,-1)
        assert all(plus[i][j]*diag[i]*diag[j] == refl[q]*minus[i][j]
                   for i,j in product(range(15),repeat=2))
    print("Ball pair: residual rank 81/81, nine sign projections, 15 directions per orientation.")


def residual_memory():
    # Retain two uniform Z4 inputs. Any two outputs are uniform,
    # yet the third is entirely fixed by the first two.
    triples = [(a,b,(a+b)%4) for a,b in product(range(4),repeat=2)]
    for i,j in combinations(range(3),2):
        assert Counter((t[i],t[j]) for t in triples) == Counter(product(range(4),repeat=2))
    assert triples.count((0,0,0)) == 1 and len(triples)==16
    print("Pairwise reset control: P(000)=1/16, independent product 1/64.")


if __name__=="__main__":
    handshake()
    calibration()
    offblock()
    synthesis()
    generator_test()
    residual_memory()
