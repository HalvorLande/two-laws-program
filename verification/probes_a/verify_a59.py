"""A59. Exact finite checks and numerical constant-curvature controls."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import acos, acosh, cos, cosh, sin, sinh, sqrt, prod
import numpy as np


def four_axes():
    count = 0
    for xs in combinations_with_replacement([F(k,3) for k in range(1,10)],4):
        def mean(exponents):
            return sum(prod(x**i for x,i in zip(xs,t))
                       for t in permutations(exponents))/24
        X,Y,Z,D = (mean(p) for p in ((3,1,0,0),(2,2,0,0),(2,1,1,0),(1,1,1,1)))
        a,b,h = (sum(prod(s) for s in combinations(xs,i)) for i in (1,2,3))
        score = 2*b*D - 2*h*D/a + (D/a)**2
        assert D <= Z <= Y <= X
        assert 96*a*a*score-161*a*a*b*D == 12*D*(31*X+31*Y-37*Z-25*D)
        assert (score == F(161,96)*b*D) == (len(set(xs))==1)
        assert score >= F(161,96)*b*D >= F(161,16)*min(xs)**6
        count += 1
    assert count==495
    t = F(231,1472)
    assert F(1,4)*F(-3,4)*F(-7,4)*F(-11,4)+t*F(23,4)==0
    assert 240*t*(120-t)/16**6 == F(611257185,2272037699584)
    print("495 rational quadruples, sharp minimum 161/96, exact quartic gap")


def gram(s):
    a,b,c,d,e,f = s
    return [[a,(a+b-d)/2,(a+c-e)/2],
            [(a+b-d)/2,b,(b+c-f)/2],
            [(a+c-e)/2,(b+c-f)/2,c]]


def quad(g,v):
    return sum(x*y*g[i][j] for i,x in enumerate(v) for j,y in enumerate(v))


def noise():
    for s,v,lim,cost in [([1,1,1,4,4,4],[1,1,1],F(1,4),12),
                         ([1,1,1,4,1,1],[1,1,-1],F(1,6),6)]:
        q0 = quad(gram(list(map(F,s))),v)
        assert q0 == -lim*cost
        for radius in (lim/2,lim):
            grids = [[x+radius*y for x,y in zip(s,z)] for z in product((-1,1),repeat=6)]
            vals = [quad(gram(w),v) for w in grids]
            assert max(vals)==q0+cost*radius
        g = gram(grids[vals.index(0)])
        assert all(sum(x*y for x,y in zip(row,v))==0 for row in g)
        assert all(g[i][i]>0 for i in range(3))
        assert all(g[i][i]*g[j][j] > g[i][j]**2 for i,j in combinations(range(3),2))
        print("Sharp squared-entry radius",lim,"exact boundary Gram rank 2")
    assert abs(np.linalg.eigvalsh(gram([1,1,1,4,1,1]))[0]-(1-sqrt(3))/2)<1e-13


def splits():
    for k in range(-250,3001):
        c = F(k,1000)
        def bound(p):
            return (1+(p-1)*c)/p
        vals = [bound(p)*bound(q) for p,q in ((1,1),(1,2),(1,3),(1,4),(2,2),(2,3))]
        assert min(vals)>0
        assert vals[-1]==(min(vals) if c<=1 else max(vals))
        assert 12*(vals[-1]-vals[3]) == (4*c+1)*(c-1)
        assert 3*(3+4*c)**2-7*(1+2*c)*(5+2*c)==4*(5*c+2)*(c-1)
    print("3,251 exact split and derivative checks")


def limit(r,sphere):
    c = cos(r) if sphere else cosh(r)
    f = acos if sphere else acosh
    return (f(sqrt((1+c)*(1+2*c)/6))/r)**2


def model(r,sphere):
    c = cos(r) if sphere else cosh(r)
    ca,cb = sqrt((1+c)/2),sqrt((1+2*c)/3)
    sa,sb = sqrt(abs(1-ca*ca)),sqrt(abs(1-cb*cb))
    pts = np.array([[ca,sa,0,0],[ca,-sa,0,0],[cb,0,sb,0],
                    [cb,0,-sb/2,sb*sqrt(3)/2],[cb,0,-sb/2,-sb*sqrt(3)/2]])
    sign = 1 if sphere else -1
    g = pts@np.diag([1,sign,sign,sign])@pts.T
    assert np.allclose(g.diagonal(),1)
    fun = np.arccos if sphere else np.arccosh
    edges = fun(g[np.triu_indices(5,1)])**2/r**2
    q = limit(r,sphere)
    assert np.allclose(np.sort(edges),[q]*6+[1]*4,rtol=1e-9,atol=1e-10)
    if not sphere:
        # Same ten distances in flat 4D by lifting the pole group.
        lift = sqrt(q-7/12)
        flat = np.array([[0,0,.5,lift],[0,0,-.5,lift],[1/sqrt(3),0,0,0],
                         [-1/sqrt(12),.5,0,0],[-1/sqrt(12),-.5,0,0]])
        assert np.linalg.matrix_rank(flat[1:]-flat[0])==4
        assert np.allclose([np.sum((x-y)**2) for x,y in combinations(flat,2)],edges)
    return q


def midpoint(t,sphere):
    u = acos(cos(t)**2) if sphere else acosh(cosh(t)**2)
    z = 1-u*u/(2*t*t)
    g = np.array(gram([1,1,1,4,2*(1-z),2*(1-z)]))
    ev = -4*z*z/(1+sqrt(1+8*z*z))
    assert ev<0 and (z>0)==sphere
    assert abs(np.linalg.eigvalsh(g)[0]-ev)<1e-12
    budget = (t/sin(t))**2-1 if sphere else 1-(t/sinh(t))**2
    assert -ev < budget
    return ev,budget


def geometry():
    cut = acos(-.25)
    v = (np.eye(5)-np.ones((5,5))/5)*sqrt(5/4)
    assert np.linalg.matrix_rank(v)==4 and np.allclose(v@v.T,1.25*np.eye(5)-.25)
    print("Spherical cutoff",cut)
    for r in (.01,.1,.25,.5,1,1.5,1.8):
        a,b = model(r,True),model(r,False)
        assert a<7/12<b
        print(f"R/rho {r:.2f}: S3 {a:.9f} H3 {b:.9f}")
        if r<1.5:
            print("midpoint eigenvalues and budgets",midpoint(r,True),midpoint(r,False))
    for margin in (.0001,.001,.01,.05):
        lo,hi=.001,4.
        for _ in range(50):
            t = (lo+hi)/2
            if limit(t,False)<7/12+margin:
                lo = t
            else:
                hi = t
        assert abs(limit(hi,False)-7/12-margin)<1e-11
        print(f"H3 excess {margin:g} reached at {hi:.9f}")
    # Timing-only adaptive records. Two states generate the same response
    # rows, so a common policy cannot separate them by reordering queries.
    q = model(.5,False)
    assert abs(q-7/12-(sqrt(q-7/12))**2)<1e-14
    # Same ten ideal distances, identical conditional bit laws. Cross
    # distances map to response 1 with q, within-group distances with 1/2.
    def transcripts(cross):
        rows = {():1.}
        for _ in range(8):
            after = {}
            for word,m in rows.items():
                p = cross if sum(word)%2==0 else .5
                for bit in (0,1):
                    after[word+(bit,)] = m*(p if bit else 1-p)
            rows = after
        return rows
    h = transcripts(q)
    flat = transcripts(7/12+sqrt(q-7/12)**2)
    assert len(h)==256 and abs(sum(h.values())-1)<1e-12
    assert max(abs(h[w]-flat[w]) for w in h)<1e-13
    print("256 common adaptive response probabilities checked")


if __name__ == "__main__":
    four_axes()
    noise()
    splits()
    geometry()
