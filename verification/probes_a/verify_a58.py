"""A58. Exact echo, drift, and ranging checks. Python standard library."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb


def elementary(xs, n=6):
    e = [1]+[0]*n
    for x in xs:
        for j in range(n, 0, -1):
            e[j] += x*e[j-1]
    return e


def powers(e, n=8):
    p = [0]
    for j in range(1, n+1):
        p.append(sum((-1)**(i-1)*e[i]*(j if i == j else p[j-i])
                     for i in range(1, min(j+1,len(e)))))
    return p


def echoes(p):
    # Dimensionless weights x=16*c. W has neighbor weights x and no diagonal.
    w = [1,0,2*p[2],0,12*p[2]**2-6*p[4],0,
         120*p[2]**3-180*p[2]*p[4]+80*p[6],0,
         1680*p[2]**4-5040*p[2]**2*p[4]+1260*p[4]**2+4480*p[2]*p[6]-2310*p[8]]
    prev = cur = [F(1)]+[F(0)]*8
    r = [F(1)]
    for _ in range(8):
        prev,cur = cur, [(2-F(p[1],8))*cur[i]-prev[i]+(cur[i-1]/16 if i else 0)
                         for i in range(9)]
        r.append(sum(a*b for a,b in zip(cur,w)))
    return r


class I:
    """Rational closed intervals. Endpoints are never rounded."""
    def __init__(self,l,h=None):
        self.l,self.h = F(l), F(l if h is None else h)
        assert self.l <= self.h

    def __neg__(self):
        return I(-self.h,-self.l)

    def __add__(self,b):
        b = box(b)
        return I(self.l+b.l,self.h+b.h)

    __radd__ = __add__

    def __sub__(self,b):
        return self+(-b)

    def __rsub__(self,b):
        return -self+b

    def __mul__(self,b):
        b = box(b)
        v = [x*y for x,y in product((self.l,self.h),(b.l,b.h))]
        return I(min(v),max(v))

    __rmul__ = __mul__

    def __truediv__(self,b):
        b = box(b)
        assert b.l > 0
        return self*I(1/b.h,1/b.l)

    def __pow__(self,k):
        z = I(1)
        for _ in range(k):
            z = z*self
        return z


def box(x):
    return x if isinstance(x,I) else I(x)


def invert(r, noise=F(0)):
    # Common exact r0. All other readings may drift independently.
    y = [I(1)]+[I(t-noise,t+noise) for t in r[1:]]
    a = 8*(1-y[1])
    row = [I(1)]
    w = [I(1)]
    for j in range(1,len(r)):
        nxt = [I(0) for _ in range(j+1)]
        for i,v in enumerate(row):
            nxt[i] += (2*a-32)*v
            nxt[i+1] += 16*v
            nxt[max(0,i-1)] += 16*v
        row = nxt
        w.append(sum(z*t for z,t in zip(row,y)))
    m = w[2]/2
    n = (12*m**2-w[4])/6
    o = (w[6]-120*m**3+180*m*n)/80
    b = (a**2-m)/2
    E2 = (m**2-n)/2
    E3 = (m**3-3*m*n+2*o)/6
    score = ((b**2-E2)/(2*a))**2-E3
    if len(r) < 9:
        return score
    u = (1680*m**4-5040*m**2*n+1260*n**2+4480*m*o-w[8])/2310
    return score,(m,n,o,u)


def estimate(ms):
    a,b,c,d = ms
    return (a*a*d-2*a*b*c+b**3)/(b*d-c*c)


def algebra():
    count = 0
    for dim in range(1,9):
        for xs in combinations_with_replacement(range(1,5),dim):
            count += 1
            e = elementary(xs)
            _,a,b,c,d,h,j = e
            E = elementary([x*x for x in xs])
            assert E[2] == b*b-2*a*c+2*d
            assert E[3] == c*c-2*b*d+2*a*h-2*j
            score = F(b*b-E[2],2*a)**2-E[3]
            assert a*b >= 3*c and 2*b*d >= 5*a*h
            assert 15*a*a*score == (8*a*a*b*d+10*a*d*(a*b-3*c)
                                     +6*a*a*(2*b*d-5*a*h)+15*d*d+30*a*a*j)
            assert (score > 0) == (dim >= 4)
    # Coefficient proof by overlap sizes of the two index subsets.
    for overlap in (0,1,2):
        left = 2*comb(6-2*overlap,2-overlap)
        right = 5*comb(6-2*overlap,1-overlap) if overlap < 2 else 0
        assert left >= right
    assert count == 494
    print("494 positive multisets, all support sizes 1..8 and overlap coefficients checked")


def checks():
    p = powers(elementary([1,1,1,3],8))
    r = echoes(p)
    base = echoes(powers(elementary([2,2,2],8)))
    assert base[:4] == r[:4] and base[4]-r[4] == F(27,8192)
    s,ms = invert(r)
    assert [x.l for x in ms] == [12,84,732,6564]
    assert all(x.l == x.h for x in ms)
    assert estimate(ms).l == 4 and s.l > 0
    assert 3456*6-5535*12+2449*84-389*732+19*6564 == 0
    for x in range(10):
        assert x*(x-1)**2*(x-3)**2*(19*x**3+152*x**2+409*x+384) == (
            3456*x-5535*x**2+2449*x**4-389*x**6+19*x**8)
    eps8 = F(7776,234)*F(2310,16**8)
    shifted = r.copy()
    shifted[8] += eps8
    assert estimate(invert(shifted)[1]).l == F(9,2)
    print("r8 perturbation to two-node D=4.5:",eps8,float(eps8))
    t = F(231,1472)
    def f(x):
        return x*(x-1)*(x-2)*(x-3)+t*(6-x)
    assert f(F(1,4)) == 0
    grid = [0,F(2,5),1,F(5,2),3]
    assert all(f(x)*f(y)<0 for x,y in zip(grid,grid[1:]))
    hard = echoes(powers([1,6,11,6+t,6*t]))
    ordinary = echoes(powers([1,6,11,6]))
    assert ordinary[:6] == hard[:6]
    gap = ordinary[6]-hard[6]
    assert gap == F(240,16**6)*t*(120-t)
    print("Sixth gap",gap,float(gap),"radius",float(gap/2))
    assert invert(ordinary[:7]).l == 0
    assert invert(ordinary[:7],F(1,10**8)).h < F(16,5)
    for name,y in [('simple',r),('hard',hard)]:
        for k in range(3,15):
            rad = F(1,10**k)
            low = invert(y[:7],rad).l
            if low>0:
                assert k == 7
                print(name,"score",float(invert(y[:7]).l),"certified radius",rad,"lower",float(low))
                break
        else:
            raise AssertionError(name)
    for k in range(3,16):
        rad = F(1,10**k)
        ms = invert(r,rad)[1]
        if (ms[1]*ms[3]-ms[2]**2).l > 0:
            d = estimate(ms)
            if F(7,2)<d.l and d.h<F(9,2):
                assert k == 10
                print("Prony rounding radius",rad,"enclosure",float(d.l),float(d.h))
                break
    else:
        raise AssertionError("No rounding enclosure")


def walks(xs, periods, n=4, leaves=False):
    # Integer numerators of a_j times 16^j. Use a leaf index after the coordinates.
    root = (0,)*(len(xs)+1)
    prev = cur = {root:1}
    out = [F(1)]
    for j in range(1,n+1):
        nxt = {v:-256*t for v,t in prev.items()} if j>1 else {root:-16}
        for v,t in cur.items():
            edges = []
            if v[-1]:
                edges = [(v[:-1]+(0,),1)]
            else:
                for i,(x,m) in enumerate(zip(xs,periods)):
                    for step in (-1,1):
                        k = v[i]+step
                        edges.append((v[:i]+((k%m if m else k),)+v[i+1:],x))
                if leaves:
                    edges.extend((v[:-1]+(i,),1) for i in (1,2))
            nxt[v] = nxt.get(v,0)+(32-sum(x for _,x in edges))*t
            for u,x in edges:
                nxt[u] = nxt.get(u,0)+x*t
        prev,cur = cur,nxt
        out.append(F(cur[root],16**j))
    return out


def controls():
    for xs in [(2,2,2),(1,1,1,3),(1,2,3)]:
        plain = walks(xs,[0]*len(xs),8)
        assert plain == echoes(powers(elementary(xs,8)))
        wrap = walks(xs,[4]*len(xs))
        assert wrap[:4]==plain[:4] and wrap[4]-plain[4]==F(2*sum(x**4 for x in xs),16**4)
    full = walks([1]*4,[0]*4)
    star = walks([1]*3,[0]*3,leaves=True)
    cycle = walks([1]*4,[0,0,0,4])
    assert star[:3]==full[:3] and star[3]-full[3]==F(14,16**3)
    assert cycle[:4]==full[:4] and cycle[4]-full[4]==F(2,16**4)
    assert walks([1]*4,[0,0,0,9],8)==walks([1]*4,[0]*4,8)
    # Sharp squared product bound. Pole-pair and triangle edges have
    # squared lengths 12. All six cross edges have squared length 7.
    for z in (F(0),F(1,2500),F(1,4),F(5,12)):
        ratios = [F(1)]*4+[F(7,12)+z]*6
        q = min(ratios)/max(ratios)
        assert q == F(7,12)+z
        print("Fiber d^2/R^2",z,"max min/max",q,"symmetric band radius",float((1-q)/(1+q)))
    # L1 octahedron. Five vertices are pairwise distance 2.
    points = [tuple(sign*int(i==j) for i in range(3))
              for j in range(3) for sign in (-1,1)][:5]
    assert {sum(abs(x-y) for x,y in zip(v,w)) for v,w in combinations(points,2)} == {2}
    # Uniform lift: M equal components have local squared energy 1/M.
    for m in (2,8,128):
        assert sum([F(1,m)]*m) == 1
    print("Exact return walks, compact and leaf controls, L1 false positive")


def appearance_controls():
    # Exchangeable viewpoint labels. Each step appends one irreversible bit.
    # The pending comparison survives each cheap append at both viewpoints.
    for cap in (1,2,3,8,64):
        schedule = [0]*cap + [1]
        assert sum(schedule)==1 and schedule.index(1)==cap
    # Open choices, common calibrated bit costs, label symmetry, equal marginals.
    # Independent and persistent models still disagree on temporal statistics.
    for stay in (F(1,2), F(3,4)):
        words = {}
        for w in product((0,1), repeat=8):
            mass = F(1,2)
            for x,y in zip(w,w[1:]):
                mass *= stay if x==y else 1-stay
            words[w] = mass
        assert min(words.values())>0 and sum(words.values())==1
        assert all(words[w]==words[tuple(1-x for x in w)] for w in words)
        assert all(sum(v for w,v in words.items() if w[j])==F(1,2) for j in range(8))
        assert sum(v for w,v in words.items() if w[-1]==w[-2]) == stay
    print("Finite open histories: unbounded optional delay family, two symmetric laws on 256 words")


if __name__ == "__main__":
    algebra()
    checks()
    controls()
    appearance_controls()
