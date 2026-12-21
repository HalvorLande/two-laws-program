"""Rigorous intervals for the icosahedral orbit construction. Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import isqrt, factorial

S = 10**30


def box(x):
    return x if isinstance(x,I) else I(x)


class I:
    """Rational enclosing interval, rounded outwards after each operation."""
    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        self.l = F((F(lo)*S)//1,S)
        self.h = F(-((-F(hi)*S)//1),S)
        assert self.l <= self.h

    def __add__(self, b):
        b = box(b)
        return I(self.l + b.l, self.h + b.h)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.h,-self.l)

    def __sub__(self,b):
        return self + (-box(b))

    def __rsub__(self,b):
        return box(b) + (-self)

    def __mul__(self,b):
        b = box(b)
        a = [x*y for x in (self.l,self.h) for y in (b.l,b.h)]
        return I(min(a),max(a))

    __rmul__ = __mul__

    def __truediv__(self,b):
        b = box(b)
        assert b.l > 0
        return self * I(1/b.h,1/b.l)

    def __rtruediv__(self,b):
        return box(b)/self

    def sqrt(self):
        assert self.l >= 0
        return I(F(isqrt((self.l*S*S)//1),S),F(isqrt((self.h*S*S)//1)+1,S))


def atan_inv(k):
    # Even number of terms gives a lower bound for arctan(1/k).
    a = sum(F((-1)**i,(2*i+1)*k**(2*i+1)) for i in range(24))
    return I(a, a+F(1,49*k**49))


PI = 16*atan_inv(5)-4*atan_inv(239)


def cos_deg(s):
    x = PI*F(s)/180
    assert 0 <= x.l <= x.h <= 1
    y = I(1)
    total = I(0)
    for k in range(14):
        total += y/factorial(2*k)
        y = -y*x*x
    return I(total.l,(total+y/factorial(28)).h)


def certify(name,c,low,high):
    assert cos_deg(high).h < c.l <= c.h < cos_deg(low).l
    print(name,low,'< angle in degrees <',high)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def flag_test():
    # Corners in order: vertex A, face center B, edge center C.
    p = ((1+1/I(5).sqrt())/2).sqrt()
    r = ((5+2*I(5).sqrt())/15).sqrt()
    q = r/p
    G = [[1,r,p],[r,1,q],[p,q,1]]
    # r=p*q exactly since the flag is right-angled at C.
    H = [[1-q*q,0,r*q-p],[0,1-p*p,r*p-q],[r*q-p,r*p-q,1-r*r]]
    det = dot(H[0],G[0])
    assert det.l > 0

    def seed(s):
        w = [1,1,1+s]
        v = [dot(row,w) for row in H]
        assert all(x.l > 0 for x in v)
        c = (det/dot(w,v)).sqrt()
        return c,w,v

    certify('Icosahedron and dual',r,'37.37736','37.37738')
    certify('Six toy directions',1/I(3).sqrt(),'54.73560','54.73562')
    c,_,_ = seed(0)
    certify('Universal finite-orbit lower bound',c,'18.71254','18.71256')
    # Antipodal orbit: optimize the seed on chamber wall AB.
    sin_ab = (1-r*r).sqrt()
    k = (q-p*r)/sin_ab
    tangent = (1-p)/k
    cstar = 1/(1+tangent*tangent).sqrt()
    assert (tangent*p).h < k.l  # C dot is increasing up to the crossing
    assert (tangent*r).h < sin_ab.l  # seed lies on the shorter arc AB
    assert (r+sin_ab*tangent).l > 1  # B is strictly closer
    assert cstar.l > max(p.h,q.h)  # the other two walls lose
    certify('Optimal antipodal orbit',cstar,'19.34826','19.34827')
    c,w,v = seed(F(1,1500))
    # On opposite parity flags the nearest of three adjacent images
    # subtracts the least of d_i lambda_i from the dot numerator.
    d = [2*v[i]/H[i][i] for i in range(3)]
    z = [1/di for di in d]
    norm = dot(z,[dot(row,z) for row in G]).sqrt()
    interior = c*(dot(z,w)-1)/norm
    assert interior.l > c.h
    certify('Opposite flag triple intersection',interior,'18.71331','18.71333')
    certify('Constructed 60-point radius',c,'18.71870','18.71871')


def toy():
    # Centered pair states are proportional to (+,+,-,-) and permutations.
    states = {tuple(1 if j in pair else -1 for j in range(4))
              for pair in combinations(range(4),2)}
    assert len(states)==6
    assert {dot(a,b) for a,b in product(states,repeat=2)}=={-4,0,4}
    actions = set()
    even = 0
    for p in permutations(range(4)):
        actions.add(tuple(tuple(a[i] for i in p) for a in sorted(states)))
        even += sum(p[i]>p[j] for i,j in combinations(range(4),2))%2 == 0
    assert len(actions)==24 and even==12
    print('Toy permutations: 24 actions, 12 proper rotations.')


def finite_words():
    # Rational generators in 3D. Distinct directions reachable in <= 6
    # letters. Integer coordinates share a common denominator per layer.
    points = {(0,0,1)}
    counts = []
    for k in range(1,7):
        nxt = set()
        for x,y,z in points:
            nxt.add((5*x,5*y,5*z))
            for s in (-4,4):
                nxt.add((5*x,3*y-s*z,s*y+3*z))
                nxt.add((3*x-s*y,s*x+3*y,5*z))
        assert all(dot(a,a)==25**k for a in nxt)
        points = nxt
        counts.append(len(points))
    assert counts[-1]>60
    print('Rational x,z rotation orbit sizes at word budgets 1..6:',counts)


if __name__ == '__main__':
    flag_test()
    toy()
    finite_words()
