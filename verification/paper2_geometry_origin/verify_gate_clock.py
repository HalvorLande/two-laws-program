"""Exact rotation words, spherical covering certificates and gate costs."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, acos, degrees
from scipy.spatial import ConvexHull
from verify_rotation_floor import cos_deg


def times(a,b):
    return tuple(sum(a[3*i+k]*b[3*k+j] for k in range(3))
                 for i,j in product(range(3),repeat=2))


def minus(a,b):
    return tuple(x-y for x,y in zip(a,b))


def cross(u,v):
    return tuple(u[i-2]*v[i-1]-u[i-1]*v[i-2] for i in range(3))


def dot(u,v):
    return sum(a*b for a,b in zip(u,v))


def boundary(pts,indices,n):
    # Project the coplanar points to a coordinate plane with no rank loss.
    drop = max(range(3),key=lambda i: abs(n[i]))
    def pos(i):
        return pts[i][drop-2],pts[i][drop-1]
    def half(seq):
        stack = []
        for i in seq:
            while len(stack)>1:
                u,v = minus(pos(stack[-1]),pos(stack[-2])),minus(pos(i),pos(stack[-2]))
                if u[0]*v[1]>u[1]*v[0]:
                    break
                stack.pop()
            stack.append(i)
        return stack[:-1]
    order = sorted(indices,key=pos)
    ring = half(order)+half(reversed(order))
    assert len(ring)==len(indices) and set(ring)==set(indices)
    return [tuple(sorted(pair)) for pair in zip(ring,ring[1:]+ring[:1])]


def certified_hull(pts,m):
    # SciPy proposes triples only. Rebuild all supporting polygons exactly.
    assert all(dot(x,x)==m*m for x in pts)
    assert any(dot(minus(p,pts[0]),cross(minus(pts[1],pts[0]),minus(pts[2],pts[0])))
               for p in pts[3:])
    faces = {}
    edges = Counter()
    for triple in ConvexHull(pts).simplices:
        a,b,c = [pts[int(i)] for i in triple]
        n = cross(minus(b,a),minus(c,a))
        h = dot(n,a)
        if h<0:
            n,h = tuple(-t for t in n),-h
        assert h>0
        dots = [dot(n,p) for p in pts]
        assert max(dots)==h
        ids = tuple(i for i,v in enumerate(dots) if v==h)
        if ids not in faces:
            faces[ids] = F(h*h,m*m*dot(n,n))
            edges.update(boundary(pts,ids,n))
    # Every identified polygon is a true facet, and every ridge already
    # has both its incident facets. The facet adjacency graph is connected.
    assert set(edges.values())=={2} and len(pts)-len(edges)+len(faces)==2
    return min(faces.values())


def word_cover():
    gens = [(5,0,0,0,3,-s,0,s,3) for s in (-4,4)]
    gens += [(3,-s,0,s,3,0,0,0,5) for s in (-4,4)]
    seen = {(1,0,0,0,1,0,0,0,1)}
    for L in range(1,7):
        seen = {tuple(5*v for v in x) for x in seen} | {times(g,x) for g in gens for x in seen}
        pts = sorted({x[::3] for x in seen})
        assert len(seen)==2*3**L-1 and len(pts)==3**L
        if L==1:
            # all have x >= 3/5, with the two outer points averaging to (3/5,0,0)
            print('1: exact worst cosine -3/5')
            continue
        c2 = certified_hull(pts,5**L)
        # acos only proposes a bracket. Verify via half-angle and intervals.
        mid = int(degrees(acos(float(c2)**0.5))*10000)
        lo,hi = F(mid,10000),F(mid+1,10000)
        ca,cb = [cos_deg(x/2) for x in (lo,hi)]
        assert 0 < 2*cb.h**2-1 and (2*cb.h**2-1)**2<c2<(2*ca.l**2-1)**2
        print(L,len(pts),'cos^2 =',c2,'degrees in',float(lo),float(hi))


def caps():
    def atan(k):
        low = sum(F((-1)**i,(2*i+1)*k**(2*i+1)) for i in range(32))
        return low,low+F(1,65*k**65)
    a,b = atan(5)
    c,d = atan(239)
    pi = (16*a-4*d,16*b-4*c)
    for eps in (F(10),F(3),F(1,10**6)):
        l,h = [v*eps/360 for v in pi]
        def sin_low(x):
            # Alternating Taylor polynomial through the negative x^15 term.
            s = term = x
            for j in range(1,8):
                term *= -x*x/((2*j)*(2*j+1))
                s += term
            return s
        assert 0<l<h<1
        upper = sin_low(h)+h**17/355687428096000
        count = ceil(1/sin_low(l)**2)
        assert count==ceil(1/upper**2)
        L=0
        while 2*3**L-1<count:
            L+=1
        print('eps',eps,'cap minimum',count,'length lower bound',L)


def half_turns():
    # Integer-axis half turns in 3D, denominator dot(u,u).
    # Check SO(3) and how many distinct two-step rational endpoints occur.
    for m in (1,2,3):
        gates=set()
        for u in product(range(-m,m+1),repeat=3):
            r=dot(u,u)
            if not r:
                continue
            a=tuple(F(2*u[i]*u[j],r)-int(i==j) for i,j in product(range(3),repeat=2))
            assert times(a,a)==(1,0,0,0,1,0,0,0,1)
            assert dot(a[:3],cross(a[3:6],a[6:]))==1 and sum(a[::4])==-1
            gates.add(a)
        endpoints = {tuple(dot(a[i:i+3],b[::3]) for i in (0,3,6))
                     for a,b in product(gates,repeat=2)}
        print('axis bound',m,'half turns',len(gates),'two-step directions',len(endpoints))


if __name__ == '__main__':
    word_cover()
    caps()
    half_turns()
