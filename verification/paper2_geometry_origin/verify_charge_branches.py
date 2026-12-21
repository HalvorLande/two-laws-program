"""Exact left-handed charges. Last entry = nu^c, zero also covers absence."""
from fractions import Fraction as F
from itertools import product
from math import gcd


def fields(N,q,x,y):
    return q,-q-x,-q+x,-N*q,N*q+y,N*q-y


def anomalies(N,charges):
    q,u,d,l,e,r = charges
    weights = (2*N,N,N,2,1,1)
    return (2*q+u+d, N*q+l,
            *(sum(m*a**k for m,a in zip(weights,charges)) for k in (1,3)))


def classify():
    # Tensor interpolation grid. Each side has degree <= 3 separately
    # in N,q,x,y. Equality on the grid certifies the polynomial.
    count = 0
    for N,q,x,y in product(range(3,7),range(-1,3),range(-1,3),range(-1,3)):
        a = anomalies(N,fields(N,q,x,y))
        assert a == (0,0,0,6*N*q*(y*y-x*x))
        count += 1
    assert count == 256
    # Recover parameters from arbitrary integer singlet labels u,e.
    found = 0
    for q,u,e in product(range(-9,10),repeat=3):
        c = (q,u,-2*q-u,-3*q,e,6*q-e)
        assert (anomalies(3,c) == (0,)*4) == (q==0 or abs(e-3*q)==abs(u+q))
        if anomalies(3,c) == (0,)*4:
            found += 1
    print('Polynomial certificate: 256 nodes. Integer solutions in q,u,e box:',found)
    sm = tuple(F(a,6) for a in (1,-4,2,-3,6,0))
    bl = tuple(F(a,3) for a in (1,-1,-1,-3,3,3))
    assert fields(3,F(1,6),F(1,2),F(1,2)) == sm
    assert anomalies(3,sm) == anomalies(3,bl) == (0,)*4
    for q,t in product((F(1,6),F(3,5),0), (F(-1,3),F(2,7),0)):
        assert tuple(2*t*a+(3*q-t)*b for a,b in zip(sm,bl)) == fields(3,q,t,t)
    assert anomalies(3,(0,1,-1,0,2,-2)) == (0,)*4
    assert anomalies(3,(0,1,-1,0,0,0)) == (0,)*4
    print('SM, B-L, mixed family and both exceptional q=0 controls passed.')


def kernel(N,t):
    # q=1. Trivial action on Q forces z = exp(2pi i k/(2N)),
    # k=-2a-Nb for color omega^a and weak (-1)^b. Test all fields.
    q,u,d,l,e,r = fields(N,1,t,t)
    keep = set()
    for a,b in product(range(N),range(2)):
        k = (-2*a-N*b)%(2*N)
        phases = (2*a+N*b+q*k, -2*a+u*k, -2*a+d*k,
                  N*b+l*k, e*k, r*k, N*b+t*k)
        if all(v%(2*N) == 0 for v in phases):
            keep.add((a,b,k))
    return keep


def rivals():
    for N in (3,5,7,9,11):
        for t in range(-50,51):
            c = fields(N,1,t,t)
            assert anomalies(N,c) == (0,)*4 and (N+1)%2 == 0
            q,u,d,l,e,r = c
            assert (q+u+t,q+d-t,l+e-t,l+r+t) == (0,)*4
            assert len(kernel(N,t)) == gcd(2*N,t-N)
        assert len(kernel(N,N)) == 2*N
    assert len(kernel(3,3)) == len(kernel(3,9)) == 6
    assert fields(3,1,9,9) == (1,-10,8,-3,12,-6)
    print('Odd colors 3..11, 505 kernels with Yukawas checked, including t=3,9 at N=3.')
    for f in (1,2,3,4,8,17):
        assert 4*f%2 == 0
        assert all(f*a == 0 for a in anomalies(3,fields(3,1,3,3)))
    aa = [anomalies(3,fields(3,1,x,3)) for x in (1,1,5)]
    assert [row[3] for row in aa] == [144,144,-288]
    assert tuple(map(sum,zip(*aa))) == (0,)*4
    print('Nonuniversal three-family cubic residuals: 144,144,-288. Sum zero.')


if __name__ == '__main__':
    classify()
    rivals()
