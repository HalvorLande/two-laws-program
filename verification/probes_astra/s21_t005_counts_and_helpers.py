"""Charge transport and exact neutral helpers for modular interval saturation."""
from itertools import combinations, product
from math import prod, sqrt
from fractions import Fraction as F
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


def helper(d,p):
    # d-1 random coefficients, secret constant. Every d-1 evaluation
    # matrix is invertible and any d points recover the polynomial.
    pts=range(1,2*d)
    def det(xs):
        return prod(y-x for x,y in combinations(xs,2))
    assert all((prod(xs)*det(xs))%p for xs in combinations(pts,d-1))
    assert all(det(xs)%p for xs in combinations(pts,d))
    return True


if __name__ == "__main__":
    h = np.array([[0,-1],[1,0]])
    r = np.diag([1,-1])
    check("charge generator reverses under disconnected holonomy",np.array_equal(r@h@r,-h))
    for action in [r,-np.eye(2,dtype=int),np.array([[0,1],[1,0]])]:
        inv = 2-np.linalg.matrix_rank(action-np.eye(2))
        check(f"invariant covectors rank {inv}",inv==(0 if np.trace(action)==-2 else 1))
    # Charge conjugation invariance + additivity into Z imply zero.
    for radius in (2,7,15):
        eye = np.eye(2*radius+1)
        rows = [eye[a]-eye[-a] for a in range(1,radius+1)]
        rows += [eye[a]+eye[b]-eye[a+b]
                 for a,b in product(range(-radius,radius+1),repeat=2) if abs(a+b)<=radius]
        check(f"no invariant signed additive functional on [-{radius},{radius}]",
              np.linalg.matrix_rank(rows)==len(eye))
    x,y = 1,1
    for _ in range(10):
        # Pell pairs give small projection of a non-small vector on a mixed axis.
        x,y=x+2*y,x+y
        assert abs(x*x-2*y*y)==1
    check("irrational projection can be tiny on a discrete full lattice",
          abs(x-y*sqrt(2))<.0001 and x*x+y*y>10**6)
    for d,p in [(2,5),(3,7),(4,11),(5,11),(6,13),(7,17)]:
        check(f"neutral [[{2*d-1},1,{d}]] over prime {p}",helper(d,p))
    for d,k,s in [(3,4,1),(4,5,1),(5,6,2)]:
        w = [(i//2)*k+i%2*s for i in range(d+1)]
        v = [F(1,prod(x-y for y in w if y!=x)) for x in w]
        check(f"s<d with neutral registers grouped inside charged sites, d={d}",
              w[-1]>=2*d-1 and all(sum(a*b**j for a,b in zip(v,w))==int(j==d)
                                   for j in range(d+1)))
    print(f"{len(checks)}/{len(checks)} checks passed")
