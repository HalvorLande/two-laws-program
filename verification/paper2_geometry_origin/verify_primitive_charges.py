"""Exact real commutants and charge lattice controls. Run with python -B."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import gcd
from verify_carrier_ladder import nullspace, unit
from verify_charge_branches import fields, anomalies


def color():
    rows = []
    for i,j in product(range(8), repeat=2):
        block = [defaultdict(int) for _ in range(8)]
        k,s = unit(8,i,j)
        for a in range(8):
            block[a][8*a+k] += s
            b,t = unit(8,a,j)
            block[b][8*a+i] -= t
            b,t = unit(8,i,a)
            block[b][8*a+j] -= t
        rows.extend(block)
    D = nullspace(rows+[{8*i+1:1} for i in range(8)],64)
    assert len(D)==8
    return D


def bracket(A,B,n):
    return [sum(A[n*i+k]*B[n*k+j]-B[n*i+k]*A[n*k+j] for k in range(n))
            for i,j in product(range(n),repeat=2)]


def commutant(D):
    constraints = []
    for d in D:
        for i,j in product(range(8),repeat=2):
            row = defaultdict(int)
            for k in range(8):
                row[8*i+k] += d[8*k+j]
                row[8*k+j] -= d[8*i+k]
            constraints.append(row)
    full = nullspace(constraints,64)
    skew = nullspace(constraints+[{8*i+j:1,8*j+i:1}
                                 for i in range(8) for j in range(i,8)],64)
    assert (len(full),len(skew)) == (6,2)
    for x in full:
        assert all(x[8*i+j]==0 for i,j in product(range(8),repeat=2)
                   if (i<2)!=(j<2))
    assert all(not any(bracket(a,b,8)) for a,b in product(skew,repeat=2))
    for a,b in product(full,repeat=2):
        c = bracket(a,b,8)
        assert all(c[8*i+j]==0 for i,j in product(range(2,8),repeat=2))
    print('Exact commutants: gl(8) dimension 6, so(8) dimension 2. Triplet brackets zero.')


def double(D):
    def kron(a,b):
        return [a[2*(i//8)+j//8]*b[8*(i%8)+j%8] for i,j in product(range(16),repeat=2)]
    I = [int(i==j) for i,j in product(range(8),repeat=2)]
    J = [0]*64
    for j in range(8):
        i,s = unit(8,1,j)
        J[8*i+j] = s
    W = [kron([0,1,1,0],J),kron([0,-1,1,0],I),kron([1,0,0,-1],J)]
    for k,A in enumerate(W):
        assert all(A[16*i+j]==-A[16*j+i] for i,j in product(range(16),repeat=2))
        assert bracket(A,W[(k+1)%3],16)==[2*x for x in W[(k+2)%3]]
        for d in D:
            assert not any(bracket(A,kron([1,0,0,1],d),16))
    print('Doubled real carrier: all 24 mixed commutators and 3 weak brackets exact.')


def center(N,q,t):
    # Independent enumeration from the order bound z^(2Nq)=1 or z^(2t)=1.
    # Q and L imply z^(2Nq)=1. For q=0 use Higgs and primitive t.
    den = 2*N*q if q else 2*abs(t)
    _,u,d,l,e,r = fields(N,q,t,t)
    roots = set()
    for k in range(den):
        # weak phase b/2 = -t*k/den, color a/N = (t-q)*k/den mod 1.
        if (2*t*k)%den or (N*(t-q)*k)%den:
            continue
        phases = [v*k for v in (q+(t-q)-t,u-(t-q),d-(t-q),l-t,e,r)]
        if all(p%den==0 for p in phases):
            roots.add(F(k,den))
    return roots


def charges():
    candidates = []
    checked = 0
    for N,q,t in product(range(3,18,2),range(13),range(22)):
        if gcd(q,t)!=1:
            continue
        c = fields(N,q,t,t)
        assert anomalies(N,c)==(0,)*4
        weight = sum(m*a*a for m,a in zip((2*N,N,N,2,1,1),c))
        assert weight==2*(N+1)*(2*N*q*q+t*t)
        for sign in {1,-1}:
            K = gcd(2*t,N*q-sign*t)
            assert center(N,q,sign*t)=={F(k,K) for k in range(K)}
            checked += 1
        if K==6:
            assert N%3==0 and q%2 and q%3 and t%6==3
            candidates.append((weight,N,q,t))
    assert sorted(candidates)[:3]==[(120,3,1,3),(540,9,1,3),(696,3,1,9)]
    assert len(center(3,0,1))==1 and len(center(3,1,0))==3
    assert F(696,18**2)<F(120,6**2)
    print(checked,'signed kernel checks. First three primitive burdens:',sorted(candidates)[:3])


if __name__ == '__main__':
    matrices = color()
    commutant(matrices)
    double(matrices)
    charges()
