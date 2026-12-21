"""Integer polynomial norm tests and exact rational octonion derivations."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from functools import lru_cache


@lru_cache(None)
def unit(n,i,j):
    # (a,b)(c,d) = (ac - conj(d)b, da + b conj(c))
    if n == 1:
        return 0,1
    h = n//2
    a,b = i%h,j%h
    if j < h:
        v,s = unit(h,a,b)
        if i < h:
            return v,s
        return v+h, -s if b else s
    v,s = unit(h,b,a)
    if i < h:
        return v+h,s
    return v, s if b else -s


def multiply(x,y):
    assert len(x) == len(y)
    out = [0]*len(x)
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            if a and b:
                k,s = unit(len(x),i,j)
                out[k] += a*b*s
    return tuple(out)


def norm(x):
    return sum(a*a for a in x)


def basis(n,*terms):
    v = [0]*n
    for i,s in terms:
        v[i] += s
    return tuple(v)


def defect(n):
    # Each coordinate is a sum of signed monomials x_i y_j.
    rows = [[] for _ in range(n)]
    poly = defaultdict(int)
    for i,j in product(range(n),repeat=2):
        k,s = unit(n,i,j)
        rows[k].append((i,j,s))
        poly[i,i,j,j] -= 1
    for row in rows:
        for (a,b,s),(c,d,t) in product(row,repeat=2):
            key = min(a,c),max(a,c),min(b,d),max(b,d)
            poly[key] += s*t
    return {k:v for k,v in poly.items() if v}


def norm_tests():
    for n in (1,2,4,8,16):
        p = defect(n)
        assert bool(p) == (n == 16)
        print('dimension',n,'nonzero norm-defect monomials',len(p))
    x = basis(16,(3,1),(10,1))
    y = basis(16,(6,1),(15,-1))
    assert norm(x) == norm(y) == 2
    assert [unit(16,i,j) for i,j in ((3,6),(3,15),(10,6),(10,15))] == [
        (5,1),(12,1),(12,1),(5,1)]
    assert multiply(x,y) == (0,)*16
    assert sum(k*x[a]*x[b]*y[c]*y[d] for (a,b,c,d),k in p.items()) == -4
    print('(e3 + e10)(e6 - e15) = 0')
    # e1,e2,e4 witness nonassociativity in O.
    a,b,c = [basis(8,(i,1)) for i in (1,2,4)]
    assert multiply(multiply(a,b),c) == basis(8,(7,1))
    assert multiply(a,multiply(b,c)) == basis(8,(7,-1))
    # C tensor H tensor O, product of basis tensors.
    def tensor(i,j):
        terms = [unit(n,a,b) for n,a,b in zip((2,4,8),i,j)]
        return tuple(v for v,s in terms),terms[0][1]*terms[1][1]*terms[2][1]
    one,z = (0,0,0),(1,1,0)
    assert tensor(z,z) == (one,1)
    assert tensor(one,z) == tensor(z,one) == (z,1)
    print('Octonion associator = 2 e7. Tensor involution (i,i,1)^2 = 1.')


def nullspace(rows,dim):
    # Sparse exact echelon form. Keys are matrix-entry numbers.
    basis_rows = {}
    for row in rows:
        row = {k:Fraction(v) for k,v in row.items() if v}
        while row:
            j = min(row)
            a = row[j]
            if j not in basis_rows:
                basis_rows[j] = {k:v/a for k,v in row.items()}
                break
            for k,v in basis_rows[j].items():
                row[k] = row.get(k,0)-a*v
                if not row[k]:
                    del row[k]
    result = []
    for j in range(dim):
        if j not in basis_rows:
            x = [0]*dim
            x[j] = 1
            for k in sorted(basis_rows,reverse=True):
                x[k] = -sum(x[t]*v for t,v in basis_rows[k].items() if k != t)
            assert all(sum(x[k]*v for k,v in row.items()) == 0 for row in rows)
            result.append(x)
    return result


def derivations():
    # D(e_i e_j) - D(e_i)e_j - e_i D(e_j) = 0.
    r = range(8)
    equations = []
    for i,j in product(r,repeat=2):
        z,s = unit(8,i,j)
        block = [defaultdict(int) for _ in r]
        for k in r:
            block[k][8*k+z] += s
            a,b = unit(8,k,j)
            block[a][8*k+i] -= b
            a,b = unit(8,i,k)
            block[a][8*k+j] -= b
        equations.extend(block)
    assert len(nullspace(equations,64)) == 14
    fix_i = [{8*k+1:1} for k in r]
    stab = nullspace(equations+fix_i,64)
    assert len(stab) == 8
    # J is left multiplication by e1. Check complex linearity, skew
    # adjointness, vanishing complex trace and faithful restriction.
    J = [[0]*8 for _ in r]
    for k in r:
        a,b = unit(8,1,k)
        J[a][k] = b
    for i,j in product(r,repeat=2):
        assert sum(J[i][k]*J[k][j] for k in r) == -int(i == j)
    for D in stab:
        assert all(D[8*i+j] == 0 for i in r for j in (0,1))
        for i,j in product(r,repeat=2):
            assert D[8*i+j] == -D[8*j+i]
            assert sum(J[i][k]*D[8*k+j]-D[8*i+k]*J[k][j] for k in r) == 0
        assert sum(J[i][k]*D[8*k+i] for i,k in product(range(2,8),repeat=2)) == 0
    keep_H = [{8*i+j:1} for i in range(4,8) for j in range(4)]
    fix_H = [{8*i+j:1} for i in r for j in range(4)]
    for extra,want in ((keep_H,4),(fix_H,3)):
        assert len(nullspace(equations+fix_i+extra,64)) == want
    print('Derivation dimensions: O=14, fix i=8, also preserve H=4, fix H pointwise=3.')


if __name__ == '__main__':
    norm_tests()
    derivations()
