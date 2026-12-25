"""Finite resource automaton and population cap. Exact fractions, no kinetic fit."""
from fractions import Fraction as F
from itertools import product
from math import comb


def slots(store, token, valid, *, capacity=7, income=7, renewal=1, overhead=1,
          copy=2, fanout=2):
    if not valid or (not token and store < renewal):
        return 0
    stock = min(capacity, store-(0 if token else renewal)+income)
    return max(0, min(fanout, (stock-overhead)//(copy+renewal)))


def live_matrix(ceiling, count, keep):
    rows = []
    for n in range(ceiling+1):
        row = [F(0)]*(ceiling+1)
        for i in range(n*count+1):
            row[min(ceiling, i)] += comb(n*count, i)*keep**i*(1-keep)**(n*count-i)
        assert sum(row) == 1
        rows.append(row)
    return rows


def survival(mat, t):
    p = [F(0)] + [F(1)]*(len(mat)-1)
    for _ in range(t):
        p = [sum(a*b for a, b in zip(row, p)) for row in mat]
    return p[1]


def valid_rows(good):
    return [sum(F(3,4)**(2-d)*F(1,4)**d for y in good for d in [(x^y).bit_count()])
            for x in good]


def check():
    assert slots(0, 0, True) == 0 and slots(1, 0, True) == 2
    assert slots(0, 1, True, income=0) == 0 and slots(0, 1, False) == 0
    for cap, inc, j in product(range(10), range(10), (1, 2)):
        assert (slots(0, 1, True, income=inc, capacity=cap) >= j) == (
            min(inc, cap) >= 1+3*j)
    q = F(3, 4)
    assert valid_rows([0, 1]) == [q, q]
    assert valid_rows([0, 3]) == [F(5, 8)]*2
    assert len(set(valid_rows([0, 1, 2]))) > 1
    m = slots(0, 1, True)
    mat = live_matrix(2, m, q)
    assert all(row[0] >= (1-q)**4 for row in mat)
    assert survival(mat, 5) <= (1-(1-q)**4)**5
    root = ((1-q)/q)**2
    assert (1-q+q*root)**m == root
    print("offspring mean", m*q, "uncapped survival forever", 1-root)
    print("cap 2, live after 5", survival(mat, 5), float(survival(mat, 5)))
    print("one predesignated line live after 5", q**5)
    assert survival(live_matrix(2, 1, F(1)), 50) == 1
    eps = F(1, 20)
    pooled = (2*eps+F(2,3))/(2*eps+F(2,3)+eps/3)
    balanced = (2+F(2,3)/(F(2,3)+eps/3))/3
    assert (pooled, balanced) == (F(46,47), F(122,123))
    print("pooled vs rebalanced", pooled, balanced)


if __name__ == "__main__":
    check()
