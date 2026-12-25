"""S10 T3. Exact finite toy chains, decision channels and shared-clock audit."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, exp, log1p


def power(p, t):
    n = len(p)
    assert all(sum(row) == 1 for row in p)
    out = [[int(i == j) for j in range(n)] for i in range(n)]
    for _ in range(t):
        out = [[sum(a*b for a, b in zip(row, col)) for col in zip(*p)]
               for row in out]
    return out


def group_chain(n, groups, advantage, loss, weight):
    states = list(product(range(n+1), repeat=groups))
    chain = []
    for state in states:
        masses = [1+weight*F(i, n) for i in state]
        z = [F(i, 1)*(1-loss)/(i+advantage*(n-i)) for i in state]
        mix = [sum(w*comb(n, j)*p**j*(1-p)**(n-j) for w, p in zip(masses, z))
               / sum(masses) for j in range(n+1)]
        row = []
        for nxt in states:
            v = F(1)
            for j in nxt:
                v *= mix[j]
            row.append(v)
        assert row[0] >= loss**(groups*n)
        chain.append(row)
    return states, chain


def group_checks():
    for n, g, weight, start in [(4, 1, 0, (2,)), (2, 2, 0, (0, 2)), (2, 2, 2, (0, 2))]:
        s, matrix = group_chain(n, g, 2, F(1, 4), weight)
        p = power(matrix, 5)
        assert p[0][0] == 1 and max(1-r[0] for r in p) <= (1-F(1, 4)**4)**5
        print("shape, weight, 5-step survival", (n, g), weight, float(1-p[s.index(start)][0]))


def best(channel, m):
    return max(sum(max(col[i] for i in subset) for col in zip(*channel))/m
               for subset in combinations(range(len(channel)), m))


def channels():
    # An unordered sample of two of four followed by exact duplication.
    unordered = [[F(comb(i,j)*comb(4-i,2-j),6) if k % 2 == 0 else F(0)
                  for k in range(5) for j in [k//2]] for i in range(5)]
    q = F(1, 32)
    ordered = [[q**d*(1-q)**(2-d) for j in range(4)
                for d in [(i ^ j).bit_count()]] for i in range(4)]
    for t in (1, 2, 3, 6):
        u, d = power(unordered, t), power(ordered, t)
        assert sum(map(max, zip(*u))) == 2+F(2, 3)**t
        assert best(u, 3) == (2+F(2, 3)**t)/3
        assert best(u, 2) == 1
        e = (1-(1-2*q)**t)/2
        assert best(d, 3) == (1-e)**2+e*(1-e)/3
        assert best(d, 4) == (1-e)**2
        print(t, "three messages unordered/ordered, four ordered",
              *(round(float(val), 7) for val in (best(u,3), best(d,3), best(d,4))))


def attempt_marks():
    m, k, rstar = 12, 8, 99624.22138225
    s = rstar / (rstar+k)
    a = 1-s**(1/k)
    assert 1/(rstar+k) < a < 1/rstar
    for clean in (s, 1-1/rstar):
        x = log1p(clean/(1-clean))/clean
        joint = exp(-m*x*(1-clean))*(1-exp(-x*clean))**m
        print("clean probability and optimum", clean, joint)
        assert abs(joint-.99)<1e-12 if clean == s else joint>.99
    print("critical mark probability", a)


if __name__ == "__main__":
    group_checks()
    channels()
    attempt_marks()
