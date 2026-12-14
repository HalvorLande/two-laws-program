"""Audit the comparison argument for two copies driven by common tickets.

The checks are on the finite local cases. The all-size polynomial estimate
is a counting argument in history_equilibrium.md. Python 3.10+, stdlib.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

from history_mixing import local_gates, sectors
from exchange_capacity import shell


def monotone():
    # Uniform redistributions coupled by the same quantile. Twelve bins
    # suffice because each number of local splittings divides twelve.
    choices = [[(i, s-i) for i in range(4) if 0 <= s-i < 4] for s in range(7)]
    distributions = [[row[k*len(row)//12] for k in range(12)] for row in choices]
    for x, y in zip(distributions, distributions[1:]):
        for (a,b), (c,d) in zip(x,y):
            assert (c-a, d-b) in ((1,0),(0,1))
    print("Path-coupling control: consecutive pair sums preserve a one-unit defect.")


def triple_support():
    # A generator active on one three-site shell performs a single
    # transposition there. Its third coordinate is fixed by the total.
    active = {}
    for E, words in enumerate(sectors(3)):
        gates = local_gates(words)
        ids = set()
        reachable = {0}
        for i, g in enumerate(gates):
            moved = [k for k, v in enumerate(g) if k != v]
            if moved:
                assert len(moved) == 2 and g[moved[0]] == moved[1]
                ids.add(i)
        for _ in words:
            reachable |= {g[j] for g in gates for j in reachable}
        assert len(reachable) == len(words)
        active[E] = ids
        totals = {1+((i-1) % 9)//3+((i-1) % 3) for i in ids}
        assert totals == set(range(max(1, E-3), min(5, E)+1))
    for E, H in combinations(active, 2):
        if (E,H) != (0,9):
            assert active[E] ^ active[H]
    print("Three sites: transposition graphs connected; all 8 nontrivial gate supports distinct.")


def neighbors(x):
    for i,j in combinations(range(len(x)), 2):
        s = x[i]+x[j]
        for a in range(max(0, s-3), min(3,s)+1):
            if a != x[i]:
                y = list(x)
                y[i], y[j] = a, s-a
                yield tuple(y)


def detour(x, z, end, adj):
    # Start at (z,x), the image of the deleted diagonal vertex (x,x).
    u = end[0] if end[1] == x else end[1]
    if end == (x,u) and u != z:
        return [(z,x), (z,u), (x,u)]
    if u == z and end == (z,x):
        return [(z,x)]
    v = u if u != z else next(y for y in adj[x] if y != z)
    w = next(y for y in adj[x] if y not in (v,z))
    path = [(z,x), (z,w), (x,w), (v,w), (v,x)]
    if u == z:
        path += [(v,z), (x,z)]
    return path


def diagonal_audit():
    checked = 0
    n = 4
    for words in sectors(n)[1:-1]:
        adj = {x: set(neighbors(x)) for x in words}
        for x, near in adj.items():
            assert n-1 <= len(near) <= 3*comb(n, 2)
            for z,u in product(near, repeat=2):
                for end in ((x,u), (u,x)):
                    path = detour(x, z, end, adj)
                    assert path[0] == (z,x) and path[-1] == end
                    assert len(path) <= 7 and len(set(path)) == len(path)
                    assert all(a != b and {a,b} <= near | {x} for a,b in path)
                    for (a,b), (c,d) in zip(path, path[1:]):
                        assert (a == c and d in adj[b]) or (b == d and c in adj[a])
                    checked += 1
    print("Diagonal detours verified on", checked, "four-site choices.")


def response():
    # Derivative at theta=0 of the entropy of the one-site law
    # obtained by mixing shells of energies n and 2n with weights 1-theta
    # and theta. Its local mean energy derivative is exactly one.
    from math import log
    from exchange_capacity import gibbs
    pi = gibbs()
    beta = log(pi[0]/pi[1])
    print(f"Target beta={beta:.9f}. One-cell entropy slopes with dE=1:")
    for n in (3, 8, 32, 128, 512):
        M = shell(n,n)
        p = [F(shell(n-1,n-i), M) for i in range(4)]
        q = [F(shell(n-1,2*n-i), shell(n,2*n)) for i in range(4)]
        assert q == p[::-1] and sum(p) == 1
        assert sum(i*(b-a) for i,(a,b) in enumerate(zip(p,q))) == 1
        slope = -sum(float(b-a)*log(float(a)) for a,b in zip(p,q))
        print(f"  n={n:3d}  slope={slope:.9f}")
    assert abs(slope-beta) < .005


if __name__ == "__main__":
    monotone()
    triple_support()
    diagonal_audit()
    response()
