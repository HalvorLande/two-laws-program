"""Exact controls for corner_floor.md. Standard library, no optimizer.
The asymptotic inequalities are proved in the note, not inferred from samples.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product


# Triples encode polynomials at the positive root of 1=z^2+2z^3.
# Multiply by integers, shift by z and reduce z^3=(1-z^2)/2.
def add(*vs):
    return tuple(map(sum, zip(*vs)))


def scale(c, v):
    return tuple(c*x for x in v)


def shift(v):
    a, b, c = v
    return Q(c, 2), a, b-Q(c, 2)


def mul(v, w):
    return add(scale(v[0], w), scale(v[1], shift(w)), scale(v[2], shift(shift(w))))


def functional(g):
    one = (1, 0, 0)
    powers = [one]
    for _ in range(3):
        powers.append(shift(powers[-1]))
    Z = add(*powers)
    G = add(*(scale(i, p) for i, p in zip(g, powers)))
    centered = [add(scale(i, Z), scale(-1, G)) for i in g]
    v = [(0, 0, 0)]*4
    for i in (2, 1, 0):
        v[i] = add(centered[i+1], shift(v[i+1]))
    assert centered[0] == scale(-1, shift(v[0]))
    return centered, v[:3]


def empirical():
    _, m = functional(range(4))
    tests = [functional(g) for g in product((0, 1), repeat=4)]
    count = 0
    for n in (4, 8, 16, 27):
        for c, d in product(range(n+1), repeat=2):
            f = (c+2*d, n-2*c-3*d, c, d)
            if min(f) < 0:
                continue
            assert sum(f) == sum(i*x for i, x in enumerate(f)) == n
            B = n-f[3]
            defects = [f[i]*(n-f[0])-f[i+1]*B for i in range(3)]
            def dot(v):
                return add(*(scale(x, y) for x, y in zip(f, v)))
            D = dot(m)
            for g, v in tests:
                V = dot(v)
                lhs = scale(B, mul(D, dot(g)))
                rhs = add(*(scale(-defects[i], add(mul(D, v[i]), scale(-1, mul(V, m[i]))))
                            for i in range(3)))
                assert lhs == rhs
                count += 1
    print("cleared empirical identities in the cubic field:", count)


def routes():
    for dim, side in ((1, 8), (2, 5), (3, 4)):
        sites = list(product(range(side), repeat=dim))
        used = Counter()
        for u, v in product(sites, repeat=2):
            x = list(u)
            for a in range(dim):
                while x[a] != v[a]:
                    p = tuple(x)
                    x[a] += 1 if x[a] < v[a] else -1
                    used[tuple(sorted((p, tuple(x))))] += 1
        n = len(sites)
        assert Q(max(used.values()), n*n) <= Q(1, 2*side**(dim-1))
        assert sum(Q(c, n*n)**2 for c in used.values()) <= Q(dim*side**2, 4*n)
    print("pair route loads: path, square and cube")


def restore():
    # 2^3 full box, physical total 8. Only correct the three corner edges.
    words = [x for x in product(range(4), repeat=8) if sum(x) == 8]
    hist = Counter(x[0] for x in words)
    target = [Q(i, 16) for i in (7, 3, 5, 1)]
    assert sum(target) == sum(i*t for i, t in enumerate(target)) == 1
    P = {x: target[x[0]]/hist[x[0]] for x in words}
    edges = [(i, i+b) for b in (1, 2, 4) for i in range(8) if not i & b]
    w = Q(1, 1+9*len(edges))
    def adj(x):
        for a, b in edges:
            for i, j in ((a, b), (b, a)):
                if x[i] > 0 and x[j] < 3:
                    y = list(x)
                    y[i] -= 1
                    y[j] += 1
                    yield a == 0, tuple(y)
    q, near = {}, {}
    for x in words:
        nbrs = list(adj(x))
        assert all(P[x] == P[y] for active, y in nbrs if not active)
        q[x] = P[x]+w*sum(P[y]-P[x] for _, y in nbrs)
        near[x] = [y for active, y in nbrs if active]
    assert sum(q.values()) == 1 and q != P
    K = {x: {y: w*P[y]/q[x] for y in near[x]} for x in words}
    for x in words:
        K[x][x] = 1-sum(K[x].values())
        assert K[x][x] > 0
    rebuilt = defaultdict(Q)
    for x in words:
        for y, prob in K[x].items():
            assert P[x]*q[x]*prob == P[y]*q[y]*K[y][x]
            rebuilt[y] += q[x]*prob
    assert rebuilt == P
    # Append an explicit directed permutation preserving P. The composed
    # kernel has positive forward and zero reverse probability for a pair.
    orbit = [x for x in words if x[0] == 1][:3]
    perm = dict(zip(orbit, orbit[1:]+orbit[:1]))
    assert all(P[x] == P[y] for x, y in perm.items())
    x, y, z = orbit
    assert K[x][x] > 0 and K[y].get(z, 0) == 0
    print("exact stationary restore on", len(P), "words: reversible K and a directed alternative")


def dilute():
    for n in range(3, 1001):
        u2 = Q(2, n*(n+1))
        max_tv = 2*max(u2, Q(1, n)-u2)
        assert (max_tv >= Q(1, 100)) == (n <= 197)
    print("M=2 and mean 2/N: TV=1/100 impossible from N=198")


if __name__ == "__main__":
    empirical()
    routes()
    restore()
    dilute()
