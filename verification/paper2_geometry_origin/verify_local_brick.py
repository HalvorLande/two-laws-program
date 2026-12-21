"""Exact clock and current controls for local_brick.md. Python 3.10+."""
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from collections import Counter


def brick(x, p):
    n = len(x)
    y = tuple(x[(i - 1) % n] if p[i] and not p[i - 1] else
              x[(i + 1) % n] if not p[i] and p[(i + 1) % n] else x[i]
              for i in range(n))
    return y, tuple(1 - b for b in p)


def seed():
    for p in product(range(2), repeat=8):
        x = tuple(range(8))
        y, q = brick(x, p)
        assert sorted(y) == list(x)
        assert brick(y, p) == (x, q)
    x = (2, 0) + (1,) * 6
    paths = [(x, tuple((i + b) % 2 for i in range(8))) for b in range(2)]
    sizes = []
    for t in range(9):
        sizes.append(len(set(z for z, _ in paths)))
        paths = [brick(*z) for z in paths]
    assert sizes == [1, 2, 2, 2, 1, 2, 2, 2, 1]
    print('256 phase fields permute labels. Hidden fair seed support:', sizes)


def layers(L):
    sites = list(product(range(L), repeat=3))
    for axis, parity in product(range(3), range(2)):
        edges = []
        for i, s in enumerate(sites):
            if s[axis] % 2 == parity and s[axis] + 1 < L:
                end = list(s)
                end[axis] += 1
                edges.append((i, sites.index(tuple(end))))
        assert len(set(v for e in edges for v in e)) == 2 * len(edges)
        yield edges


tickets = tuple(product(range(3), range(1, 4)))


def fire(x, edge, ticket):
    i, j = edge
    a, b = ticket
    s = (x[i], x[j])
    sign = int(s == (a, b)) - int(s == (a + 1, b - 1))
    if sign == 0:
        return x
    y = list(x)
    y[i] += sign
    y[j] -= sign
    return tuple(y)


def sweep_control():
    for L in (2, 3, 4, 5):
        schedule = [(e, k) for layer in layers(L) for _ in range(3)
                    for k in tickets for e in layer]
        assert set(Counter(schedule).values()) == {3}
        assert len(schedule) == 27 * 3 * L**2 * (L - 1)
        x = (1,) * L**3
        y, seen = x, set()
        for e, k in schedule:
            y = fire(y, e, k)
            seen.add(y[0])
        assert y == x and seen == {0, 1, 2}
    print('Open L=2..5, three visits to each ticket, corner visits 0,1,2. Exact return.')


def sweep_fresh():
    # Sequentially expose independent gates in a fixed geometric sweep.
    # Unnormalized exact masses. B_e = sum (a-b)^2/(a+b) over unit pairs
    # lies in [I_e, 2 I_e]. Check stronger rational intermediate bounds.
    words = [x for x in product(range(4), repeat=8) if sum(x) == 8]
    assert len(words) == 3823
    idx = {x: i for i, x in enumerate(words)}
    edges = [e for layer in layers(2) for e in layer]
    pairs = []
    for e in edges:
        row = [(i, idx[fire(x, e, (x[e[0]], x[e[1]]))])
               for i, x in enumerate(words) if x[e[0]] < 3 and x[e[1]] > 0]
        pairs.append(row)
    def B(w, row):
        counts = Counter((w[i], w[j]) for i, j in row if w[i] != w[j])
        return sum(F(c*(a-b)**2, a+b) for (a,b), c in counts.items()) / sum(w)
    for den in (9, 36):  # each ticket has mass 1/den
        for start in ([1]*len(words), [int(x == (1,)*8) for x in words],
                      [1+7*(x[0] == 1) for x in words]):
            w = start
            lower = F(0)
            for row in pairs:
                cost = B(w, row) / (2*den)
                lower += cost
                u = [den*a for a in w]
                for i,j in row:
                    u[i] += w[j] - w[i]
                    u[j] += w[i] - w[j]
                assert min(u) >= 0 and sum(u) == den*sum(w)
                # Root distance squared <= triangular discrimination.
                upper = sum((F((a-b)**2,a+b) for a,b in zip(u,[den*v for v in w])
                             if a != b),F(0)) / sum(u)
                assert upper <= 4*cost  # convexity for triangular discrimination itself
                w = u
            assert sum(B(w, row) for row in pairs) <= 11*(den+80)*lower
            assert (lower == 0) == (start == [1]*len(words))
            if not lower:
                assert all(a == den**12 for a in w)
    print('Fresh sweeps: 3823 words, 12 edges, p=1 and p=1/4, three initial laws each.')


def audit():
    tail = F(2*sum(comb(400,i) for i in range(160)), 2**400)
    assert F(4840,10**8) < tail < F(4842,10**8)
    # A fair latent bit B and X_i=B give unbiased, exchangeable ties
    # with atypical probability one.
    assert all(abs(400*b - 200) > 40 for b in (0, 1))
    base = ((30,6,0,4),(6,19,5,0),(0,5,11,4),(4,0,4,2))
    def flux(k):
        return [[a+k*(0,1,0,-1)[(j-i)%4] for j,a in enumerate(row)]
                for i,row in enumerate(base)]
    for k in (0,3,-3,4):
        f = flux(k)
        assert min(map(min,f)) >= 0
        assert list(map(sum,f)) == list(map(sum,zip(*f))) == [40,30,20,10]
        assert all(f[i][(i+1)%4] - f[(i+1)%4][i] == 2*k for i in range(4))
    f = flux(3)
    assert prod(F(f[i][(i+1)%4],f[(i+1)%4][i]) for i in range(4)) == 588
    assert all(f[i][j]+flux(-3)[i][j] == 2*base[i][j] for i,j in product(range(4),repeat=2))
    print('B10 exact tail bracket, soft sigma = 0.06 ln(588). Hidden opposite drives average to R.')


if __name__ == '__main__':
    seed()
    sweep_control()
    sweep_fresh()
    audit()
