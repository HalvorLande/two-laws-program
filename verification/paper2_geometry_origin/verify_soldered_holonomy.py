"""Check soldered_holonomy.md. Python 3.10+, standard library, assertions on."""

from collections import defaultdict, deque
from fractions import Fraction as F
from heapq import heappop, heappush
from math import comb, factorial, lcm


def cone(q, depth):
    """Glue q triangular lattice sectors along their boundary rays."""
    graph = defaultdict(set)
    # A directed edge has a triangle on its left. Each triangle has a frame
    # in which its directed boundary headings are 0, 2, 4 sixth-turns.
    left = {}

    def face(x, y, z):
        for a, b, c, h in ((x, y, z, 0), (y, z, x, 2), (z, x, y, 4)):
            assert (a, b) not in left
            graph[a].add(b)
            graph[b].add(a)
            left[a, b] = (c, h)

    for i in range(q):
        def vertex(a, b):
            r = a+b
            return (r, (i*r+b) % (q*r)) if r else (0, 0)

        for a in range(depth):
            for b in range(depth-a):
                x, y, z = vertex(a, b), vertex(a+1, b), vertex(a, b+1)
                face(x, y, z)
                if a+b+1 < depth:
                    face(z, y, vertex(a+1, b+1))
    return graph, left


def transport(left, a, b):
    """Carry a tangent heading around the dual loop encircling vertex a."""
    start, seen, turn = b, set(), 0
    while b not in seen:
        seen.add(b)
        c, _ = left[a, b]
        # The shared direction a->c is opposite c->a in the exiting frame.
        turn += left[a, c][1] - (left[c, a][1]+3)
        b = c
    assert b == start
    return (turn+3) % 6 - 3, len(seen)


def ball(graph, start, r):
    dist = {start: 0}
    queue = deque([start])
    while queue:
        x = queue.popleft()
        if dist[x] < r:
            for y in graph[x]:
                if y not in dist:
                    dist[y] = dist[x]+1
                    queue.append(y)
    return set(dist)


def wasserstein(graph, a, b, shared=F(0)):
    """Edge-cost optimal transport between uniform vertex sets.

    Integral supplies, residual shortest paths and a matching dual witness.
    No shortest-route tie can change the certified cost.
    """
    assert 0 <= shared < 1
    mass = lcm(len(a), len(b))*shared.denominator
    common = int(mass*shared)

    def weight(x, support):
        return ((mass-common)//len(support))*(x in support) + common*(x == (0, 0))

    nodes = list(graph)
    index = {x: i for i, x in enumerate(nodes)}
    supply = [weight(x, a)-weight(x, b) for x in nodes]
    source, sink = len(nodes), len(nodes)+1
    net = [[] for _ in range(len(nodes)+2)]

    def edge(i, j, cap, cost):
        net[i].append([j, cap, cost, len(net[j])])
        net[j].append([i, 0, -cost, len(net[i])-1])

    for i, x in enumerate(nodes):
        for y in graph[x]:
            edge(i, index[y], mass+1, 1)
        if supply[i] > 0:
            edge(source, i, supply[i], 0)
        elif supply[i] < 0:
            edge(i, sink, -supply[i], 0)

    remaining = sum(max(s, 0) for s in supply)
    potential = [0]*len(net)
    total = 0
    while remaining:
        dist, prev = [None]*len(net), [None]*len(net)
        dist[source] = 0
        queue = [(0, source)]
        while queue:
            d, i = heappop(queue)
            if dist[i] != d:
                continue
            for k, (j, cap, cost, _) in enumerate(net[i]):
                if not cap:
                    continue
                step = cost + potential[i] - potential[j]
                assert step >= 0
                if dist[j] is None or dist[j] > d+step:
                    dist[j] = d+step
                    prev[j] = (i, k)
                    heappush(queue, (d+step, j))
        potential = [p+d for p, d in zip(potential, dist)]
        j, amount, path = sink, remaining, []
        while j != source:
            i, k = prev[j]
            path.append((i, k))
            amount = min(amount, net[i][k][1])
            j = i
        for i, k in path:
            j, _, cost, back = net[i][k]
            net[i][k][1] -= amount
            net[j][back][1] += amount
            total += amount*cost
        remaining -= amount

    assert all(abs(potential[index[x]]-potential[index[y]]) <= 1
               for x in nodes for y in graph[x])
    assert total == -sum(p*s for p, s in zip(potential, supply))
    return F(total, mass)


def seven_bound(graph, a, b, r):
    """A single transport potential giving a lower bound for every r."""
    rays = [1, 1, 0, -1, -1, 0, 1, 1]
    phi = {(0, 0): 0}
    for k, j in graph:
        if k:
            s, t = divmod(j, k)
            phi[k, j] = (k-t)*rays[s]+t*rays[s+1]
    assert all(abs(phi[x]-phi[y]) <= 1 for x in graph for y in graph[x])
    squares = r*(r+1)*(2*r+1)//6
    assert sum(phi[x] for x in a) == squares
    assert sum(phi[x] for x in b) == r*len(b)+2*squares
    return r+F(2*squares, len(b))-F(squares, len(a))


def check_cones():
    origin = (0, 0)
    for q in (5, 6, 7):
        results = []
        for r in (1, 2, 4, 8):
            graph, left = cone(q, 3*r)
            for v in graph:
                if v[0] < 3*r:
                    turn, count = transport(left, v, next(iter(graph[v])))
                    assert count == len(graph[v]) == (q if v == origin else 6)
                    assert turn == 6-count
            a = ball(graph, origin, r)
            b = ball(graph, (r, 0), r)
            assert len(a) == 1+q*r*(r+1)//2
            assert len(b) == 1+3*r*(r+1)
            cost = wasserstein(graph, a, b)
            kappa = 1-cost/r
            if q == 6:
                assert kappa == 0
                e = F(1, r+1)
                biased = wasserstein(graph, a, b, e*e/8)
                assert (1-biased/r)/(e*e) == F(1, 8)
            elif q == 7:
                assert cost == seven_bound(graph, a, b, r) > r
            else:
                assert kappa > 0
            results.append(kappa)
        print(f"q={q}, turn={6-q:+d} sixth-turn, kappa(r=1,2,4,8):",
              ", ".join(map(str, results)))
    print("Flat common-reference control: kappa/e^2 = 1/8 at every tested scale.")


def trig(t, sine=False):
    """Two consecutive alternating sums, 0 <= t <= 1/4."""
    assert 0 <= t <= F(1, 4)
    a = [(-1)**k*t**(2*k+sine)/factorial(2*k+sine) for k in range(9)]
    return sum(a[:-1]), sum(a)


def sphere(e):
    """Enclose kappa/e^2 for uniform spherical caps of radius and separation e."""
    c0, c1 = trig(e)
    a0, a1 = trig(e/2, True)
    b0, b1 = trig(e/2)
    lo = hi = F(0)
    for k in range(12):
        m = 2*k+1
        weight = F(comb(2*k, k), 4**k*m)
        for j in range(k+1):
            n = m-2*j
            # Integral of t^n (1-t^2)^j from c to 1. The interval widens
            # monotonically as c decreases, even though the sum alternates.
            def integral(c):
                return sum((-1)**i*comb(j, i)*(1-c**(n+2*i+1))/(n+2*i+1)
                           for i in range(j+1))
            w = weight*comb(m, 2*j)*F(comb(2*j, j), 4**j)
            lo += w*a0**n*b0**(2*j)*integral(c1)/(1-c0)
            hi += w*a1**n*b1**(2*j)*integral(c0)/(1-c1)
    z = 3*e/2
    tail = z**25/(1-z*z)
    return (1-2*(hi+tail)/e)/e**2, (1-2*(lo-tail)/e)/e**2


def check_sphere():
    prior = None
    for j in range(2, 7):
        e = F(1, 2**j)
        lo, hi = sphere(e)
        assert 0 <= hi-lo < F(1, 10**8)
        assert max(abs(lo-F(1, 8)), abs(hi-F(1, 8))) < e*e
        if prior is not None:
            assert max(abs(lo-F(1, 8)), abs(hi-F(1, 8))) < prior
        prior = min(abs(lo-F(1, 8)), abs(hi-F(1, 8)))
        print(f"Sphere e={str(e):>4}, kappa/e^2 ~ {float((lo+hi)/2):.9f}"
              f"  (enclosure width {float(hi-lo):.2g})")


if __name__ == "__main__":
    check_cones()
    check_sphere()
