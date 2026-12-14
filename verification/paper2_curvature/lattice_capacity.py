"""Corner support and radial entropy cost. Open paths, squares and cubes.

Rational weight and flux checks for all eight-cell words, coefficient
recurrences for larger endpoint laws. Entropies for display use floats.
"""

from fractions import Fraction as F
from itertools import product
from math import fsum, log, prod

from boundary_reach import endpoint, mean
from lattice_controller import box, moves


def fields(shape, r):
    d = len(shape)
    assert 2 <= r <= min(shape)
    area = [d*t**(d-1) for t in range(1, r)]
    resistance = sum(F(1, a) for a in area)
    ramp = [F(2)]
    for a in area:
        ramp.append(ramp[-1]-1/(a*resistance))
    assert ramp[-1] == 1
    assert sum(a*(x-y)**2 for a, x, y in zip(area, ramp, ramp[1:])) == 1/resistance
    shell = [max(x) for x in product(*(range(n) for n in shape))]
    return [ramp[min(t, r-1)] for t in shell], 1/resistance, shell


def mixture(a):
    hot, cold = endpoint(a), endpoint([1/t for t in a])
    assert mean(cold) < 1 < mean(hot)
    alpha = (1-mean(cold))/(mean(hot)-mean(cold))
    p = [alpha*u+(1-alpha)*v for u, v in zip(hot, cold)]
    assert mean(p) == sum(p) == 1
    return p, alpha


def audit(shape, r):
    n = prod(shape)
    a, capacity, shells = fields(shape, r)
    region = [i for i in range(n) if shells[i] < r]
    edges, _ = box(shape)
    differences = sum((a[i]-a[j])**2 for i, j in edges)
    assert differences == capacity
    w = F(1, 1+9*len(edges))
    words = [x for x in product(range(4), repeat=n) if sum(x) == n]
    ids = {x: i for i, x in enumerate(words)}
    raw = [prod(t**level for t, level in zip(a, x)) for x in words]
    p0, alpha = mixture(a)
    inv = [1/t for t in raw]
    high, low = sum(raw), sum(inv)
    p = [alpha*u/high+(1-alpha)*v/low for u, v in zip(raw, inv)]
    assert p0 == [sum(m for x, m in zip(words, p) if x[0] == i) for i in range(4)]

    # Apply the original hidden kernel, with each undirected transition
    # counted exactly once. Then recover the target by a single pulse.
    pt = p.copy()
    send = [dict() for _ in words]
    upper = lower = F(0)
    for i, x in enumerate(words):
        for y in moves(x, edges):
            j = ids[y]
            if p[i] == p[j]:
                continue
            assert all(t in region for t in range(n) if x[t] != y[t])
            u, v = (i, j) if p[i] < p[j] else (j, i)
            diff = p[v]-p[u]
            assert diff <= p[u]
            pt[u] += w*diff
            pt[v] -= w*diff
            send[u][v] = w*diff
            upper += diff**2/p[u]
            lower += 2*diff**2/(p[u]+p[v])
    out = pt.copy()
    rules = {}
    for i, x in enumerate(words):
        assert 0 < pt[i] and sum(send[i].values()) <= pt[i]
        observed = tuple(x[t] for t in region)
        rule = {}
        for j, flow in send[i].items():
            rule[tuple(words[j][t] for t in region)] = flow/pt[i]
            out[i] -= flow
            out[j] += flow
        assert rules.setdefault(observed, rule) == rule
    assert out == p
    lower -= sum((x-y)**2/y for x, y in zip(pt, p))/w
    # diff^2/min <= (p_i+p_j)*gradient^2/2 for each changed pair.
    # Per spatial edge each configuration has at most two neighbors.
    assert 0 < lower <= upper <= capacity
    def entropy(law):
        return -fsum(float(x)*log(float(x)) for x in law if x)
    phi = (entropy(pt)-entropy(p))/float(9*w)
    assert float(lower/9)-1e-11 <= phi <= float(upper/9)+1e-11
    print(f"{shape}, reach {r}, {len(words)} words: exact stationarity, "
          f"Phi {phi:.7f}, ceiling {float(capacity/9):.7f}")


if __name__ == "__main__":
    for shape, r in [((8,), 4), ((2, 4), 2), ((2, 2, 2), 2)]:
        audit(shape, r)
    print("d   L   r   mean    p0*p3/(p1*p2)    capacity/9")
    for d, sizes in [(1, (32, 128, 512)), (2, (8, 16, 22)), (3, (4, 6, 8))]:
        for L in sizes:
            r = L//2
            a, cap, _ = fields((L,)*d, r)
            p, _ = mixture(a)
            odds = p[0]*p[3]/(p[1]*p[2])
            assert odds > 1
            print(f"{d} {L:3} {r:3}   {mean(p)!s}       "
                  f"{float(odds):.7f}       {float(cap/9):.7f}")
