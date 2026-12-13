"""Independent inertial labs. Run with Python 3.10+, standard library only.

The optical model, Cayley frame maps, certified inversion and event checks
use rational arithmetic. Only integer square roots enter the clock readout.
The script tests the local fine stage. The compact coarse cover and minimax
bounds in the supplement are analytic results, not simulation claims.
"""
from fractions import Fraction as F
from math import isqrt
from random import Random

R = F(1, 2048)  # local parameter box about the reference pose
EPOCH = -4


def unit(d, i):
    return tuple(F(k == i) for k in range(d))


def add(a, b, sign=1):
    return tuple(x + sign * y for x, y in zip(a, b, strict=True))


def sup(v):
    return max(map(abs, v))


def norm2(v):
    return sum(x*x for x in v)


def matvec(a, v):
    return tuple(sum(x*y for x, y in zip(row, v, strict=True)) for row in a)


def product(a, b):
    return tuple(matvec(tuple(zip(*b)), row) for row in a)


def inverse(m):
    n = len(m)
    a = [list(row) + list(unit(n, i)) for i, row in enumerate(m)]
    for i in range(n):
        k = next(k for k in range(i, n) if a[k][i])
        a[k], a[i] = a[i], a[k]
        a[i] = [x / a[i][i] for x in a[i]]
        for k in range(n):
            if k != i:
                a[k] = [x - a[k][i]*y for x, y in zip(a[k], a[i])]
    return tuple(tuple(row[n:]) for row in a)


def algebra(D, v):
    """Boost entries first, then rotations i -> j for 1 <= i < j."""
    a = [[F(0)] * D for _ in range(D)]
    it = iter(v)
    for i in range(D):
        for j in range(i+1, D):
            a[j][i] = next(it)
            a[i][j] = (1 if i == 0 else -1) * a[j][i]
    return a


def transform(D, p):
    """Use coordinates centered at the first emission in each local chart."""
    a = algebra(D, p[D:])
    plus, minus = [tuple(add(unit(D, i), [x/2 for x in row], s)
                        for i, row in enumerate(a)) for s in (1, -1)]
    lam = product(plus, inverse(minus))
    return lambda v: add(p[:D], matvec(lam, v))


def schedule(D):
    """(emission offset, unit spatial normal) for every fine reading."""
    zero = (F(0),) * D
    axes = [unit(D-1, i) for i in range(D-1)]
    yield zero, tuple(-x for x in axes[0])
    for n in axes:
        yield zero, n
    for n in axes:
        yield unit(D, 0), n
    for i in range(1, D):
        for j in range(i+1, D):
            yield unit(D, i), axes[j-1]


def jacobian(D, plan, unknown_unit=False):
    p = D*(D+1)//2 + int(unknown_unit)
    rows = []
    for y, n in plan:
        row = []
        for i in range(p):
            v = unit(p, i)
            dz = add(v[:D], matvec(algebra(D, v[D:]), y))
            if unknown_unit and i == p-1:
                dz = y  # infinitesimal relative change of unit
            row.append(dz[0] + matvec((n,), dz[1:])[0])
        rows.append(tuple(row))
    return tuple(rows)


def arrival_bin(z, receiver, start, depth):
    """Exact floor of 2^depth * (arrival - start), with no real oracle."""
    scale = 1 << depth
    a = (z[0] - start)*scale
    b = norm2(add(z[1:], receiver, -1))*scale**2
    k = a.numerator // a.denominator + isqrt(b.numerator // b.denominator)
    return k + int((k + 1 - a)**2 <= b)


def readings(D, plan, params, depth):
    pose = transform(D, params)
    out = []
    for y, n in plan:
        q = add(y[1:], n, -1)
        k = arrival_bin(pose(y), q, y[0] + F(1, 2), depth)
        assert 0 <= k < 1 << depth
        out.append(k)
    return tuple(out)


def bounds(D, inv):
    """Uniform sup-norm error bounds. W bounds the change for a unit probe."""
    d = D - 1
    g = 1/(1-d*R/2)
    V, W = 1+d*g, 1+d*g*g
    M = max(sum(map(abs, row)) for row in inv)
    q = M * (D*d*(g*g-1) + 2*d*V*R*W)
    assert M <= 4 and D*V*R < F(1, 2) and q < F(1, 2)
    return M, q, g


def recover(D, plan, code, depth, inv):
    """Projected contraction. Receives only the integer bins, never the pose."""
    M, q, g = bounds(D, inv)
    scale = 1 << depth
    point = (F(0),)*len(code)
    err = R
    for _ in range(depth):
        pred = readings(D, plan, point, depth)
        step = matvec(inv, add(code, pred, -1))
        point = tuple(min(R, max(-R, x + dx/scale))
                      for x, dx in zip(point, step))
        err = q*err + M/scale  # two midpoint errors of half a tick
    return point, err, g


def label(x, y, tol=0):
    """Each coordinate of the difference is uncertain by at most tol."""
    t, *s = add(y, x, -1)
    margin = len(x)*tol
    if abs(t) > margin and (abs(t)-margin)**2 > norm2(s):
        return "future" if t > 0 else "past"
    if (abs(t)+margin)**2 < norm2(s):
        return "space"
    return "?"


def event(w):
    return (w[0]-EPOCH,) + w[1:]


def midpoint(x, depth):
    scale = 1 << depth
    return tuple(F(2*(z*scale//1)+1, 2*scale) for z in x)


def test(D):
    d, p = D-1, D*(D+1)//2
    plan = list(schedule(D))
    assert len(plan) == p
    J = jacobian(D, plan)
    inv = inverse(J)
    assert product(inv, J) == tuple(unit(p, i) for i in range(p))
    M, q, g = bounds(D, inv)
    print(f"D={D} rank={p} inverse norm={M} contraction <= {float(q):.5f}")
    # One extra receipt at the second epoch separates scale from boost.
    extra = (unit(D, 0), plan[0][1])
    ext = jacobian(D, plan + [extra], unknown_unit=True)
    assert product(inverse(ext), ext) == tuple(unit(p+1, i) for i in range(p+1))
    print(f"  unknown relative clock unit: rank={p+1}")
    rng = Random(101+D)
    cases = [(F(0),)*p, (R,)*p, (-R,)*p]
    cases += [tuple(F(rng.randrange(-64, 65), 64)*R for _ in range(p))
              for _ in range(4)]
    depths = (12, 16, 20, 24)
    counts = [0]*len(depths)
    for params in cases:
        actual = transform(D, params)
        origin = actual((F(0),)*D)
        def sample():
            return tuple(F(rng.randrange(1 << 26), 1 << 26) for _ in range(D))
        pairs = [(sample(), sample()) for _ in range(128)]
        # Near a light cone of the identity, where abstention is important.
        for k in range(4, 28):
            for side in (-1, 0, 1):
                x = (F(1, 4),)*D
                y = (F(1, 2) + F(side, 1 << k), F(1, 2)) + x[2:]
                pairs.append((x, y))
        truth = [label(actual(event(x)), event(y)) for x, y in pairs]
        old = ["?"]*len(pairs)
        last = None
        for idx, n in enumerate(depths):
            code = readings(D, plan, params, n)
            if last is not None:
                assert last == tuple(x >> (n-depths[idx-1]) for x in code)
            last = code
            recovered, err, _ = recover(D, plan, code, n, inv)
            assert sup(add(params, recovered, -1)) <= err
            estimate = transform(D, recovered)
            # Event time is at most 5 units after the first calibration pulse.
            delta = (1+5*d*g*g)*err + (1+d*R*g+1)*F(1, 2 << n)
            for i, (x, y) in enumerate(pairs):
                ex = estimate(event(midpoint(x, n)))
                ey = event(midpoint(y, n))
                z = add(actual(event(x)), origin, -1)
                w = event(x)
                assert norm2(z[1:])-z[0]**2 == norm2(w[1:])-w[0]**2
                assert sup(add(add(ex, ey, -1), add(actual(w), event(y), -1), -1)) <= delta
                seen = label(ex, ey, delta)
                if seen != "?":
                    assert seen == truth[i] and old[i] in ("?", seen)
                    old[i] = seen
            counts[idx] += sum(v != "?" for v in old)
    N = len(cases)*len(pairs)
    assert counts == sorted(counts) and 0 < counts[-1] < N
    print(f"  certified / {N} (stress sample, retaining prefixes): {dict(zip(depths, counts))}")


if __name__ == "__main__":
    for dimension in (2, 4):
        test(dimension)
    print("Exact local calibration, event bounds and all issued labels verified.")
