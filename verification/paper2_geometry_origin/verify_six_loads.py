"""Rational B9 controls. Six independent symmetric loads with an internal
scalar wave, a matched-speed non-gauge model, and a split-speed model."""
from fractions import Fraction as Q
from itertools import product

def rank(rows):
    rows = [list(map(Q, row)) for row in rows]
    r = 0
    for col in range(len(rows[0])):
        hit = next((i for i in range(r, len(rows)) if rows[i][col]), None)
        if hit is None:
            continue
        rows[r], rows[hit] = rows[hit], rows[r]
        a = rows[r][col]
        rows[r] = [b/a for b in rows[r]]
        for i in range(r+1, len(rows)):
            a = rows[i][col]
            rows[i] = [x-a*y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def einstein(k, expected, physical):
    # Exact columns of 2G. Check all gauge vectors, all Bianchi contractions,
    # and rejection of a time-dependent pure 00 drive.
    n = len(k)
    s = [-1]+[1]*(n-1)
    up = [a*b for a, b in zip(s, k)]
    k2 = sum(x*y for x, y in zip(k, up))
    pairs = [(i, j) for i in range(n) for j in range(i, n)]
    def apply(h):
        tr = sum(s[i]*h[i][i] for i in range(n))
        kh = [sum(a*b for a, b in zip(row, up)) for row in h]
        kkh = sum(a*b for a, b in zip(kh, up))
        G = [[k2*h[i][j]-k[i]*kh[j]-k[j]*kh[i]+k[i]*k[j]*tr
              -int(i == j)*s[i]*(k2*tr-kkh) for j in range(n)] for i in range(n)]
        assert all(sum(a*b for a, b in zip(row, up)) == 0 for row in G)
        return [G[i][j] for i, j in pairs]
    image = []
    for i, j in pairs:
        h = [[0]*n for _ in range(n)]
        h[i][j] = h[j][i] = 1
        image.append(apply(h))
    gauge = []
    for a in range(n):
        h = [[k[i]*(j == a)+k[j]*(i == a) for j in range(n)] for i in range(n)]
        gauge.append([h[i][j] for i, j in pairs])
        assert not any(apply(h))
    assert rank(image) == expected and rank(gauge) == n
    assert len(pairs)-expected-n == physical
    assert rank(image+[[1]+[0]*(len(pairs)-1)]) == expected+1
    print("2G at", k, "rank", expected, "kernel modulo gauge", physical)


def geometry():
    # Coordinates xx yy zz xy yz zx. TT at k parallel to z.
    constraints = [(0, 0, 0, 0, 0, 1), (0, 0, 0, 0, 1, 0),
                   (0, 0, 1, 0, 0, 0), (1, 1, 1, 0, 0, 0)]
    assert rank(constraints) == 4
    # A TT projection of axial data can be rank two off axis.
    u, v = (1, -1, 0), (1, 1, -2)
    assert sum(u) == sum(v) == sum(x*y for x, y in zip(u, v)) == 0
    assert rank([[3*x*x-y*y for x, y in zip(u, v)],
                 [2*x*y for x, y in zip(u, v)]]) == 2
    # Off-shell forced response at positive graph eigenvalue 2 and omega^2=1.
    for speeds in ((1,)*6, (1, 1, 2, 3, 4, 4)):
        response = [[Q(int(i == j), 2*speeds[i]-1) for i in range(6)] for j in range(6)]
        assert rank(response) == 6 and response[2][2]  # zz source passes
        assert (response[0][0] == response[3][3]) == (len(set(speeds)) == 1)
        assert max(speeds)*12 < 4*16  # leapfrog dt=1/4 on a 3D grid
    print("Full rank 6 with matched or split speeds. TT constraints rank 4. Oblique projection rank 2.")


def edges():
    # One positive orientation per undirected axial or face-diagonal edge.
    unit = [tuple(int(i == j) for j in range(3)) for i in range(3)]
    for i, direction in enumerate(unit):
        yield i, Q(1), direction
    for h, (i, j) in enumerate(((0, 1), (1, 2), (2, 0)), 3):
        for s in (1, -1):
            yield h, Q(s, 2), tuple(a+s*b for a, b in zip(unit[i], unit[j]))


def closed():
    sites = list(product(range(3), repeat=3))
    origin = sites[0]
    ports = list(edges())
    def move(x, d):
        return tuple((a+b) % 3 for a, b in zip(x, d))

    def field(u, h):
        du = dict.fromkeys(sites, Q(0))
        dh = {(x, a): Q(0) for x in sites for a in range(6)}
        for x in sites:
            for a, slope, d in ports:
                y = move(x, d)
                jump = u[y]-u[x]
                factor = 1+slope*h[x, a]/2
                assert factor > 0
                force = factor**2*jump
                du[x] -= force
                du[y] += force
                dh[x, a] += slope*factor*jump**2/2
        return du, dh

    h = {(x, a): Q(0) for x in sites for a in range(6)}
    rows = []
    for _, _, d in ports:
        u = {x: int(x == move(origin, d)) for x in sites}
        _, dh = field(u, h)
        rows.append([dh[origin, a] for a in range(6)])
    assert rank(rows) == 6
    # Exchange work at a nontrivial state by differentiating wave energy
    # edge by edge, and the record Hamiltonian via its equations of motion.
    u = {x: Q(i % 5, 7) for i, x in enumerate(sites)}
    p = {x: Q(i % 3-1, 4) for i, x in enumerate(sites)}
    h = {key: Q(i % 7-3, 8) for i, key in enumerate(h)}
    pi = {key: Q(i % 5-1, 3) for i, key in enumerate(h)}
    du, dh = field(u, h)
    wave_dot = -sum(p[x]*du[x] for x in sites)
    record_force = {key: -dh[key] for key in h}
    record_dot = 0
    for x in sites:
        for a, slope, d in ports:
            y = move(x, d)
            f = 1+slope*h[x, a]/2
            wave_dot += f**2*(u[y]-u[x])*(p[y]-p[x])+f*slope*pi[x, a]*(u[y]-u[x])**2/2
        for _, _, d in ports[:3]:
            y = move(x, d)
            for a in range(6):
                grad = h[y, a]-h[x, a]
                record_force[x, a] += grad
                record_force[y, a] -= grad
                record_dot += grad*(pi[y, a]-pi[x, a])
    record_dot += sum(record_force[key]*pi[key] for key in h)
    assert wave_dot == -record_dot != 0
    print("3^3 coupled graph, local source rank 6, opposite energy rates", wave_dot, record_dot)


def evolution():
    # Linearized free modes initialized independently at the same k.
    for speeds in ((1,)*6, (1, 1, 2, 3, 4, 4)):
        columns = []
        for i in range(6):
            prev, now = Q(0), Q(1)
            for _ in range(32):
                after = (2-Q(2*speeds[i], 16))*now-prev
                assert 8*(after-now)**2+speeds[i]*after*now == 8
                prev, now = now, after
            columns.append([now*int(i == j) for j in range(6)])
        assert rank(columns) == 6
        assert (columns[0][0] == columns[3][3]) == (speeds[0] == speeds[3])
    print("Six independent free responses after 32 steps in both models, exact energy")


if __name__ == "__main__":
    einstein((Q(13, 10), 0, 0, 1), 6, 0)
    einstein((1, 0, 0, 1), 4, 2)
    einstein((1, 0, 1), 3, 0)
    einstein((3, 1, 2, 2), 4, 2)
    geometry()
    closed()
    evolution()
