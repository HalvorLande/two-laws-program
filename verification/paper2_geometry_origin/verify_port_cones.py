"""Controls for port_cones.md. Python 3.10+, standard library, no file writes."""

from fractions import Fraction as Q
from itertools import product
from math import acos, cos, isclose, pi, sin, sqrt


def moments():
    ports = ((1, 0), (0, 1), (1, 1), (1, -1))

    def form(c):
        return tuple(sum(w*x[i]*x[j] for w, x in zip(c, ports))
                     for i, j in ((0, 0), (0, 1), (1, 1)))

    def laplace_at_pi_pi(c):
        return sum(4*w*((x+y) % 2) for w, (x, y) in zip(c, ports))

    a, b = (4, 4, 1, 1), (2, 2, 2, 2)
    assert form(a) == form(b) == (6, 0, 6)
    assert (laplace_at_pi_pi(a), laplace_at_pi_pi(b)) == (32, 16)
    assert form(tuple(2*x for x in a)) == (12, 0, 12)
    assert tuple(Q(x, 2) for x in (12, 0, 12)) == form(a)
    # Cross-port coupling can cancel in the second moment.
    cross = tuple(Q(x-y, 2) for x, y in zip(a, b))
    assert form(cross) == (0, 0, 0)
    assert all(x*y > z*z for x, y, z in zip(a, b, cross))
    # Equal diagonal stiffness, nonzero derivative coupling.
    assert form((1, 0, 0, 0)) == (1, 0, 0)
    # Generalized eigenvalue discriminant for symmetric 2x2 forms
    # given as (11, 12, 22). Each ray needs a repeated root.
    def split(h, s):
        a, b, c = h
        u, v, w = s
        return (a*w+c*u-2*b*v)**2 - 4*(a*c-b*b)*(u*w-v*v)
    assert split((1, 0, 1), (6, 1, 6)) == 4
    assert split((2, 1, 2), (12, 6, 12)) == 0
    assert split((2, 1, 2), (12, 0, 12)) > 0
    # On-site locking with unequal gradient terms. Use the stable
    # rationalized lower eigenvalue to see the acoustic average.
    for ax, ay in ((1, 4), (2, 6)):
        h = 1.e-4
        l = 2*(1-cos(h))
        trace = 2+(ax+ay)*l
        root = sqrt(4+((ax-ay)*l)**2)
        low = 2*((ax+ay)*l+ax*ay*l*l)/(trace+root)
        assert abs(low/h**2 - (ax+ay)/2) < 1.e-6
    print("Port moments: redundant ports, common and split clocks, coupling and locking")


def twist():
    alpha = 1/8
    mu = 6 - 2*sqrt(5)
    m = acos(1-alpha*mu/2)

    def band(k, sign):
        x, y, z = k
        d, e = cos(z)-cos(x), cos(y)
        r = sqrt(d*d+e*e)
        return 6+sign*2*r

    def omega2(k):
        return acos(1-alpha*band(k, -1)/2)**2

    assert band((0, 0, 0), -1) == 4
    assert isclose(band((0, 0, pi), -1), mu)
    curvature = []
    for j, w in enumerate((2, 1, 2)):
        h = 1.e-3
        q = [0, 0, pi]
        q[j] += h
        coeff = (omega2(q)-m*m)/h**2
        assert abs(coeff - alpha*m*w/(sin(m)*sqrt(5))) < 1.e-7
        curvature.append(coeff)
    assert abs(curvature[0]/curvature[1]-2) < 1.e-5

    # Independent action on parity amplitudes using actual signed ports.
    # theta_j are dual to the three port steps. Parity uses physical x.
    count = 0
    for k in product((0., .17, .59, 1.27, 1.8, 2.71, pi), repeat=3):
        x, y, z = k
        d, e = cos(z)-cos(x), cos(y)
        r = sqrt(d*d+e*e)
        for sign in (-1, 1):
            val = band(k, sign)
            assert mu-1.e-12 <= val <= 12-mu+1.e-12
            for s in (0, 1):
                vec = [0, 0]
                vec[s] = 1
                out = []
                for parity in range(2):
                    acc = 6*vec[parity]
                    for angle, flip, toggle in ((x, 1, 1), (y, parity, 0), (z, 0, 1)):
                        acc -= 2*cos(angle)*(-1)**flip*vec[parity ^ toggle]
                    out.append(acc)
                if s == 0:
                    col = out
                else:
                    assert abs((col[0]-val)*(out[1]-val)-out[0]*col[1]) < 1.e-12
            grad = [sign*2*a/r for a in (d*sin(x), -e*sin(y), -d*sin(z))]
            speed2 = alpha*sum(a*a for a in grad)/(4*val*(1-alpha*val/4))
            bound = alpha*(1-val/12)/(1-alpha*val/4)
            assert speed2 <= bound+1.e-12 and bound < alpha
            count += 1
    print(f"Odd twist: {count} branch samples, gap {mu:.9f}, frequency {m:.9f}")
    print("Quadratic coefficients:", *(round(x, 9) for x in curvature))


def lift():
    # Static a=1, b=q=0, all fluxes zero, hence g=0 everywhere.
    # All transverse rows are identical in their mask coordinates.
    # For the data difference, y is the history direction.
    # The previous-input storage bit has no effect when q=0.
    true_mask = (1, 0, 0, 0)

    def update(mask, data):
        nxt = mask[1:] + (0,)
        return nxt, {(x+1, z+1, y) for x, z, y in data} if mask[0] else set()

    def shift(cells, dy):
        return {(x, z, y+dy) for x, z, y in cells}

    for dy in (0, 1):
        a = b = true_mask
        now, old = {(0, 0, 0)}, set()
        for t in range(1, 97):
            f, delta = update(a, now)
            nxt = tuple(x ^ y for x, y in zip(b, f))
            data = old ^ delta
            history = shift(now, dy)
            assert (t, t, 0) in data and nxt == true_mask
            assert all(abs(x) <= t and abs(z) <= t for x, z, _ in data)
            # Invert using only the two new layers.
            inv_now = shift(history, -dy)
            inv_f, inv_delta = update(a, inv_now)
            assert inv_now == now and data ^ inv_delta == old
            assert tuple(x ^ y for x, y in zip(nxt, inv_f)) == b
            a, b = nxt, a
            now, old = data, history
    print("Invalid masks: both history lifts transmit the extreme (1,1) for 96 ticks")


def linear():
    # A Laurent polynomial over F_2 is its finite set of exponents.
    one, zero = {(0, 0)}, set()

    def mul(a, b):
        out = set()
        for x, y in a:
            out ^= {(x+u, y+v) for u, v in b}
        return out

    def compose(a, b):
        return tuple(mul(a[2*i], b[j]) ^ mul(a[2*i+1], b[j+2])
                     for i, j in product((0, 1), repeat=2))

    identity = (one, zero, zero, one)
    f = {(1, 0), (-1, 0), (0, 1), (0, -1)}
    g = {(5, 0)}
    shear = (one, g, zero, one)
    matrix = compose(compose(shear, (f, one, one, zero)), shear)
    assert compose(shear, shear) == identity
    assert matrix[0] ^ matrix[3] == f
    assert mul(matrix[0], matrix[3]) ^ mul(matrix[1], matrix[2]) == one
    assert max(x for x, y in set.union(*matrix)) == 10
    power = identity
    for t in range(1, 49):
        power = compose(matrix, power)
        support = set.union(*power)
        assert max(abs(x)+abs(y) for x, y in support) <= t+10
        for a, b in product(range(-2, 3), repeat=2):
            h = max(a*x+b*y for x, y in support)
            assert h >= t*max(abs(a), abs(b))
    # This wire has a genuinely fractional limiting displacement.
    mix = (zero, {(1, 0)}, {(0, 1)}, zero)
    assert compose(mix, mix) == ({(1, 1)}, zero, zero, {(1, 1)})
    print("Linear CA: 48 powers x 25 directions, cancellation and half-speed controls")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    moments()
    twist()
    lift()
    linear()
