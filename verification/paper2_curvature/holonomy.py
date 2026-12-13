"""Exact finite checks for holonomy.md. Angles are in turns. Python 3.10+."""
from fractions import Fraction as F
from itertools import product


def wrap(x):
    return (x + F(1, 2)) % 1 - F(1, 2)


def triangle(h, opening=None):
    # (station i, station j, forward tangent on departure and on arrival).
    # Spherical triangle has aperture h. A flat isosceles triangle with
    # opening a has angle corrections +/- a/2 along its chord.
    a = F(0) if opening is None else opening
    c = h if opening is None else opening
    return ((0, 1, F(0), -F(1, 4)), (1, 2, a/2, -a/2),
            (2, 0, F(1, 4), F(1, 2)+c))


def bearings(edges, sign, axes):
    for i, j, u, v in edges:
        x, y = u-axes[i], v-axes[j]
        if sign == -1:
            x, y = y+F(1, 2), x+F(1, 2)
        yield x
        yield y


def loop(data):
    return wrap(sum(data[1::2])-sum(data[::2]))


def stamp(x, n):
    m = 1 << n
    return F(round(x*m) % m, m)


def estimate(loops):
    # x = (f0/f)^2. The prior keeps the loop in one principal branch.
    def odd(x):
        return (loops[1, x] - loops[-1, x])/2
    return (4*odd(F(1, 4))-odd(F(1)))/3


def run(h, curved, n, epsilon, common, mismatch, axes):
    edges = triangle(h, None if curved else h/2)
    geometric = h if curved else F(0)
    loops = {}
    for sign, x in product((1, -1), (F(1), F(1, 4))):
        data = list(bearings(edges, sign, axes))
        assert loop(data) == sign*geometric
        # Even, odd achromatic and odd dispersive angular contamination.
        # For this test place the entire perturbation at one readout.
        data[3] += (1+x)/64 + sign*(common + mismatch + x/32)
        target = sign*geometric + (1+x)/64 + sign*(common + mismatch + x/32)
        e = epsilon+F(1, 2 << n)
        assert abs(target)+6*e < F(1, 2)
        # Every corner of the six independent angular error intervals.
        corners = []
        for signs in product((-1, 1), repeat=6):
            word = [stamp(a+s*epsilon, n) for a, s in zip(data, signs)]
            assert abs(loop(word)-target) <= 6*e
            corners.append(loop(word))
        # Choose the worst compatible corner for the filtered difference.
        positive = sign*(1 if x == F(1, 4) else -1)*mismatch > 0
        loops[sign, x] = max(corners) if positive else min(corners)
    value = estimate(loops)
    assert abs(value-geometric-common-mismatch) <= 10*e
    return value


def controls():
    # Affine in the flat opening a. Two distinct exact witnesses check
    # the coefficients of each raw reading for the length-matched mimic.
    for h, a, sign in product((F(1, 16), F(1, 8)), (F(1, 24), F(1, 12)), (1, -1)):
        flat = triangle(h, a)
        steering = ((0, 0), (-a/2, a/2), (0, h-a))
        mimic = [(i, j, u+du, v+dv) for (i, j, u, v), (du, dv) in zip(flat, steering)]
        axes = (F(2, 17), -F(3, 13), F(1, 19))
        assert list(bearings(mimic, sign, axes)) == list(bearings(triangle(h), sign, axes))
    # Four independent aggregate reading errors. Show the bound is tight
    # for independent continuous interval errors before imposing a digit grid.
    keys = list(product((1, -1), (F(1), F(1, 4))))
    assert max(abs(estimate(dict(zip(keys, v)))) for v in product((-6, 6), repeat=4)) == 10


if __name__ == "__main__":
    controls()
    small, large = F(1, 16), F(1, 8)
    n, epsilon, delta = 10, F(1, 4096), F(1, 512)
    radius = 20*(epsilon+F(1, 2 << n)) + delta
    assert large-small > 2*radius
    print(f"{48*n} retained bits, differential radius {radius} turns")
    for curved in (False, True):
        for axes in ((0, 0, 0), (F(4, 9), F(1, 7), -F(2, 5))):
            def observe(h, offset):
                return run(h, curved, n, epsilon, F(1, 64), offset, axes)
            difference = observe(large, delta/2)-observe(small, -delta/2)
            true_gap = large-small if curved else F(0)
            assert abs(difference-true_gap) <= radius
            assert (abs(difference) > radius) == curved
            print("sphere" if curved else "flat", "estimated change", difference)
    print("PASS: gauge, reversal, dispersion, bounds and achromatic mimic")
