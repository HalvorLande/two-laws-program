"""Check the relative-shear area functional of a symmetric spherical diamond.

Lengths are in units of a. The returned K multiplies (m/m_P)^2 in the
quadratic proxy. It has no decoder, error probability or information units.
See area_tail.md for the integral, the grazing tail and conventions.
"""

import math
from functools import lru_cache

import numpy as np


@lru_cache(maxsize=None)
def _rule(order):
    nodes, weights = np.polynomial.legendre.leggauss(order)
    return tuple(zip(nodes.tolist(), weights.tolist()))


def _integral(f, lo, hi, order):
    half = (hi - lo) / 2
    mid = (hi + lo) / 2
    return half * math.fsum(w * f(mid + half * x) for x, w in _rule(order))


def _primitive(b, q, t):
    """Integral from -infinity to t of 3 b^2 (q+x)^2 / (b^2+x^2)^(5/2)."""
    d = math.hypot(b, t)
    v = t / d
    # Avoid subtracting nearly equal numbers in 1 + v on incoming rays.
    w = b * b / (d * (d - t)) if t < 0 else 1 + v
    return (q / b * w) ** 2 * (2 - v) - 2 * q * b * b / d**3 + w * (1 - v + v * v)


def _shear_moment(b, p, s):
    """Return A(r) = -integral_0^r t^2 Delta C_11(t) dt for a fixed ray."""
    base = 2 * _primitive(b, p, -p)
    entry = _primitive(b, p, -s)
    exit_tail = _primitive(b, -p, -s)

    def moment(r):
        t = r - p
        if t <= -s:
            near = _primitive(b, p, t)
        elif t < s:
            near = entry  # No Weyl source inside the uniform sphere.
        else:
            near = entry + exit_tail - _primitive(b, -p, -t)
        return near + _primitive(b, p, -r - p) - base

    return moment


def _radial(b, p, radius, order):
    s = math.sqrt(max(0.0, 1 - b * b))
    moment = _shear_moment(b, p, s)

    def integrand(r):
        return (radius - r) * moment(r)**2 / r**3

    breaks = {0.0, radius, p, p - s, p + s}
    offset = max(b, 1.0)
    while offset < radius:
        if p > offset:
            breaks.add(p - offset)
        if p + offset < radius:
            breaks.add(p + offset)
        offset *= 2
    points = sorted(breaks)
    return math.fsum(_integral(integrand, x, y, order) for x, y in zip(points, points[1:]))


def area_coefficient(dx_a, clearance=2.0, order=20):
    """K at R/a = z + clearance, z = dx/(2a), for well-separated spheres."""
    z = dx_a / 2
    if not (math.isfinite(z) and math.isfinite(clearance) and z >= 2 and clearance >= 1):
        raise ValueError("Use finite dx/a >= 4 and (R - dx/2)/a >= 1")
    radius = z + clearance

    def core(s):
        b = math.sqrt(1 - s * s)
        p = math.sqrt(z * z - b * b)
        return s / (z * p) * _radial(b, p, radius, order)

    def annulus(b):
        p = math.sqrt(z * z - b * b)
        return b / (z * p) * _radial(b, p, radius, order)

    def outer(mu):
        return _radial(z * math.sqrt(1 - mu * mu), z * mu, radius, order)

    # Integrate both poles by reflection. Dyadic b panels resolve the whole
    # logarithmic tail as the apparent angular size of the sphere shrinks.
    pieces = [_integral(core, 0, 1, order), _integral(outer, 0, math.sqrt(3) / 2, order)]
    lo = 1.0
    while lo < z / 2:
        hi = min(2 * lo, z / 2)
        pieces.append(_integral(annulus, lo, hi, order))
        lo = hi
    return 2 * math.pi * radius * math.fsum(pieces)


def check_moment():
    """Compare the primitive with direct integration through and outside a core."""
    p = 5.0
    for b in (0.4, 1.0, 1.7):
        s = math.sqrt(max(0.0, 1 - b * b))
        moment = _shear_moment(b, p, s)

        def source(r):
            near = 0.0 if abs(r - p) < s else (b*b + (r - p)**2)**-2.5
            far = (b*b + (r + p)**2)**-2.5
            return 3 * r*r * b*b * (near - far)

        for end in (1.0, p, p + 2):
            cuts = sorted({0.0, end, *(x for x in (p - s, p, p + s) if x < end)})
            direct = sum(_integral(source, x, y, 48) for x, y in zip(cuts, cuts[1:]))
            assert math.isclose(moment(end), direct, rel_tol=1e-10, abs_tol=1e-12)


def main():
    check_moment()
    print("Symmetric relative-shear proxy K, z = dx/(2a), lambda = (R - dx/2)/a")
    print("    dx/a    lambda=1    lambda=2    lambda=3   K(R=dx)/(dx/a)^2")
    rows = {}
    for dx_a in (20, 250, 500, 2000, 32000, 256000):
        z = dx_a / 2
        row = []
        for clearance in (1, 2, 3, z):
            k = area_coefficient(dx_a, clearance)
            coarse = area_coefficient(dx_a, clearance, order=12)
            assert math.isclose(k, coarse, rel_tol=2e-8), (dx_a, clearance, k, coarse)
            row.append(k if clearance != z else k / dx_a**2)
        rows[dx_a] = row
        print(f"{dx_a:8d} {row[0]:11.6f} {row[1]:11.6f} {row[2]:11.6f} {row[3]:18.6f}")

    assert math.isclose(rows[250][1], 85.517272, abs_tol=1e-6)
    assert math.isclose(rows[500][1], 86.880301, abs_tol=1e-6)
    assert math.isclose(rows[256000][3], 9 * math.pi / 4, rel_tol=3e-5)
    for i in range(3):
        slope = (rows[256000][i] - rows[32000][i]) / math.log(8)
        print(f"lambda={i+1}  finite log slope = {slope:.6f}  limit = {math.pi/2:.6f}")
        assert math.isclose(slope, math.pi / 2, rel_tol=0.005)
    print("Passed direct moment, quadrature refinement, finite values and scaling checks.")


if __name__ == "__main__":
    main()
