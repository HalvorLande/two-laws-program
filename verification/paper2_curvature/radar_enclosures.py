"""Enclose actual radar products on symmetric rings. Python 3.10+, stdlib.

Use unit curvature radius and c=1. The marks lie at exp_p(±r e_i), exp_p(±r e_j).
In the ultrastatic product the stations are static on the unit sphere. In
de Sitter space these marks lie on the t=0 unit 3-sphere. The common ambient
time vector U is parallel along that sphere. The geodesic through X is
X cosh(tau) + U sinh(tau). Its null separation from Y requires
cos(d) cosh(tau) = 1, where X.Y = cos(d). Thus in both examples the emission
and reception times are opposite, and the negative product P equals tau².

Compute P from these exact light paths. A separate residual bound checks
the small-radius expansions on the entire interval 0 < r <= 1/4.
"""

from fractions import Fraction as F
from math import factorial

from ranges import cos_bounds


def light_product(r, de_sitter, diagonal):
    """Bisection in z=P. All comparisons use rational Taylor enclosures."""
    assert 0 < r <= F(1, 4)
    if diagonal and not de_sitter:
        return 4*r*r, 4*r*r
    # For sides cos(d)=cos²(r)=(1+cos(2r))/2. For diameters d=2r.
    a, b = cos_bounds(2*r)
    if not diagonal:
        a, b = (1+a)/2, (1+b)/2
    # cos(sqrt(z)) decreases, cosh(sqrt(z)) increases, on [0,1].
    # At z=1 the former is below 7/8 and the latter exceeds 8/7.
    assert F(7, 8) <= a <= b < 1
    lo, hi = F(0), F(1)
    for _ in range(80):
        z = (lo+hi)/2
        term = value = F(1)
        for j in range(1, 15):
            term *= (z if de_sitter else -z) / ((2*j-1)*(2*j))
            value += term
        # The tail is at most twice its first term in absolute value.
        err = 2*abs(term)*z / (29*30)
        if de_sitter:
            lower, upper = a*(value-err)-1, b*(value+err)-1
        else:
            lower, upper = a-value-err, b-value+err
        if upper < 0:
            lo = z
        elif lower > 0:
            hi = z
        else:
            raise ArithmeticError("increase Taylor precision")
    return lo, hi


def ring(r, de_sitter):
    """Bound raw and corrected estimates using two diameters and four sides."""
    s0, s1 = light_product(r, de_sitter, False)
    d0, d1 = light_product(r, de_sitter, True)
    raw = tuple(3*(2*d-4*s)/(4*r**4) for d, s in ((d0, s1), (d1, s0)))
    corrected = tuple(3*(2*d+8*r*r-8*s)/(8*r**4)
                      for d, s in ((d0, s1), (d1, s0)))
    return raw, corrected


def mul(p, q):
    """Polynomial coefficients in ascending powers of x=r²."""
    out = [F(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out


def product_error(de_sitter, diagonal, q):
    """Prove |P-Q(x)| <= B x^4 by checking Q in the exact null equation."""
    xmax = F(1, 16)
    assert q[0] == 0 and q[1] > 0
    assert sum(abs(a)*xmax**(j-1) for j, a in enumerate(q) if j > 1) < q[1]
    assert sum(abs(a)*xmax**(j-1) for j, a in enumerate(q) if j) <= 5
    # Therefore 0 < Q(x) <= 5x. Expand both optical factors through degree
    # four in their own squared arguments, retaining all cross terms.
    c = [F((-4)**j, factorial(2*j)) for j in range(5)]
    if not diagonal:
        c[1:] = [v/2 for v in c[1:]]
    sign = 1 if de_sitter else -1
    series = [F(0)]
    for j in reversed(range(5)):
        series = mul(series, q)
        series[0] += F(sign**j, factorial(2*j))
    if de_sitter:
        residual = mul(c, series)
        residual[0] -= 1
    else:
        residual = series
        for j, a in enumerate(c):
            residual[j] -= a
    assert residual[:4] == [0]*4
    # Both exact factors and their polynomials have magnitude <= 2.
    # Bound each discarded tail by twice its first term.
    tail = F(4*(4**5+5**5), factorial(10))*xmax
    bound = sum(abs(a)*xmax**(j-4) for j, a in enumerate(residual) if j >= 4)
    # On 0 <= z <= 1 the absolute derivative w.r.t. z of either residual
    # is >= 5/12: sin(t)/t >= 1-t²/6 or cos(d)*sinh(t)/t >= 7/8.
    return (bound+tail)*F(12, 5)


def check(de_sitter):
    # Cubic polynomials in x=r² for the exact squared times.
    if de_sitter:
        side = [0, 2, 1, F(2, 5)]
        diameter = [0, 4, F(16, 3), F(64, 9)]
    else:
        side = [0, 2, F(-1, 3), F(-2, 45)]
        diameter = [0, 4, 0, 0]
    es = product_error(de_sitter, False, side)
    ed = product_error(de_sitter, True, diameter) if de_sitter else F(0)
    raw_bound = 3*(2*ed+4*es)/4
    corrected_bound = 3*(2*ed+8*es)/8
    assert raw_bound < 19 and corrected_bound < 10
    if not de_sitter:
        assert raw_bound == corrected_bound < F(1, 400)
    limits = (5 if de_sitter else 1, 1)
    slopes = (F(142, 15), F(62, 15)) if de_sitter else (F(2, 15),)*2
    # Dividing each numerator by x² must give the stated limit and slope.
    for j, target in enumerate(((0, 0), (0, 0), limits, slopes)):
        a, s = 2*diameter[j], 4*side[j]
        assert (F(3, 4)*(a-s), F(3, 8)*(a+(8 if j == 1 else 0)-2*s)) == target
    print("de Sitter" if de_sitter else "Ultrastatic sphere")
    print("  Radius         raw       corrected")
    previous = [None, None]
    for j in range(2, 9):
        r = F(1, 2**j)
        estimates = ring(r, de_sitter)
        for k, (lo, hi) in enumerate(estimates):
            b = (raw_bound, corrected_bound)[k]
            expected = limits[k]+slopes[k]*r*r
            assert expected-b*r**4 <= lo <= hi <= expected+b*r**4
            assert lo > limits[k] and hi-lo < F(1, 10**10)
            if previous[k] is not None:
                assert hi < previous[k]
            previous[k] = lo
        # Only the display uses floating point.
        print(f"  {str(r):>6}    {float(estimates[0][0]):.9f}   "
              f"{float(estimates[1][0]):.9f}")
    print(f"  Limits {limits}, coefficients of r^2 {slopes[0]}, {slopes[1]}.")


if __name__ == "__main__":
    check(False)
    check(True)
    print("Certified remainders after r^2 for 0 < r <= 1/4")
    print("  Sphere: <r^4/400 for both. De Sitter: <19 r^4 raw, <10 r^4 corrected.")
