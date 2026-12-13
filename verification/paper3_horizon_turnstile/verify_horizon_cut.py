"""Late coherent control of a closed, outgoing mirror pulse. See horizon_cut.md.

Units are the ramp time T. The code compares the optimal coherent continuation
on an affine interval with the cost of doing nothing. It assumes arbitrary
control of the outgoing free data in that interval, without intercepting any
earlier signal. The numbers are optimistic for a restricted physical actuator.
"""
from functools import lru_cache
from math import comb, exp, expm1, inf, pi, prod, sqrt

import numpy as np

if __package__:
    from . import verify_escaped_radiation as flat
else:
    import verify_escaped_radiation as flat


def rising(x, j):
    return prod(x+m for m in range(j))


@lru_cache(maxsize=32)
def history(h, order):
    """Nodes on the opening, plateau and return, with derivatives in u=t/T."""
    if not 0 <= h <= 1000:
        raise ValueError("Use a finite hold in [0,1000] for this direct quadrature.")
    u, w = flat.nodes(order)
    # Additional panels near the edges of long holds for the affine integral.
    knots = {1., 1.+h}
    span = 0.25
    while span < h:
        knots.update([1.+span, 1.+h-span])
        span *= 2
    knots = sorted(knots)
    points = [u, *(a+(b-a)*u for a, b in zip(knots, knots[1:])), 2+h-u]
    weights = [w, *((b-a)*w for a, b in zip(knots, knots[1:])), w]
    f = np.ones((4, len(points)*order))
    f[1:] = 0
    f[0, :order] = f[0, -order:] = flat.ramp(u)
    for j in range(1, 4):
        f[j, :order] = flat.pulse(u, j-1)
        f[j, -order:] = (-1)**j * f[j, :order]
    return np.concatenate(points)-(2+h), np.concatenate(weights), f


def inv_cut(k, t):
    """Reciprocal affine coordinate at t >= 0 after the nominal end."""
    if t < 0 or k < 0:
        raise ValueError("Use nonnegative k and a post-pulse intervention.")
    if t == 0:
        return inf
    if k == 0:
        return 1/t
    return k*exp(-k*t)/(-expm1(-k*t))


def gain(k, h, order_l, start, end=inf, order=48):
    """Decrease in dimensionless N for a waveform P_l F, l=0,2,3.

    Integrate by parts first. This positive formula resolves arbitrarily
    small gains without subtracting two nearly equal large norms.
    """
    if end < start:
        raise ValueError("The deadline precedes the start.")
    a, b = inv_cut(k, start), inv_cut(k, end)
    if a == b:
        return 0.
    t, weights, f = history(h, order)
    speed = np.exp(k*t)
    z = np.expm1(k*t)/k if k else t
    # s=b+v/(1-v) maps even the infinite a (an immediate start) to finite v.
    v, wv = flat.nodes(order, 0., 1. if a == inf else (a-b)/(1+a-b))
    s = (b+v/(1-v))[:, None]
    response = 0.
    for j in range(order_l+1):
        term = (comb(order_l, j)*rising(0.5, j)*rising(1.5, order_l-j)
                * b**j*s**(order_l-j)
                / ((1-b*z)**(0.5+j)*(1-s*z)**(1.5+order_l-j)))
        response = response+term
    moment = np.sum(response*(weights*f[0]*speed**(order_l+1)), axis=1)
    return (wv @ (v*moment**2/(1-v)**3))/(4*pi)


def direct_gain(k, h, ell, start, end, order=56):
    """Independent log-coordinate form, before integration by parts."""
    a, b = inv_cut(k, start), inv_cut(k, end)
    t, w, f = history(h, order)
    z = np.expm1(k*t)/k if k else t
    if ell == 3:
        data = f[3]+6*k*f[2]+11*k*k*f[1]+6*k**3*f[0]
    elif ell == 2:
        data = f[2]+3*k*f[1]+2*k*k*f[0]
    else:
        data = f[0]
    if a == inf:
        v = np.log(-z/(1-b*z))
        jac = -1/(z*(1-b*z))
    else:
        v = np.log((1-a*z)/(1-b*z))
        jac = (a-b)/((1-a*z)*(1-b*z))
    vec = data*w*np.exp(k*t)*jac
    return (vec @ (1/np.cosh((v[:, None]-v)/4)**2) @ vec)/(8*pi)


def late_coefficient(k, h, ell):
    t, w, f = history(h, 56)
    moment = np.dot(w, f[0]*np.exp(k*(ell+1)*t))
    return (rising(1.5, ell)*moment)**2/(4*pi*(2*ell+2))


@lru_cache(maxsize=32)
def baseline(k, h, rindler=False):
    """Uncontrolled spectrum via ordinary proper-time quadrature."""
    if k == 0:
        return flat.shape(h)
    x, wx = flat.spectrum(h)
    u, wu = flat.nodes(80)
    ft = (np.cos(np.outer(x, u-0.5)) @ (wu*flat.pulse(u))
          * (1+h)*np.sinc(x*(1+h)/(2*pi)))
    b = k*k
    power = x/np.tanh(pi*x/k)*(x*x+b)*(x*x+4*b)*(x*x+(37 if rindler else 9)*b)
    return wx @ (power*ft**2)/pi


def total_gain(k, h, start, end=inf, rindler=False):
    base = gain(k, h, 3, start, end)
    return base + 28*k*k*gain(k, h, 2, start, end) if rindler else base


def uniform_bound(ell):
    """Immediate infinite control, upper bound valid for all k and h."""
    if ell not in (2, 3):
        raise ValueError("Bound applies to the second and third derivative profiles.")
    n = flat.N + 1
    inverse_moment = rising(2*n-ell, ell)/rising(n-ell, ell)
    return rising(1.5, ell)**2*(inverse_moment/ell)**2/(8*pi*(ell+1))


def check_kernel():
    # Independent transform of the coth-tanh difference, and check the
    # rational identity used to obtain positive late-time quadrature.
    nu, weights = flat.nodes(128, 0., 12.)
    for offset in (0, 0.2, 2, 5):
        fourier = weights @ (2*nu*np.cos(nu*offset)/np.sinh(2*pi*nu))
        np.testing.assert_allclose(fourier, 1/(8*np.cosh(offset/4)**2), rtol=2e-11)
    t, weights = flat.nodes(72)
    for a, b in ((1., 1.), (0.01, 0.12), (4., 4.), (0.2, 10.)):
        integral = weights @ (2*t/((1-t+t*a)*(1-t+t*b))**1.5)
        np.testing.assert_allclose(integral, 4/(sqrt(a*b)*(sqrt(a)+sqrt(b))**2), rtol=1e-9)


def check():
    check_kernel()
    for k in (0., 0.1, 1., 5.):
        for ell in (0, 2, 3):
            for start, end in [(0., inf), (0., 0.25), (0.2, 1.1), (0.5, inf)]:
                val = gain(k, 1., ell, start, end)
                # The log-kernel form has signed cancellations at large delay.
                np.testing.assert_allclose(val, direct_gain(k, 1., ell, start, end),
                                           atol=1e-12, rtol=3e-7)
                np.testing.assert_allclose(val, gain(k, 1., ell, start, end, 72),
                                           atol=1e-18, rtol=3e-8)
            if ell in (2, 3):
                assert 0 < gain(k, 0., ell, 0) <= gain(k, 10., ell, 0) <= uniform_bound(ell)
            c = late_coefficient(k, 1., ell)
            start = 20/k if k else 1e7
            scaled = gain(k, 1., ell, start)/inv_cut(k, start)**(2*ell+2)
            np.testing.assert_allclose(scaled, c, rtol=2e-6)
        for rindler in (True, False):
            uncorrected = baseline(k, 1., rindler)
            g = lambda start, end: total_gain(k, 1., start, end, rindler)
            assert uncorrected > g(0, inf) > g(0.1, inf) > g(0.5, inf) > 0
            assert g(0.1, inf) > g(0.1, 2.) > g(0.1, 0.2) > g(0.1, 0.1) == 0
            for t in (0.1, 1., 3.):
                width = -expm1(-3*k)/k if k else 3.
                d = 1/inv_cut(k, t)
                assert g(t, inf)/uncorrected <= width**2/(32*d*(d+width))
    np.testing.assert_allclose(late_coefficient(0, 1, 3), 11025*4/(2048*pi))
    # Same source at small k approaches inertial repair continuously.
    np.testing.assert_allclose(total_gain(1e-9, 1., 0., inf, True),
                               total_gain(0., 1., 0.), rtol=1e-7)


def main():
    check()
    print("H=T. Entries are the fraction of the uncorrected exponent removed.")
    print("Background     k    I(no repair)     [0,.25]         [0,inf)       [.5,inf)       [2,inf)")
    for name, k, r in (("inertial", 0., False), ("Rindler", 1., True),
                       ("de Sitter", 1., False), ("Rindler", 5., True),
                       ("de Sitter", 5., False)):
        base = baseline(k, 1., r)
        rows = [total_gain(k, 1., a, b, r)/base for a, b in
                ((0., 0.25), (0., inf), (0.5, inf), (2., inf))]
        print(f"{name:11} {k:5.2f} {base:14.5g} " + " ".join(f"{v:14.7g}" for v in rows))
    print("PASS: two cut kernels, refinement, deadline monotonicity, bounds, late laws.")


if __name__ == "__main__":
    main()
