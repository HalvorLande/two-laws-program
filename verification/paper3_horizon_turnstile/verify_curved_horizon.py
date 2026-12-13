"""Central de Sitter laboratory: electric mass octupole in the Euclidean state.

k = h*T for h=c/R_{dS} and ramp duration T. L=1+hold/T is the
separation of the opening and closing pulse centers in units of T.
The quantity N = -2 log V concerns visibility before any recovery.
"""
from functools import lru_cache
from math import pi, sqrt

import numpy as np
from numpy.polynomial import Polynomial

if __package__:
    from . import verify_escaped_radiation as flat
else:
    import verify_escaped_radiation as flat


def weight(x, k):
    """Symmetrized spectrum in dimensionless frequency x = omega*T."""
    if k < 0:
        raise ValueError("The de Sitter expansion rate must be nonnegative.")
    x = np.abs(np.asarray(x, dtype=float))
    if k == 0:
        return x**7
    thermal = np.divide(x, np.tanh(pi*x/k), out=np.full_like(x, k/pi), where=x != 0)
    return thermal*(x*x+k*k)*(x*x+4*k*k)*(x*x+9*k*k)


@lru_cache(maxsize=32)
def pulse_transform(length, hi, order):
    if length < 1:
        raise ValueError("Use L=1+hold/T >= 1.")
    x, wx = flat.spectrum(length-1, hi=hi, order=order)
    u, w = flat.nodes(96)
    ft = np.cos(np.outer(x, u-0.5)) @ (w*flat.pulse(u))
    return x, wx*ft**2


def direct(k, length, hi=160., order=16):
    """Integral and two analytic derivatives in L by direct spectral quadrature."""
    x, w = pulse_transform(length, hi, order)
    p = (2/pi)*w*weight(x, k)
    return np.array([p @ (2*(np.sin(x*length/2)/x)**2),
                     p @ (np.sin(x*length)/x), p @ np.cos(x*length)])


@lru_cache(maxsize=1)
def delays():
    u, w = flat.nodes(48)
    p = w*flat.pulse(u)
    return u[:, None]-u[None, :], np.outer(p, p)


def derivatives(k, length):
    """Nonoscillatory real-space identities, including the switching tails."""
    offsets, prob = delays()
    if k < 0 or length < 1:
        raise ValueError("Require h*T >= 0 and L >= 1.")
    r = length + offsets
    if k == 0:
        return -(1440/pi)*np.sum(prob/r**7), (10080/pi)*np.sum(prob/r**8)
    z = np.exp(-k*r)
    y = k/(-np.expm1(-k*r))
    slope = (36/pi)*(k**7-2*np.sum(prob*y**7*z**4*(35-21*z+7*z**2-z**3)))
    curvature = (10080/pi)*np.sum(prob*z**4*y**8)
    return slope, curvature


def remainder(k, length):
    """Positive residual above the long-hold asymptote in the shape function."""
    offsets, prob = delays()
    if k < 0 or length < 1:
        raise ValueError("Require h*T >= 0 and L >= 1.")
    r = length + offsets
    if k == 0:
        return 240/pi*np.sum(prob/r**6)
    z = np.exp(-k*r)
    d = -np.expm1(-k*r)
    # For z near 1, sum the negative-order polylogs as rational functions.
    value = (z*(1+26*z+66*z**2+26*z**3+z**4)/d**6
             -14*z*(1+4*z+z**2)/d**4+49*z/d**2+36*np.log(d))
    # For small z the first three powers cancel. Sum directly starting at z^4.
    mask = z < 0.2
    if mask.any():
        y = z[mask]
        value[mask] = sum((n*n-1)*(n*n-4)*(n*n-9)/n * y**n for n in range(4, 40))
    return (2/pi)*k**6*np.sum(prob*value)


def shape(k, length):
    """Stable for long holds. Use one short spectral integral for the intercept."""
    return (direct(k, 1.)[0] + 36/pi*k**7*(length-1)
            + remainder(k, length) - remainder(k, 1.))


def minimum_length(k):
    if k < 0:
        raise ValueError("Require h*T >= 0.")
    if k == 0:
        return np.inf
    if derivatives(k, 1)[0] >= 0:
        return 1.
    lo, hi = 1., 1.+2/k
    for _ in range(60):
        mid = (lo+hi)/2
        if derivatives(k, mid)[0] > 0:
            hi = mid
        else:
            lo = mid
    return (lo+hi)/2


def check_frame():
    """Compact axial density completion, lengths in units of z0, m=1."""
    q, z, zf = 0.1, 0.85, 0.5
    leading = (1-q*q)*z**3/3
    for alpha in (0.5, 0.1, 0.01, 0.001):
        mf = (np.sin(alpha*q*z)/q - np.sin(alpha*z))/np.sin(alpha*zf)
        positions = np.array([-z, -zf, -q*z, q*z, zf, z])
        masses = np.array([-1., -mf, 1/q, -1/q, mf, 1.])
        np.testing.assert_allclose(masses @ np.exp(1j*alpha*positions), 0., atol=1e-14)
        response, moment = 0., 0.
        for a, b in zip(positions, positions[1:]):
            r, weights = flat.nodes(16, a, b)
            arg = alpha*(r[:, None]-positions)
            kernel = (np.sin(np.maximum(arg, 0)) @ masses)/alpha
            response += (weights*kernel) @ ((0.3**2+alpha**2)*np.exp(0.3*r))
            moment += (weights*kernel) @ (np.cos(alpha*r)*r)
        np.testing.assert_allclose(response, masses @ np.exp(0.3*positions), atol=1e-14)
        assert abs(moment/leading-1) < alpha**2


def check_master():
    # A harmonic e^{s(t-x)} times a polynomial in p=1/r, dx=dr/f.
    # Test the signed retarded solution at every multipole up to 3.
    p = Polynomial([0., 1.])
    for h in (0., 0.4, 1.):
        for s in (0., 1.7j, 0.1-0.8j):
            def dx(poly):
                return (h*h-p*p)*poly.deriv()-s*poly

            mode = Polynomial([1.])
            for ell in (1, 2, 3):
                mode = ell*p*mode-dx(mode)
                residual = (s*s+ell*(ell+1)*(p*p-h*h))*mode-dx(dx(mode))
                np.testing.assert_allclose(residual.coef, 0., atol=2e-12)
            np.testing.assert_allclose(mode.coef[-1], 15)
            np.testing.assert_allclose(mode(h), (s+h)*(s+2*h)*(s+3*h), atol=2e-14)
            if h and s:
                k_h = (6*h-s)*mode(h)
                f_h1 = s*(1-s/h)*mode(h)
                f_h = ((-1+(s/h)**2)*k_h+(-s/h+6*h/s)*f_h1)/5
                np.testing.assert_allclose(f_h, s*(s/h-1)*mode(h), atol=1e-12)
    # Integral of the squared angular trace-free Hessian of P3.
    u, w = flat.nodes(24, -1., 1.)
    norm = pi * w @ ((15*u*(1-u**2))**2)
    np.testing.assert_allclose(norm*(2/45)**2/(32*pi), 2/945, rtol=1e-13)


def check():
    check_frame()
    check_master()
    np.testing.assert_allclose(weight(0., 1.), 36/pi)
    for k in (0., 0.1, 1., 2.):
        for length in (1., 2., 4.):
            integrals = direct(k, length)
            np.testing.assert_allclose(integrals[0], direct(k, length, 120., 20)[0], rtol=2e-12)
            np.testing.assert_allclose(integrals[0], shape(k, length), rtol=2e-12)
            np.testing.assert_allclose(integrals[1:], derivatives(k, length), atol=5e-7, rtol=2e-9)
            assert derivatives(k, length)[1] > 0
    for length in (1., 2., 11., 101.):
        np.testing.assert_allclose(shape(0., length), flat.shape(length-1), rtol=2e-12)
    for k in (0.1, 1., 2.):
        np.testing.assert_allclose(derivatives(k, 1+30/k)[0], 36/pi*k**7, rtol=1e-13)
        assert derivatives(k, 1.)[0] < derivatives(k, 2.)[0]
    for k in (0.01, 0.1, 1.):
        m = minimum_length(k)
        assert derivatives(k, m*0.9999)[0] < 0 < derivatives(k, m*1.0001)[0]
    assert minimum_length(2.) == 1.
    np.testing.assert_allclose(1e-5*minimum_length(1e-5), 1.4802183848, atol=1e-10)
    # A displaced thermal spectrum without the de Sitter polynomial has zero DC.
    assert weight(1e-6, 1) > 10 and 1e-42/np.tanh(pi*1e-6) < 1e-35


def main():
    check()
    scale = flat.graviton_number(flat.MP, flat.D, flat.T, 0)/flat.shape(0)
    print("Central dS geodesic, m=m_P, M=10m, d=1 mm, cT/d=100. N=-2 log V.")
    print(" h*T    hold/T=0       hold/T=1      hold/T=10     hold/T=100      slope*T   min hold/T")
    for k in (0., 0.1, 1., 2.):
        columns = [scale*shape(k, 1+hold) for hold in (0, 1, 10, 100)]
        print(f"{k:4.1f}", *(f"{n:13.7e}" for n in columns),
              f"{scale*36/pi*k**7:12.5e}", f"{minimum_length(k)-1:12.7g}")
    k = flat.C*flat.T/1.65e26
    print(f"Paper 3 dS radius: (1/h) times the late N slope = {scale*36/pi*k**6:.8g}")
    print("PASS: frame, retarded master field, angular norm, flat limit, hold derivatives.")


if __name__ == "__main__":
    main()
