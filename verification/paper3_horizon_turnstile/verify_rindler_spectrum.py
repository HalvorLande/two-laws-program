"""Vacuum visibility of a supported Rindler mirror octupole. See rindler_spectrum.md.

b = acceleration*T/c, h = H/T, x = omega*T. The squared displacement below
is prior to any recovery. It is not automatically the information lost to a
particular observer. Units and the mirror pulse match verify_escaped_radiation.
"""
from math import pi, sqrt

import numpy as np
from scipy.special import j1, k0, k1, spherical_jn, factorial2

if __package__:
    from . import verify_escaped_radiation as flat
else:
    import verify_escaped_radiation as flat


def kernel(x, b, last=37.):
    """One-sided symmetrized spectral shape, including the KMS factor."""
    if b < 0:
        raise ValueError("Use a nonnegative acceleration magnitude.")
    x = np.abs(np.asarray(x, dtype=float))
    if b == 0:
        return x**7
    y = np.divide(x, np.tanh(pi*x/b), out=np.full_like(x, b/pi), where=x != 0)
    return y*(x*x+b*b)*(x*x+4*b*b)*(x*x+last*b*b)


def pulse_transform(x):
    """Centered Fourier transform of the beta(15,15) ramp derivative."""
    n, y = flat.N, np.abs(np.asarray(x, dtype=float))/2
    # Avoid loss of accuracy from the high-order ratio near zero.
    z = np.maximum(y, 0.1)
    series = 1-y**2/(2*(2*n+3))*(1-y**2/(4*(2*n+5))*(1-y**2/(6*(2*n+7))))
    return np.where(y < 0.1, series, factorial2(2*n+1)*spherical_jn(n, z)/z**n)


def accelerated_shape(b, h, last=37., hi=160., order=16):
    """Finite-duration variance shape. Resolve hold oscillations by paneling."""
    if h < 0 or not np.isfinite(h):
        raise ValueError("Use a finite nonnegative hold.")
    x, w = flat.spectrum(h, hi=hi, order=order)
    switch = (1+h)*np.sinc((1+h)*x/(2*pi))*pulse_transform(x)
    return np.sum(w*kernel(x, b, last)*switch**2)/pi


def number(m, d, duration, h, acceleration, q=0.1):
    """Squared coherent distance in the complete outgoing Minkowski field."""
    if not (m > 0 and d > 0 and duration > 0 and 0 < q <= 1):
        raise ValueError("Require positive scales and 0 < m/M <= 1.")
    prefactor = (8/945)*(m/flat.MP)**2*(1-q*q)**2*(d/(2*flat.C*duration))**6
    return prefactor*accelerated_shape(acceleration*duration/flat.C, h)


def radial_integral(f, order=32):
    """Integrate r^5 f(r)^2 using dyadic panels on [0, 64]."""
    x, w = flat.nodes(order)
    edges = np.r_[0., 2.**np.arange(-5, 7)]
    r = (edges[:-1, None] + np.diff(edges)[:, None]*x).ravel()
    weights = np.outer(np.diff(edges), w).ravel()
    return np.sum(weights*r**5*f(r)**2)


def finite_rate_ratio(s, radius_ratio=0.1, q=0.1, order=12):
    """Exact static Rindler source form factor divided by the octupole limit.

    s = acceleration*z0/c**2, radius_ratio = a/z0. Integrate the axial signed
    stress kernel, the z-projection of the ball and the transverse wavenumber.
    """
    if not (0 < s and radius_ratio >= 0 and (1+radius_ratio)*s < 1 and 0 < q < 1):
        raise ValueError("Require support inside the wedge and 0 < m/M < 1.")
    lo, wl = flat.nodes(order, 0, q)
    hi, wh = flat.nodes(order, q, 1)
    u = np.r_[lo, hi]
    ku = np.r_[wl*(1/q-1)*lo, wh*(1-hi)]
    moment = (1-q*q)/3
    np.testing.assert_allclose(2*(ku @ u), moment, rtol=2e-13)
    z, w = flat.nodes(order, -1, 1)
    weights = np.outer(ku, 0.75*w*(1-z*z))/(s*moment)

    def finite(r):
        k = r[:, None, None]
        t = s*radius_ratio*np.sqrt(1-z*z)*k
        disk = np.divide(2*j1(t), t, out=np.ones_like(t), where=t != 0)

        def site(sign):
            lapse = 1+s*(sign*u[:, None]+radius_ratio*z)
            return lapse*k0(lapse*k)

        return np.sum(weights*disk*(site(1)-site(-1)), axis=(1, 2))

    return radial_integral(finite)/((16/15)*(37/7))


def check_affine():
    """Check the relative angular sign before averaging over generators."""
    beta = 1.3
    rho = 1/beta
    xi, w = flat.nodes(16, -1, 1)
    w *= (15/16)*(1-xi**2)**2
    np.testing.assert_allclose([w.sum(), w@xi, w@(xi*xi)], [1, 0, 1/7], atol=1e-14)
    np.testing.assert_allclose((16/3)**2*(pi/60)/(32*pi**2*7), 2/(945*pi))
    for lam in (0., 1., 3.):
        for omega in (0., 0.4, 3.):
            d = 1j*omega
            last = (lam-3)*beta - xi*(d+3*beta)
            np.testing.assert_allclose(w @ abs(last)**2,
                                       (lam-3)**2*beta**2 + (omega**2+9*beta**2)/7)
            # Before applying the radial derivative use a Fourier mode and
            # evaluate the V derivative analytically at fixed source radius.
            y2 = rho**2*(1-xi)/(1+xi)
            v = 1.7
            def pre(r):
                tau = np.log(v*r/(r*r+y2))/beta
                return (d+beta)*(d+2*beta)*np.exp(d*tau)/(beta**3*(r*r+y2)**3)
            step = 1e-5*rho
            numerical = (pre(rho+step)-pre(rho-step))/(2*step) + lam*beta*pre(rho)
            np.testing.assert_allclose(numerical/pre(rho), last, rtol=1e-8, atol=2e-9)


def check():
    check_affine()
    close = np.testing.assert_allclose
    # Independent transform of the time profile in the inertial calculation.
    u, w = flat.nodes(96)
    x = np.linspace(0, 130, 200)
    close(pulse_transform(x), np.cos(np.outer(x, u-0.5)) @ (w*flat.pulse(u)), atol=1e-13)
    for h in (0., 1., 10.):
        close(accelerated_shape(0, h), flat.shape(h), rtol=1e-11)
        close(accelerated_shape(1e-6, h), flat.shape(h), rtol=1e-11)
    # Independent zero-boost-frequency calculation using transverse modes.
    e = radial_integral(k0)
    close(e, 16/15, rtol=1e-12)
    for lam in (0., 1., 3.):
        radial = radial_integral(lambda x: lam*k0(x)-x*k1(x))
        close(radial/e, (9+7*(lam-3)**2)/7, rtol=1e-12)
    close(finite_rate_ratio(0.005), finite_rate_ratio(0.005, order=18), rtol=1e-11)
    close(finite_rate_ratio(0.0005), 1., rtol=1e-5)
    for b in (0.1, 1., 2.):
        close(kernel(0, b), 148*b**7/pi, rtol=1e-13)
        close(accelerated_shape(b, 1), accelerated_shape(b, 1, hi=240., order=24),
              rtol=1e-11)
    for b in (1., 2.):
        slope = (accelerated_shape(b, 100)-accelerated_shape(b, 50))/50
        close(slope, 148*b**7/pi, rtol=1e-9)
    m, d, t = flat.MP, flat.D, flat.T
    close(number(m, d, t, 1, 0), flat.graviton_number(m, d, t, 1), rtol=1e-11)
    assert number(m, d, t, 1, flat.C/t, q=1) == 0
    close(number(m, d, 2*t, 1, flat.C/(2*t))*64, number(m, d, t, 1, flat.C/t),
          rtol=1e-12)


def main():
    check()
    m, d, t = flat.MP, flat.D, flat.T
    prefactor = flat.graviton_number(m, d, t, 1)/flat.shape(1)
    print("Axial Rindler mirror, acceleration*T/c=b, h=hold/T, cT/d=100")
    print(" b      N(h=0)         N(h=1)         N(h=10)        N(h=100)       dN/dh late")
    for b in (0., 0.1, 1., 2.):
        row = [number(m, d, t, h, b*flat.C/t) for h in (0., 1., 10., 100.)]
        print(f"{b:3.1f}", *(f"{n:14.8e}" for n in [*row, prefactor*kernel(0, b)]))
    print("Finite-source / leading late rate at b=1:", finite_rate_ratio(0.005))
    print("PASS: inertial limit, axial lapse, zero-mode integral, size and hold slope.")


if __name__ == "__main__":
    main()
