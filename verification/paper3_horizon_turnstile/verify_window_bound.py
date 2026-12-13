"""Finite-support bounds for the differential quadrupole readout. See window_bound.md."""
from math import factorial, pi, sqrt

import numpy as np
from scipy.special import jv, spherical_jn

if __package__:
    from .verify_tidal_channel import C, MP, TP, Probe, optimum
else:
    from verify_tidal_channel import C, MP, TP, Probe, optimum


def bounds(p):
    """Bounds in units t_P²/T⁶. Third value requires spacelike support and positivity."""
    b = 0.5 + p.ell/(C*p.T)  # effective half-width B/T
    x = p.L/(C*p.T*b)
    single = 1024/(5*pi*b**6)
    angular = (x*x + 5*x + 8)/(56*(1+x)**5)
    signed = 8/(15*pi) * 18432 * 4*x*x * angular / b**6
    positive = 2*(single - 1/(pi*b**6*(x*x-1)**3)) if x > 1 else None
    return single, signed, positive


def panels(stop):
    nodes, weights = np.polynomial.legendre.leggauss(12)
    u = (np.arange(0, stop)[:, None] + (1+nodes)/2).ravel()
    return u, np.tile(weights/2, stop)


def check_identities():
    u, weight = panels(120)
    for n, scale, norm in ((3, 48, 384), (4, 384, 18432)):
        # Tail from the exact derivative of J0² + 2 sum_{1..n-1} Jk² + Jn².
        end = jv(np.arange(n+1), 120)**2
        tail = (end[0] + 2*sum(end[1:-1]) + end[-1]) / (2*n)
        numerical = scale**2 * (weight @ (jv(n, u)**2/u) + tail)
        np.testing.assert_allclose(numerical, norm, rtol=2e-13)

    v, w = np.polynomial.legendre.leggauss(96)
    # t=cos(theta) eliminates fractional endpoint powers in both Fourier integrals.
    theta = (v+1)*pi/2
    a = np.array([0.1, 1.0, 5.0, 15.0])
    kernel = np.exp(1j*np.outer(a, np.cos(theta)))
    mass = w*(8/5)*np.sin(theta)**6
    np.testing.assert_allclose(kernel @ mass, 48*jv(3, a)/a**3, atol=1e-13)
    np.testing.assert_allclose(kernel @ (8*np.cos(theta)*mass), 384j*jv(4, a)/a**3,
                               atol=1e-13)
    t = (v+1)/2
    for x in (0.05, 1, 10/3, 20):
        angular = 15/16 * w @ ((1-t*t)**2 * t*t / (1+x*t)**8)
        np.testing.assert_allclose(angular, (x*x+5*x+8)/(56*(1+x)**5), rtol=1e-12)


def spectral(p, trial, stop):
    """Integrate the two pulses independently using spherical Bessel functions."""
    u, weights = panels(stop)
    arg = u*p.ell/(4*C*p.T)
    spatial = (3*spherical_jn(1, arg)/arg)**4
    switch = 48*jv(3, u/2)/(u/2)**3 if trial else np.sinc(u/(16*pi))**8
    y = 2*u*p.L/(C*p.T)
    corr = 15*spherical_jn(2, y)/y**2
    power = weights * (8/(15*pi))*u**5*(switch*spatial)**2
    return np.array([power.sum(), power @ corr, 2*power @ (1-corr)])


def spacelike_cross(p, trial, terms=16):
    """Use moments of the effective time difference, with no spectral integration."""
    h = 2*p.L/(C*p.T)
    zmax = ((1+2*p.ell/(C*p.T))/h)**2
    if zmax >= 1:
        raise ValueError("Requires strictly spacelike sites.")

    # Coefficients E[t^(2j)]/(2j)! add by convolution for independent even laws.
    j = np.arange(terms)
    fac = np.array([factorial(2*int(i)) for i in j], dtype=float)
    ball = (p.ell/(4*C*p.T))**(2*j)*3/((2*j+1)*(2*j+3)*fac)
    if trial:
        pulse = np.cumprod(np.r_[1.0, (j[1:]-0.5)/(j[1:]+3)]) * 0.5**(2*j)/fac
    else:
        pulse = (1/16)**(2*j)/((2*j+1)*fac)
    coeff = np.ones(1)
    for law in [ball]*8 + [pulse]*(2 if trial else 16):
        coeff = np.convolve(coeff, law)[:terms]
    avg = np.sum((j+1)*(j+2)/2 * coeff * fac / h**(2*j))
    # Geometric upper bound on the positive omitted tail.
    ratio = zmax * (terms+3)/(terms+1)
    assert ratio < 1
    rem = (terms+1)*(terms+2)/2 * zmax**terms/(1-ratio)
    return 64/(pi*h**6)*avg, 64/(pi*h**6)*rem


def main():
    check_identities()
    p = Probe()
    single, signed, positive = bounds(p)
    trial_limit = 2*1024*2**6/(5*pi)
    mass_factor = optimum(0.1)[1]*TP/(p.T**3*p.mu_p)
    print("Variances in units t_P^2/T^6. Masses use the 10% optimized qubit receiver.")
    print(f"Signed-window lower bound {signed:.8f}, nonnegative lower bound {positive:.8f}")
    print(f"Analytic bracket on optimal m/m_P: {positive**0.5*mass_factor:.6f} to "
          f"{trial_limit**0.5*mass_factor:.6f}")
    for trial in (False, True):
        row = spectral(p, trial, 2048)
        np.testing.assert_allclose(row, spectral(p, trial, 1024), rtol=1e-9, atol=2e-11)
        auto, cross, diff = row
        check, remainder = spacelike_cross(p, trial)
        assert remainder < 1e-15 and abs(cross-check) < 2e-11
        assert auto >= single and diff >= max(signed, positive)
        if trial:
            assert diff <= trial_limit
            np.testing.assert_allclose(mass_factor*sqrt(diff), 26.86317471, rtol=1e-9)
        else:
            np.testing.assert_allclose(row, p.kernel(), rtol=1e-9, atol=2e-10)
            np.testing.assert_allclose(mass_factor*sqrt(diff), p.operating_point()[1]/MP)
        print(f"{'Trial' if trial else 'Eight boxes'}: cross={cross:.10g}, "
              f"diff={diff:.8g}, m/m_P={mass_factor*sqrt(diff):.8g}")
    print("PASS: window identities, angular bound, spacelike covariance and receiver bracket.")


if __name__ == "__main__":
    main()
