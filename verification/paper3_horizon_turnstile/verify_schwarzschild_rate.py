"""Far-zone Schwarzschild horizon contribution for a prescribed external tide.

The slope is adiabatic. No finite-frequency transfer through the potential
barrier, lab support dynamics, or recovery at infinity is inferred from it.
"""
from math import pi

import numpy as np

if __package__:
    from . import verify_escaped_radiation as flat
    from .verify_horizon_cut import gain
else:
    import verify_escaped_radiation as flat
    from verify_horizon_cut import gain


def tide(m, d, D, q=0.1):
    """Leading STF electric quadrupole difference at the hole, SI."""
    J = 2*m*(1-q*q)*(d/2)**3
    return 10*flat.G*J/D**6*np.diag([1., 1., -2.])


def coefficient(m, d, D, rg, q=0.1):
    """C in N_H = C int omega*coth(pi*omega/kappa)*|Fhat|^2 d omega/pi."""
    if not (m > 0 and 0 < d < D and 0 < 2*rg < D and 0 < q <= 1):
        raise ValueError("Check length scales, horizon, masses and support ratio.")
    E = tide(m, d, D, q)
    return (16/45)*rg**6*np.sum(E*E)/(flat.G*flat.C*flat.HBAR)


def rate(m, d, D, rg, q=0.1):
    return coefficient(m, d, D, rg, q)*flat.C/(4*pi*rg)


def horizon_norm(E, rg):
    """Integrate the horizon strain in the generator-fixed frame, for a radial tide."""
    mu, w = flat.nodes(48, -1, 1)
    n = np.column_stack((np.sqrt(1-mu*mu), np.zeros_like(mu), mu))
    P = np.eye(3) - np.einsum("ai,aj->aij", n, n)
    tensor = 2*P @ E @ P + np.einsum("ai,ij,aj->a", n, E, n)[:, None, None]*P
    strain = -(2*rg)**2*tensor/(6*flat.C**2)
    return (flat.C**3*(2*rg)**2/(32*pi*flat.G*flat.HBAR)
            * (2*pi*w @ np.sum(strain**2, axis=(1, 2))))


def shape(k, h):
    """Leading slowly varying transfer only. k=kappa*T, pulse from the other cases."""
    x, wx = flat.spectrum(h)
    u, wu = flat.nodes(80)
    ft = (np.cos(np.outer(x, u-0.5)) @ (wu*flat.pulse(u))
          * (1+h)*np.sinc(x*(1+h)/(2*pi)))
    return wx @ (x/np.tanh(pi*x/k)*ft**2)/pi


def check():
    m, d, q = flat.MP, flat.D, 0.1
    rg, D = 1.5e4, 1.5e6
    r = rate(m, d, D, rg)
    closed = 10/(3*pi)*(m/flat.MP)**2*(1-q*q)**2*flat.C*d**6*rg**5/D**12
    np.testing.assert_allclose(r, closed, atol=0, rtol=3e-14)
    np.testing.assert_allclose(coefficient(m, d, D, rg),
                               horizon_norm(tide(m, d, D), rg), atol=0, rtol=2e-14)
    assert rate(m, d, D, rg, 1.) == 0
    np.testing.assert_allclose(rate(m, d, 2*D, rg)/r, 2**(-12), atol=0)
    # Direct axial field at modest separation ratios to avoid dipole cancellation.
    for f in (0.01, 0.005):
        z = d/2
        distance = z/f
        odd = lambda x: 2*x*(3+x*x)/(1-x*x)**3
        axial = -2*flat.G*m/distance**3*(odd(f)-odd(q*f)/q)
        np.testing.assert_allclose(axial, tide(m, d, distance)[2, 2], rtol=3*f*f, atol=0)
    # A distinct, slow-ramp control. Do not apply this waveform to the fast lab ramp.
    k = 25000.  # D/rg=100 and c*T/D=1000
    np.testing.assert_allclose((shape(k, 4.)-shape(k, 1.))/3, k/pi, rtol=1e-10)
    # Uniform late-control bound for a constant transfer, checked with a
    # resolved toy k, separate from the adiabatic scale hierarchy.
    u, w = flat.nodes(72)
    k = 2.
    bound = (w @ (-np.log(-np.expm1(-k*u))*flat.pulse(u)))**2/(8*pi)
    assert 0 < gain(k, 1., 0, 0.) < bound
    return r


if __name__ == "__main__":
    slope = check()
    print("Far Schwarzschild, m=mP, q=.1, d=1mm, rg=15km, D=100rg.")
    print(f"Leading adiabatic dN_H/dH = {slope:.9g} /s, d(-log V)/dH = {slope/2:.9g} /s")
    print("PASS: applied tide, horizon metric vs heating, scaling, low frequency and control.")
