"""Free radiative record for a conserved mirror source. See escaped_radiation.md.

Uses only NumPy. Frequencies x = omega*T, positions z = +/-d/2 at full
separation, hold h = H/T, mass ratio q = m/M. N is the *difference* field's
graviton number. Infinite-band results use the leading mass octupole.
"""

from math import comb, expm1, factorial, isclose, pi, sqrt

import numpy as np

G, C, HBAR = 6.67430e-11, 299792458.0, 1.054571817e-34
MP = sqrt(HBAR * C / G)
D = 1e-3
T = 100 * D / C
N = 14  # p(u) proportional to [u(1-u)]^N on [0,1]
A = 64 * ((2*N+1)*(2*N-1)*(2*N-3))**2 / ((2*N-2)*(2*N-3)*(2*N-4))


def nodes(order, lo=0., hi=1.):
    x, w = np.polynomial.legendre.leggauss(order)
    return lo + (hi-lo) * (x+1) / 2, (hi-lo) * w / 2


def pulse(u, derivative=0):
    """Derivative of the unit-area beta pulse inside its support."""
    norm = (2*N+1) * comb(2*N, N)
    return norm * sum(
        (-1)**j * factorial(derivative) * comb(N, j) * comb(N, derivative-j)
        * u**(N-derivative+j) * (1-u)**(N-j)
        for j in range(derivative+1)
    )


def ramp(u):
    """Integral of the pulse up to u in [0,1], via the binomial tail."""
    return sum(comb(2*N+1, k)*u**k*(1-u)**(2*N+1-k) for k in range(N+1, 2*N+2))


def shape(h, order=48):
    """Full mass-octupole shape integral by the nonoscillating identity."""
    if not h >= 0:
        raise ValueError("H/T must be nonnegative")
    u, w = nodes(order)
    p = w * pulse(u)
    cross = np.sum(np.outer(p, p) / (1+h+u[:, None]-u[None, :])**6)
    return (2/pi) * (A + 120 * cross)


def graviton_number(m, d, duration, h, q=0.1):
    if not (m > 0 and d > 0 and duration > 0 and 0 < q <= 1):
        raise ValueError("positive masses, distance and switching time with m <= M required")
    return (8/945) * (m/MP)**2 * (1-q*q)**2 * (d/(2*C*duration))**6 * shape(h)


def spectrum(h, hi=160., order=16):
    """Independent Fourier quadrature in 0 <= x <= hi. Returns nodes and weights."""
    panels = int(np.ceil(hi * (1+h) / 6))
    v, w = nodes(order)
    return (hi/panels * (np.arange(panels)[:, None]+v)).ravel(), np.tile(w, panels)*hi/panels


def fourier_integrals(h, hi=160., order=16):
    """Direct number and energy integrals, omitting the common prefactor."""
    x, wx = spectrum(h, hi, order)
    u, w = nodes(96)
    centered = np.cos(x[:, None] * (u-0.5)) @ (w*pulse(u))
    power = (4/pi)*wx*x**5 * np.square(centered * np.sin(x*(1+h)/2))
    return power.sum(), power @ x


def finite_source(h, speed_scale=100., radius_ratio=0.05, q=0.1, hi=80., order=16):
    """Finite band only. Exact linear retarded source with cT/d and a/d given."""
    x, wx = spectrum(h, hi, order)
    u, wu = nodes(96)
    mu, wm = nodes(order)
    wm *= (105/8) * mu**2 * (1-mu**2)**2  # both hemispheres
    y = x * radius_ratio / speed_scale
    form = np.where(y < 0.02, 1-y**2/10+y**4/280-y**6/15120,
                    3*(np.sin(y)-y*np.cos(y))/y**3)
    z = np.cbrt(ramp(u))
    time = np.sin(x[:, None]*(u-1-h/2)) * (wu*pulse(u))
    angle_average = np.zeros_like(x)
    for cosine, weight in zip(mu, wm):
        b = cosine * x[:, None] * z / (4*pi*speed_scale)
        amp = np.sum(time * np.sinc((1+q)*b) * np.sinc((1-q)*b), axis=1)
        angle_average += weight * amp**2
    return (4/pi)*np.sum(wx*x**5 * form**2 * angle_average)


def angular_share(mu_lo, mu_hi):
    """All azimuths, mu = cos(theta)."""
    if not -1 <= mu_lo <= mu_hi <= 1:
        raise ValueError("cosines must be ordered in [-1,1]")

    def primitive(mu):
        return (105/16) * (mu**3/3 - 2*mu**5/5 + mu**7/7)
    return primitive(mu_hi) - primitive(mu_lo)


def record(number):
    """Return 1-visibility and optimum equal-prior error for the escaped modes."""
    if not number >= 0:
        raise ValueError("negative coherent displacement squared")
    return -expm1(-number/2), np.exp(-number)/(2*(1+sqrt(-expm1(-number))))


def check():
    u, w = nodes(64)
    assert isclose(w @ pulse(u), 1., rel_tol=2e-14)
    assert np.allclose(ramp(u)+ramp(1-u), 1., rtol=0, atol=1e-14)
    assert isclose(angular_share(-1, 1), 1., abs_tol=2e-15)
    assert isclose(angular_share(0, 1), 0.5, abs_tol=1e-15)
    # Parseval for the fourth moment derivative. The two pulses are disjoint.
    energy_shape = 2 * (w @ pulse(u, 3)**2)
    for h in (0., 1., 4.):
        number, energy = fourier_integrals(h)
        assert isclose(number, shape(h), rel_tol=2e-12)
        assert isclose(energy, energy_shape, rel_tol=2e-12)
        assert isclose(shape(h, 32), shape(h), rel_tol=2e-12)
    assert shape(0) > shape(1) > shape(4) > shape(float("inf"))
    assert isclose(shape(float("inf")), 2*A/pi, rel_tol=1e-14)
    count = graviton_number(MP, D, T, 1)
    assert isclose(count, 1.2974427360912884e-10, rel_tol=1e-12)
    assert graviton_number(MP, D, T, 1, q=1) == 0
    assert isclose(graviton_number(MP, D, 2*T, 1)*64, count)
    assert isclose(graviton_number(2*MP, 2*D, 2*T, 1), 4*count)
    # Restore SI units independently from the luminosity and the mean energy.
    moment = 2*MP*(1-0.1**2)*(D/2)**3
    joules = 2*G*moment**2 * energy_shape / (945*C**7*T**7)
    mean_omega = energy_shape / (shape(1)*T)
    assert isclose(joules / (HBAR*mean_omega), count, rel_tol=1e-12)
    assert record(0.) == (0., 0.5)
    assert isclose(1-record(1.)[0], (1-record(0.5)[0])**2)
    leading = fourier_integrals(1, hi=80.)[0]
    finite = finite_source(1)
    assert isclose(finite, finite_source(1, order=24), rel_tol=1e-11)
    assert isclose(finite, finite_source(1, hi=120.), rel_tol=1e-11)
    assert finite_source(0.5) > finite > finite_source(4)
    assert isclose(leading, finite_source(1, speed_scale=1e6), rel_tol=1e-9)
    assert 0.99 < finite/leading < 1
    return joules, mean_omega, finite/leading


def main():
    joules, mean_omega, ratio = check()
    print("Flat-space mirror source, m=mP, M=10m, d=1 mm, cT/d=100")
    print("H/T       I(H/T)          N_diff        1-visibility      error")
    for h in (0., 1., 4., float("inf")):
        n = graviton_number(MP, D, T, h)
        loss, error = record(n)
        print(f"{h:3g}   {shape(h):14.6f}   {n:.9e}   {loss:.9e}   {error:.12f}")
    print(f"Difference energy = {joules:.9e} J, mean omega at H=T = {mean_omega:.9e}/s")
    frac = fourier_integrals(1, hi=20.)[0]/shape(1)
    print(f"At H=T fraction below omega*T=20: {frac:.9f}. North hemisphere: {frac/2:.9f}.")
    print(f"Finite-source / leading octupole, H=T, omega*T<=80: {ratio:.9f}")
    print("PASS: normalization, Parseval, interference, SI scaling, escape and retardation.")


if __name__ == "__main__":
    main()
