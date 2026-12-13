"""Two compact, oppositely switched quadrupole probes. See tidal_channel.md.

All lengths are metres and the sampling duration is seconds. Noise integrals
use u = omega*T and are returned in units of t_P**2 / T**6. No assumed
strain floor, area coefficient, or ultraviolet cutoff enters this model.
"""
from statistics import NormalDist
from dataclasses import dataclass, replace
from math import asin, cos, exp, log, pi, sin, sqrt, tan

import numpy as np

if __package__:
    from .verify_decoder import C, G, HBAR, MP, UG, decoded_bits
else:
    from verify_decoder import C, G, HBAR, MP, UG, decoded_bits

TP = sqrt(HBAR * G / C**5)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1, -1])
I = np.eye(2)


@dataclass(frozen=True)
class Probe:
    d: float = 1e-3
    a: float = 50e-6
    L: float = 0.75e-3
    ell: float = 25e-6
    T: float = 0.4e-3/C
    ratio: float = 0.1  # m/M

    def __post_init__(self):
        if not (self.T > 0 and 0 < self.ratio <= 1 and self.d > 0 and
                self.ell > 0 and self.a > 0 and self.L > self.d/2 + self.a + self.ell):
            raise ValueError("Require exterior apertures, positive scales and 0 < m/M <= 1.")

    @property
    def radius(self):
        return self.L + self.ell + C*self.T/2

    @property
    def mu_p(self):
        """Absolute differential tide in branch 0 at m=m_P, including recoil."""
        r, b = self.d/(2*self.L), self.ratio

        def odd(x):
            return 2*x*(3+x*x)/(1-x*x)**3

        return 2*G*MP/self.L**3 * (odd(r) - odd(b*r)/b)

    def kernel(self, step=0.05, upper=1200):
        """Auto, cross and differential variances. Form 1-W before integration."""
        u = np.arange(0, upper, step) + step/2
        pulse = np.sinc(u/(16*pi))**8
        aperture = ball(u*self.ell/(4*C*self.T))**4
        base = (8/(15*pi))*step*u**5*(pulse*aperture)**2
        diff = one_minus_w(2*u*self.L/(C*self.T))
        return np.array([base.sum(), np.sum(base*(1-diff)), 2*np.sum(base*diff)])

    def sigma(self):
        return TP/self.T**3 * sqrt(self.kernel()[2])

    def operating_point(self, error=0.10):
        """First crossing optimized over a known quadrupole strength, equal priors."""
        x, r = optimum(error)
        sigma = self.sigma()
        q = x*HBAR/(self.T*sigma)
        mass = MP*r*sigma/self.mu_p if self.mu_p > 0 else np.inf
        return q, mass


def ball(x):
    """Uniform unit-ball Fourier transform. Use its series near the origin."""
    x = np.asarray(x, dtype=float)
    z = np.where(abs(x) < 0.1, 1, x)
    y = x*x
    return np.where(abs(x) < 0.1, 1-y/10+y**2/280-y**3/15120+y**4/1330560,
                    3*(np.sin(z)-z*np.cos(z))/z**3)


def one_minus_w(x):
    """Differential TT kernel, including the small-baseline cancellation."""
    x = np.asarray(x, dtype=float)
    z = np.where(abs(x) < 0.5, 1, x)
    y = x*x
    series = y/14*(1-y/36*(1-y/66*(1-y/104*(1-y/150*(1-y/204)))))
    exact = 1-15*((3-z*z)*np.sin(z)-3*z*np.cos(z))/z**5
    return np.where(abs(x) < 0.5, series, exact)


def ideal_sample_mass(probe, error=0.10):
    """Data processing floor for arbitrary meters of the same commuting sample."""
    if not 0 < error < 0.5:
        raise ValueError("Use a nontrivial target in (0,1/2).")
    if probe.mu_p == 0:
        return np.inf
    return -NormalDist().inv_cdf(error)*probe.sigma()*MP/probe.mu_p


def optimum(error):
    """Return x=qT*sigma/hbar and r=mu/sigma minimizing r at fixed error."""
    if not 0 < error < 0.5:
        raise ValueError("Use a nontrivial target in (0,1/2).")
    lo, hi = 0.0, pi/2
    for _ in range(64):
        phase = (lo + hi)/2
        if sin(phase)*exp(-phase/(2*tan(phase))) < 1-2*error:
            lo = phase
        else:
            hi = phase
    x = sqrt(phase/tan(phase))
    return x, phase/x


def channel(phase, x):
    """Two logical probe states and Born probabilities (outcomes by branch)."""
    v = exp(-x*x/2)
    states = np.array([(I+v*(cos(phase)*X + sign*sin(phase)*Y))/2 for sign in (1, -1)])
    effects = np.array([(I+sign*Y)/2 for sign in (1, -1)])
    return states, np.einsum("yij,bji->yb", effects, states).real


def check():
    def close(a, b, atol=1e-12, rtol=1e-10):
        np.testing.assert_allclose(a, b, atol=atol, rtol=rtol)

    probe = Probe()
    close(replace(probe, ratio=1).mu_p, 0)
    close(G*MP/C**3, TP, atol=0)
    # Direct 3D mean reduced to a polar integral on an outer sphere.
    mu, w = np.polynomial.legendre.leggauss(80)
    for p in (probe, replace(probe, L=1e-3)):
        def ezz(offset):
            h = offset+p.ell*mu
            r2 = h*h+p.ell**2*(1-mu**2)
            return G*MP*np.dot(w, (1-3*h*h/r2)/r2**1.5)/2
        for b in (1, -1):
            def tide(z):
                return ezz(z-b*p.d/2)+ezz(z+b*p.ratio*p.d/2)/p.ratio
            close(tide(p.L)-tide(-p.L), -b*p.mu_p, atol=1e-21)
    # Angular TT projection and radial Fourier transforms independently.
    for t in (0, 0.1, 0.45, 0.5, 1, 2, 11, 50):
        close(1-one_minus_w(t), 15/16*np.dot(w, (1-mu**2)**2*np.cos(t*mu)))
        close(ball(t), 0.75*np.dot(w, (1-mu**2)*np.cos(t*mu)))
    for ct_d in (0.2, 0.4, 1, 2, 4, 8, 32):
        p = replace(probe, T=ct_d*probe.d/C)
        auto, cross, diff = p.kernel()
        close([auto, cross, diff], p.kernel(step=0.025, upper=1800), atol=2e-10)
        close(diff, 2*(auto-cross))
        assert auto > abs(cross) and diff > 0
        if p.radius < 2*p.L:
            # Spacelike real-space kernel bounds independent of Fourier quadrature.
            h = 2*p.L/(C*p.T)
            width = 1+2*p.ell/(C*p.T)
            assert 64/pi/h**6 <= cross <= 64/pi/(h*h-width**2)**3
    for error in (0.25, 0.10, 0.05, 0.01):
        x, r = optimum(error)
        phi = x*r
        close(x*x, phi/tan(phi))
        states, born = channel(phi, x)
        close(born, [[1-error, error], [error, 1-error]])
        close(np.linalg.eigvalsh(states[0]-states[1]), [2*error-1, 1-2*error])
        # Independent check of the minimized first threshold over the viable strengths.
        grid = np.linspace(0.0001, sqrt(-2*log(1-2*error)), 20001)
        direct = np.arcsin(np.minimum(1, (1-2*error)*np.exp(grid**2/2)))/grid
        close(min(direct), r, rtol=1e-7)
        q, m = probe.operating_point(error)
        floor = ideal_sample_mass(probe, error)
        close(NormalDist().cdf(-floor/MP*probe.mu_p/probe.sigma()), error)
        assert m > floor
        close(q*probe.T*probe.sigma()/HBAR, x)
        close(q*probe.T*probe.mu_p*m/MP/HBAR, phi)
        close(asin((1-2*error)*exp(x*x/2)), phi)
    _, blind = channel(pi, 0.23)
    close(blind, np.full((2, 2), 0.5))


def main():
    check()
    p = Probe()
    x, r = optimum(0.1)
    print(f"Vacuum TT kernel (auto, cross, diff) * T^6/t_P^2: {p.kernel()}")
    print(f"Tide at m_P: {p.mu_p:.9e} /s^2, differential RMS: {p.sigma():.9e} /s^2")
    print(f"10% optimum x={x:.8f} phase={x*r:.8f} r={r:.8f} v={exp(-x*x/2):.8f}")
    print(f"10% floor for any receiver of these commuting samples: {ideal_sample_mass(p)/MP:.7g} m_P")
    print("Born channel (rows = outcomes, columns = branches)")
    print(channel(x*r, x)[1], f"I={decoded_bits(.10):.8f} bits")
    print("Fixed L/d=.75. T changes the required diamond size. Retune q in each row.")
    print(" cT/d  Rmin/d    cross/auto    q [kg m^2]     m/m_P       mass [ug]")
    for t in (0.2, 0.4, 1, 2, 4, 8, 32):
        probe = replace(p, T=t*p.d/C)
        a, b, _ = probe.kernel()
        q, m = probe.operating_point()
        print(f"{t:5.1f}  {probe.radius/p.d:6.3f}    {b/a:10.7f}   {q:11.4e}  {m/MP:11.6g}  {m/UG:12.6g}")
    print("PASS: finite aperture, TT kernel, causal support, spectral optimum and aliases.")


if __name__ == "__main__":
    main()
