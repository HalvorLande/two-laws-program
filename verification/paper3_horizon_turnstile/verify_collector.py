"""Pre-positioned angular collectors for the mirror source. See collector.md.

Use SI units for lengths and times. Split far-field directions, never retarded
time bins. Each collector reports only once, after its full signed smearing.
"""
from dataclasses import dataclass
from math import exp, expm1, inf, isclose, pi, sqrt

import numpy as np

if __package__:
    from .verify_escaped_radiation import C, D, MP, T, angular_share, graviton_number, nodes, pulse
else:
    from verify_escaped_radiation import C, D, MP, T, angular_share, graviton_number, nodes, pulse


@dataclass(frozen=True)
class Station:
    """Two latitude bands lo <= |cos(theta)| < hi, all azimuths."""
    lo: float
    hi: float
    radius: float
    efficiency: float = 1.0
    ready: float = -inf
    delay: float = 0.0

    def __post_init__(self):
        if not (0 <= self.lo < self.hi <= 1 and self.radius > 0 and
                0 <= self.efficiency <= 1 and self.delay >= 0):
            raise ValueError("Require valid absolute-cosine bands, radius, efficiency and delay.")

    def share(self):
        # Integrate the normalized polynomial directly, avoiding cancellation
        # of its last few bits on a complete ideal aperture.
        def cumulative(mu):
            return (35*mu**3-42*mu**5+15*mu**7)/8
        return cumulative(self.hi)-cumulative(self.lo)

    def report(self, source_end, guard):
        """Time at the midpoint of this protocol's first complete report."""
        if self.ready > self.radius/C - guard:
            return inf
        return 2*self.radius/C + source_end + guard + self.delay


def corrected_share(stations, deadline, source_end, guard):
    """Fraction of difference norm squared erased, with matched profiles."""
    previous = 0
    total = 0.0
    for s in sorted(stations, key=lambda s: s.lo):
        if s.lo < previous:
            raise ValueError("Use disjoint angular sectors.")
        previous = s.hi
        arrival = s.report(source_end, guard)
        if arrival < inf and arrival <= deadline:
            total += s.efficiency*s.share()
    return min(1.0, total)


def visibility_loss(number, erased):
    if number < 0 or not 0 <= erased <= 1:
        raise ValueError("Require a nonnegative count and erased fraction in [0,1].")
    return -expm1(-0.5*number*(1-erased))


def check_quadrature():
    """Direct wavefunction integral, including a mismatched (complex) displacement."""
    # The measured generator has vacuum variance one. Wavefunctions at +/- delta/2
    # have means -/+ Im(delta). Their cross term gives a phase Re(delta)*y.
    z, w = np.polynomial.hermite.hermgauss(48)
    z, w = z*sqrt(2), w/sqrt(pi)
    for delta in (0.0, 1.2, 0.8j, 0.6+0.8j):
        a, b = delta.real, delta.imag
        psi = np.array([np.exp(-sign*b*z/2 - b*b/4 + 0.5j*sign*a*z) for sign in (1, -1)])
        np.testing.assert_allclose(abs(psi)**2 @ w, 1., atol=1e-13)
        cross = psi[0]*psi[1].conj()
        np.testing.assert_allclose(w @ cross, exp(-abs(delta)**2/2), atol=1e-13)
        for eta in (0., 0.4, 0.9, 1.):
            outcome = sqrt(eta)*z[:, None] + sqrt(1-eta)*z[None, :]
            corrected = cross[:, None] * np.exp(-1j*a*sqrt(eta)*outcome)
            expected = exp(-(abs(delta)**2-eta*a*a)/2)
            np.testing.assert_allclose(w @ corrected @ w, expected, atol=1e-13)


def check_real_projection():
    """A real Weyl subspace need not be closed under multiplication by i."""
    rng = np.random.default_rng(674)
    for rank in (1, 2, 4, 7):
        matrix = rng.normal(size=(4, rank))+1j*rng.normal(size=(4, rank))
        delta = rng.normal(size=4)+1j*rng.normal(size=4)
        coeff = np.linalg.lstsq(np.vstack((matrix.real, matrix.imag)),
                               np.r_[delta.real, delta.imag], rcond=None)[0]
        p = matrix @ coeff
        r = delta-p
        b = 1j*r/np.linalg.norm(r)
        np.testing.assert_allclose((matrix.conj().T @ b).imag, 0, atol=1e-12)
        inaccessible_gap = 2*abs(np.vdot(b, delta).imag)
        witness_bound = exp(-inaccessible_gap**2/8)
        a = np.vdot(p/np.linalg.norm(p), delta).real
        achieved = exp(-(np.linalg.norm(delta)**2-a*a)/2)
        assert isclose(witness_bound, achieved, abs_tol=2e-13)


def check(stations, end, guard):
    check_quadrature()
    check_real_projection()
    u, w = nodes(80)
    # The real waveform is p'' on opening and its negative on return.
    # Check its Fourier transform independently of the number calculation.
    freq = np.array([0.5, 2.3, 4., 10., 23.])
    kernels = np.exp(1j*freq[:, None]*u)
    np.testing.assert_allclose(kernels @ (w*pulse(u, 2)),
                               -freq**2 * (kernels @ (w*pulse(u))), atol=1e-11)
    for s in stations:
        mu, weights = nodes(24, s.lo, s.hi)
        direct = 105/8 * (weights @ (mu**2*(1-mu**2)**2))
        assert isclose(s.share(), direct, abs_tol=3e-15)
        assert s.report(end, guard) >= 2*s.radius/C + end
    f = lambda deadline: corrected_share(stations, deadline, end, guard)
    expected = [0., 0.3974609375, 0.912896, 1.]
    for j, s in enumerate(stations):
        t = s.report(end, guard)
        assert isclose(f(np.nextafter(t, 0)), expected[j], abs_tol=3e-15)
        assert isclose(f(t), expected[j+1], abs_tol=3e-15)
    # A command sent after the whole pulse cannot arm any of these gates.
    late = [Station(s.lo, s.hi, s.radius, ready=end+guard+s.radius/C) for s in stations]
    assert corrected_share(late, inf, end, guard) == 0
    assert visibility_loss(0, 0) == 0 and visibility_loss(1, 1) == 0
    # Increasing deadlines on a countable array exhausts the angular norm.
    # In this example each band has the same azimuth but a larger radius.
    sectors = [Station(1-2.**(-j), 1-2.**(-j-1), 20*2.**j) for j in range(8)]
    for j, s in enumerate(sectors):
        available = corrected_share(sectors, s.report(end, guard), end, guard)
        assert isclose(1-available, 2*angular_share(s.hi, 1), abs_tol=3e-15)
    assert 1-available < 2e-6
    assert isclose(corrected_share([Station(0, 1, 80, 0.9)], inf, end, guard), 0.9)


def main():
    end = 3*T
    guard = (D/2 + 50e-6)/C
    number = graviton_number(MP, D, T, 1.)
    stations = [Station(0, .5, 20), Station(.5, .8, 40), Station(.8, 1., 80)]
    check(stations, end, guard)
    print("Mirror source, H=T, cT/d=100, m=m_P. Full-aperture idealization.")
    print("Deadline [ns]    erased weight     1-lambda     1-F_rec")
    for t in [end, *(s.report(end, guard) for s in stations)]:
        fraction = corrected_share(stations, t, end, guard)
        loss = visibility_loss(number, fraction)
        print(f"{1e9*t:13.6f}   {fraction:14.10f}   {loss:10.5e}  {loss/2:10.5e}")
    print(f"Uniform 90% efficiency, all reports: 1-lambda={visibility_loss(number, .9):.9e}")
    print("PASS: erasing quadrature, retarded profile, weighted sectors, causal reports and missed launch.")


if __name__ == "__main__":
    main()
