"""One use of the conditional Paper 3 receiver model. See decoder.md for the proof.

s = full difference of X means / single-branch standard deviation.
The signed Weyl projection is classical. Encoding it as a coherent state with
the given calibration is an extra hypothesis. No area coefficient enters here.
"""

from dataclasses import dataclass
from math import erfc, exp, expm1, log, log2, pi, sqrt
from statistics import NormalDist

import numpy as np

G, C, HBAR = 6.67430e-11, 299792458.0, 1.054571817e-34
LP = sqrt(HBAR * G / C**3)
MP = sqrt(HBAR * C / G)
UG = 1e-9  # kg
NORMAL = NormalDist()


@dataclass(frozen=True)
class Receiver:
    """Lengths in metres. nu sets the input calibration, eta the transmissivity."""
    a: float = 50e-6
    dx: float = 1e-3
    R: float = 1e-3
    nu: float = 1.0
    eta: float = 1.0

    def __post_init__(self):
        if not (self.a > 0 and self.dx > 0 and self.R >= self.a + self.dx / 2):
            raise ValueError("Require positive lengths and R >= a + dx/2.")
        if not (self.nu > 0 and 0 <= self.eta <= 1):
            raise ValueError("Require nu > 0 and 0 <= eta <= 1.")

    @property
    def gain(self):
        """s at one Planck mass."""
        return sqrt(self.eta * 15 / 14) * (self.dx / self.R)**3 / self.nu

    def rim_means(self, mass, order=128):
        """Independent integral of each branch's R² C11 against unit RMS u3."""
        mu, w = np.polynomial.legendre.leggauss(order)
        z = self.dx / 2
        u3 = mu * (1 - mu**2) / sqrt(8 / 105)
        h = []
        for sign in (1, -1):  # centre at +z gives negative mean
            d2 = (self.R - z)**2 + 2 * self.R * z * (1 - sign * mu)
            c11 = -3 * (G * mass / C**2) * z**2 * (1 - mu**2) / d2**2.5
            h.append(self.R**2 * np.dot(w, u3 * c11) / 2)
        return np.array(h) * sqrt(self.eta) / (self.nu * LP / self.R)

    def masses_ug(self, error):
        return thresholds_ug(self.gain, error)


def thresholds_ug(gain, error):
    """All POVMs, then one quadrature. Infinite for exact recovery or total loss."""
    if not (0 <= error < 0.5 and 0 <= gain < np.inf):
        raise ValueError("Use 0 <= target error < 1/2 and finite nonnegative gain.")
    if error == 0 or gain == 0:
        return (float("inf"),) * 2
    s_h = 2 * sqrt(-log(4 * error * (1 - error)))
    s_x = -2 * NORMAL.inv_cdf(error)
    return tuple(s * MP / (UG * gain) for s in (s_h, s_x))


def helstrom_error(s):
    # Rationalized for large s. expm1 maintains accuracy near zero.
    return exp(-s*s/4) / (2 * (1 + sqrt(-expm1(-s*s/4))))


def quadrature_error(s):
    return 0.5 * erfc(abs(s) / (2 * sqrt(2)))


def decoded_bits(error):
    if error == 0:
        return 1.0
    return 1 + error * log2(error) + (1 - error) * log2(1 - error)


def states(s, phase_slope=0.0):
    """rho_0, rho_1 for coherent amplitudes ±(1+i*phase_slope)s/4 in cat basis."""
    exponent = -(1 + phase_slope**2) * s*s / 8
    even, odd = sqrt((1 + exp(exponent))/2), sqrt(-expm1(exponent)/2)
    psi = np.array([[even, -odd], [even, odd]])
    return np.einsum("bi,bj->bij", psi, psi)


def born(effects, rho):
    """Any finite POVM compressed to the branch span. Rows = outcomes, columns = b."""
    effects = np.asarray(effects)
    np.testing.assert_allclose(effects, effects.conj().transpose(0, 2, 1), atol=1e-13)
    np.testing.assert_allclose(effects.sum(axis=0), np.eye(2), atol=1e-13)
    if np.min(np.linalg.eigvalsh(effects)) < -1e-13:
        raise ValueError("A POVM effect must be positive.")
    return np.einsum("yij,bji->yb", effects, rho).real


def optimal_effects():
    return np.array([[[1, -1], [-1, 1]], [[1, 1], [1, 1]]]) / 2


def homodyne_density(x, s, angle=0.0, phase_slope=0.0):
    """<x_angle|rho_b|x_angle> in the vacuum-variance-one convention."""
    separation = s * (np.cos(angle) + phase_slope * np.sin(angle))
    mean = np.array([-0.5, 0.5]) * separation
    return np.exp(-0.5 * (np.asarray(x)[..., None] - mean)**2) / sqrt(2*pi)


def analog_channel(s, order=96):
    """Integrate the raw densities on both half-lines, before and after binning."""
    nodes, weights = np.polynomial.legendre.leggauss(order)
    half = (12 + abs(s)/2) / 2  # truncate at least 12 SD beyond either mean
    x = half * (nodes + 1)
    density = homodyne_density(np.stack([-x, x]), s)
    mixture = density.mean(axis=2, keepdims=True)
    bits = (density * np.log2(density / mixture)).mean(axis=2)
    return half * np.einsum("n,ynb->yb", weights, density), half * (bits @ weights).sum()


def check_fixed_marginal(s):
    """Independent x-space check of the two endpoint constructions in decoder.md."""
    nodes, weights = np.polynomial.legendre.leggauss(64)
    x = (8 * (nodes + 1))[None, :] * np.array([[-1], [1]])
    x = x.ravel()
    weights = np.tile(8 * weights, 2)
    p = homodyne_density(x, s) * weights[:, None]
    # Keep the entire homodyne channel. A smooth relative phase makes the
    # two pure states orthogonal. The phase integral uses independent nodes.
    amplitude = np.sqrt(p).astype(complex)
    cdf = np.array([NORMAL.cdf(t) for t in x])
    amplitude[:, 1] *= np.exp(2j * pi * cdf)
    np.testing.assert_allclose(amplitude.conj().T @ amplitude, np.eye(2), atol=2e-12)
    np.testing.assert_allclose(abs(amplitude)**2, p, atol=2e-14)
    # Retain a common component and two disjoint residuals. The spectral
    # optimum for unrestricted measurements now equals the sign risk.
    common = np.sqrt(p.min(axis=1))
    residual = np.sqrt(p - p.min(axis=1, keepdims=True))
    rho = np.array([np.outer(common, common) + np.outer(r, r) for r in residual.T])
    np.testing.assert_allclose(np.diagonal(rho, axis1=1, axis2=2).T, p, atol=2e-14)
    spectrum = np.linalg.eigvalsh(rho[0] - rho[1])
    np.testing.assert_allclose(0.5 - np.abs(spectrum).sum()/4, quadrature_error(s), atol=2e-12)


def check():
    def close(value, target):
        np.testing.assert_allclose(value, target, atol=2e-12, rtol=2e-11)

    base = Receiver()
    for receiver in (base, Receiver(R=0.6e-3), Receiver(R=2e-3, eta=0.6, nu=2)):
        mass = 1.7 * MP
        close(receiver.rim_means(mass), np.array([-0.5, 0.5]) * 1.7 * receiver.gain)
        for error in (0.01, 0.05, 0.10, 0.25):
            for m, risk in zip(receiver.masses_ug(error), (helstrom_error, quadrature_error)):
                close(risk(m * UG * receiver.gain / MP), error)
    close(Receiver(eta=0.25).masses_ug(0.1), 2 * np.array(base.masses_ug(0.1)))
    assert base.masses_ug(0) == Receiver(eta=0).masses_ug(0.1) == (np.inf, np.inf)

    parity = np.array([np.diag([1, 0]), np.diag([0, 1])])
    for s in (0.0, 0.1, 1.0, 2.0, 3.5, 6.0):
        rho = states(s)
        p = born(optimal_effects(), rho)
        p_x, info_x = analog_channel(s)
        for channel, error in ((p, helstrom_error(s)), (p_x, quadrature_error(s))):
            close(channel, [[1-error, error], [error, 1-error]])
        # Independent spectral optimum and raw (unbinned) information check.
        delta = np.linalg.eigvalsh(rho[0] - rho[1])
        close(0.5 - np.abs(delta).sum()/4, p[1, 0])
        close(info_x, analog_channel(s, 144)[1])
        assert decoded_bits(p_x[1, 0]) - 2e-12 <= info_x <= decoded_bits(p[1, 0]) + 2e-12
        parity_channel = born(parity, rho)
        close(parity_channel[:, 0], parity_channel[:, 1])
        close(born(optimal_effects(), rho[::-1]), p[::-1])
        # Changing just the conjugate signal reproduces the entire X marginal.
        x = np.linspace(-5, 5, 101)
        close(homodyne_density(x, s, phase_slope=1), homodyne_density(x, s))
        close(born(optimal_effects(), states(s, 1))[1, 0], helstrom_error(s * sqrt(2)))
    for s in (0.5, 1.0, 2.0):
        check_fixed_marginal(s)
    close(helstrom_error(1), 0.26484089591906334)
    close(quadrature_error(1), 0.3085375387259869)


def main():
    check()
    base = Receiver()
    p_x, info_x = analog_channel(1.0)
    p_h = born(optimal_effects(), states(1.0))
    print("Conditional one-mode model. Equal priors. One use. No postselection.")
    print(f"m_P = {MP / UG:.6f} ug, s(m_P) = {base.gain:.8f} at R=dx.")
    print("s=1 channels (rows are outcomes, columns are branches)")
    print("All POVMs optimum\n", p_h, f" I = {decoded_bits(p_h[1, 0]):.8f} bits")
    print("Homodyne sign\n", p_x, f" I = {decoded_bits(p_x[1, 0]):.8f} bits")
    print(f"Raw homodyne I = {info_x:.8f} bits. Parity-invariant I = 0.")
    print("dx/a   R/dx    error    all POVMs [ug]    quadrature [ug]")
    for ratio, errors in [(1, [0.25, 0.10, 0.05, 0.01, 0]), (0.6, [0.10]), (2, [0.10])]:
        r = Receiver(R=ratio * base.dx)
        for e in errors:
            h, x = r.masses_ug(e)
            print(f"{r.dx/r.a:4.0f}   {ratio:4.2f}    {e:5.2f}    {h:14.6f}    {x:15.6f}")
    print("Parity-invariant effects: no finite threshold below 50% error.")
    # A DISTINCT encoding. Treat the weighted shear-template distance as s.
    # This explicitly assumes a unit-noise matched mode. No universal K is used.
    from verify_area_tail import area_coefficient

    print("\nSeparate model: unit-noise matched shear mode at 10% error.")
    print("dx/a   R/a       K       s=1 [ug]   all POVMs [ug]   quadrature [ug]")
    for dx_a, clearance in ((20, 10), (20, 2), (250, 2)):
        k = area_coefficient(dx_a, clearance)
        m1 = MP / UG / sqrt(k)
        h, x = thresholds_ug(sqrt(k), 0.10)
        np.testing.assert_allclose([helstrom_error(h / m1), quadrature_error(x / m1)], 0.1)
        print(f"{dx_a:4} {dx_a/2+clearance:5.0f} {k:10.4f} {m1:10.5f} {h:16.5f} {x:17.5f}")
    print("PASS: geometry, trace probabilities, spectral optimum, information, thresholds.")


if __name__ == "__main__":
    main()
