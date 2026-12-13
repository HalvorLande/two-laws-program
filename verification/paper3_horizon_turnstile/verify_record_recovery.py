"""Check recovery from a tidal probe, its radiated field and a copied outcome.

All fidelities of environment states use the root convention. F_rec is the
overlap with a maximally entangled source-reference input after recovery.
See record_recovery.md for the optimization over all deterministic recoveries.
"""
from math import cos, exp, log, pi, sin, sqrt
import numpy as np

if __package__:
    from .verify_tidal_channel import C, HBAR, TP, I, X, Y, Z, Probe, optimum, channel
    from .verify_escaped_radiation import graviton_number
else:
    from verify_tidal_channel import C, HBAR, TP, I, X, Y, Z, Probe, optimum, channel
    from verify_escaped_radiation import graviton_number


def pair(overlap):
    """Two normalized vectors with a prescribed real overlap."""
    return np.array([[1., 0.], [overlap, sqrt(1-overlap**2)]])


def outputs(phi, visibility, kappa, basis=Y):
    """Branch-conditioned pure amplitudes on logical meter, TT span, copy."""
    field, copy = pair(visibility), pair(kappa)
    projectors = [(I+basis)/2, (I-basis)/2]
    out = []
    for sign in (1, -1):
        amplitudes = np.exp(-0.5j*sign*phi*np.array([1, -1])) / sqrt(2)
        original = amplitudes[:, None] * field
        out.append(sum(np.einsum("ij,k->ijk", effect @ original, env)
                       for effect, env in zip(projectors, copy)))
    return np.array(out)


def split(states, kept):
    """Reshape the output into matrices indexed by accessible and lost factors."""
    lost = [i for i in range(3) if i not in kept]
    return np.array([np.transpose(v, [*kept, *lost]).reshape(2**len(kept), -1) for v in states])


def recovery_factor(states, kept):
    a, b = split(states, kept)
    cross = a @ b.conj().T
    u, s, vh = np.linalg.svd(cross)
    # Unitarily align the purifications, explicitly construct a fixed Bell recovery.
    correction = vh.conj().T @ u.conj().T
    joined = (correction @ a + b)/2
    np.testing.assert_allclose(np.linalg.norm(joined)**2, (1+s.sum())/2, atol=2e-14)
    return s.sum()


def lost_distance(states, kept):
    a, b = split(states, kept)
    return np.linalg.norm(a.conj().T @ a - b.conj().T @ b, ord="nuc")/2


def shared_factor(number, x, cosine):
    """Jointly lost coherent amplitudes alpha_b + z beta, no copied result.

    number = ||alpha_0-alpha_1||^2, x = 2 ||beta||. The real inner product
    defines the cosine (includes a phase difference as well as mode mismatch).
    """
    if number < 0 or x < 0 or abs(cosine) > 1:
        raise ValueError("Need nonnegative number and x, and cosine in [-1,1].")
    u = x * sqrt(number) * cosine
    # exp(-(N+x^2)/2) sinh(u) is bounded even for large displacements.
    a = exp(-number/2)
    b = (exp(-(number+x*x)/2+u) - exp(-(number+x*x)/2-u))/2
    return sqrt(a*a+b*b)


def wavepacket_check():
    # Independent check using coherent-state Gram matrices with complex phases,
    # nonorthogonal wave packets and branch- and meter-dependent phases.
    rng = np.random.default_rng(781)
    for _ in range(20):
        alpha0, alpha1, beta = rng.normal(size=(3, 4))+1j*rng.normal(size=(3, 4))
        alpha0, alpha1, beta = alpha0/3, alpha1/3, beta/3
        delta = alpha0-alpha1
        n, x = np.linalg.norm(delta)**2, 2*np.linalg.norm(beta)
        angle = 2*np.vdot(delta, beta).real/(x*sqrt(n))
        amplitudes = np.array([a+z*beta for a in (alpha0, alpha1) for z in (1, -1)])
        g = amplitudes.conj() @ amplitudes.T
        norm = np.diagonal(g).real
        gram = np.exp(g - (norm[:, None]+norm[None, :])/2)
        vectors = np.linalg.cholesky(gram).conj()*np.exp(1j*rng.normal(size=(4, 1)))
        a, b = vectors[:2]/sqrt(2), vectors[2:]/sqrt(2)
        exact = np.linalg.norm(a @ b.conj().T, ord="nuc")
        np.testing.assert_allclose(exact, shared_factor(n, x, angle), atol=2e-13)
        assert exp(-n/2) <= exact+1e-13 and exact < 1


def writer_strength(p, kappa):
    """One on-axis transverse quadrupole, with the same smearing as the detector."""
    if not 0 < kappa <= 1:
        raise ValueError("Use a finite radiative copy with 0 < kappa <= 1.")
    return sqrt(-2*log(kappa)/p.kernel()[0])*HBAR*p.T**2/TP


def check_writer():
    # Sum the two TT polarizations without choosing a polarization frame.
    # At every polar angle the cross term of the axial and transverse STF
    # tensors vanishes after the azimuth integral, even at finite separation.
    mu, w = np.polynomial.legendre.leggauss(24)
    az = np.arange(16)*pi/8
    a = np.diag([-1., -1., 2.])/3
    b = np.diag([1., -1., 0.])/sqrt(3)
    total = np.zeros((2, 2))
    for t, weight in zip(mu, w):
        n = np.column_stack((sqrt(1-t*t)*np.cos(az), sqrt(1-t*t)*np.sin(az), t*np.ones_like(az)))
        proj = np.eye(3)-np.einsum("ai,aj->aij", n, n)
        def contraction(u, v):
            tr = lambda m: np.trace(m, axis1=-2, axis2=-1)
            return np.mean(2*tr(proj @ u @ proj @ v) - tr(proj @ u)*tr(proj @ v))
        gram = np.array([[contraction(u, v) for v in (a, b)] for u in (a, b)])
        np.testing.assert_allclose(gram[0, 1], 0, atol=1e-14)
        total += weight*gram
    np.testing.assert_allclose(total, (16/15)*I, atol=1e-14)
    p = Probe()
    q = writer_strength(p, 0.5)
    auto = p.kernel()[0]*TP**2/p.T**6
    np.testing.assert_allclose(exp(-auto*(q*p.T/HBAR)**2/2), 0.5)


def check():
    def close(a, b):
        np.testing.assert_allclose(a, b, rtol=1e-10, atol=2e-13)

    x, r = optimum(0.10)
    for phi in (0, x*r, pi/2, 2.0):
        for v in (1, exp(-x*x/2), 0.3, 0):
            before = outputs(phi, v, 1)
            if v > 0:
                rho = channel(phi, sqrt(-2*np.log(v)))[0]
                for j, a in enumerate(split(before, [0])):
                    close(a @ a.conj().T, rho[j])
            # Read the generator and undo the resulting phase on ANY input.
            for meter, z in enumerate((1, -1)):
                close(before[0, meter]*np.exp(1j*z*phi), before[1, meter])
            for k in (1, 0.6, 0):
                out = outputs(phi, v, k)
                close(recovery_factor(out, []), abs(cos(phi)))
                close(recovery_factor(out, [0, 1, 2]), 1)
                close(recovery_factor(out, [0, 2]), 1)
                close(recovery_factor(out, [0]), sqrt(cos(phi)**2+k*k*sin(phi)**2))
                close(recovery_factor(out, [0, 1]), sqrt(1-(1-k*k)*(v*sin(phi))**2))
                close(lost_distance(out, [0, 1]), sqrt(1-k*k)*abs(v*sin(phi)))
                close(lost_distance(out, [0, 2]), 0)
                # A copy of the generator carries no branch information.
                close(recovery_factor(outputs(phi, v, k, basis=Z), [0]), 1)
                # Lost states depend on how much of the outcome was copied,
                # even though the remaining meter has the same Y statistics.
                for j, a in enumerate(split(out, [0])):
                    close(np.trace(Y @ a @ a.conj().T), (-1)**j*v*sin(phi))
    # Logical Y may be read by local Y_A and X_B followed by parity.
    encoding = np.eye(4)[:, [1, 2]]
    close(encoding.T @ np.kron(Y, X) @ encoding, Y)
    wavepacket_check()
    check_writer()


def main():
    check()
    x, r = optimum(0.10)
    phi, v = x*r, exp(-x*x/2)
    print(f"10% receiver: phase={phi:.8f}, probe visibility={v:.8f}")
    print("kappa   F_rec(copy lost)  F_rec(copy+TT lost)   F_rec(all lost)")
    for k in (1., 0.5, 0.):
        out = outputs(phi, v, k)
        values = [(1+recovery_factor(out, keep))/2 for keep in ([0, 1], [0], [])]
        print(f"{k:5.2f}   {values[0]:16.9f}  {values[1]:19.9f}   {values[2]:15.9f}")
    out = outputs(pi/2, 0, 0)
    print("Blind marginals control, distances (copy, TT, joint):",
          *(round(lost_distance(out, keep), 12) for keep in ([0, 1], [0, 2], [0])))
    p = Probe()
    print(f"Writer with kappa=0.5: q_w={writer_strength(p, 0.5):.8g} kg m^2")
    _, m = p.operating_point()
    n = graviton_number(m, p.d, 100*p.d/C, 1, p.ratio)
    print(f"Combined example, H/T_ramp=1, m={m:.9g} kg, N_source={n:.9g}")
    print("Recovery factor range with field alone lost, no copied readout:",
          *(f"{shared_factor(n,x,u):.12f}" for u in (0, 1)))
    print("PASS: erasure, logical POVM, leakage, recovery, correlations and shared field.")


if __name__ == "__main__":
    main()
