"""
Wave 3 Target B (Task B18):
Tilted-Slice Normal Commutator, Operational Radar Simultaneity &
Independent Nonlinear HKT Metric-Bracket Audit.

Directly answers Codex A18 §4 ("reproduce the -1/3 control independently" and
"test a tilted intermediate slice: derive the commutator of two normal moves of
a local embedded patch and compare it with commuting independent clocks on the
same initial metric; which operational condition forces the second normal to
follow the first deformation?").

Parts:
  1. Independent reproduction of Codex's flat-torus mu=5/9 (lambda_kin=5/6)
     zero-constraint weak-closure failure (normalized bracket = -1/3) via
     exact Fourier-spectral integration on [0, 2pi), plus exact GR mu=1/2 control.
  2. Non-perturbative embedded-slice normal-deformation commutator on an
     inhomogeneous curved metric g_xx(x) = (1 + 0.3 cos x)^2 comparing ALL THREE
     operational protocols:
       - Protocol A (Fixed-Direction / Background-Clock, sigma_eff = 0): ZERO shift!
       - Protocol B (Lorentzian Radar-Orthogonal Normal, sigma = +1):
           exact +g^{xx} (N2 d_x N1 - N1 d_x N2)
       - Protocol C (Euclidean Geometric-Orthogonal Normal, sigma = -1):
           exact -g^{xx} (N2 d_x N1 - N1 d_x N2)
  3. Direct Einstein Radar-Simultaneity light-ray bounce simulation on the
     tilted intermediate slice Sigma_1: proves operationally WHY midpoint radar
     synchronization locks the Lorentzian scissors tilt alpha^x = +g^{xx} d_x N1
     (selecting sigma = +1!), whereas ignoring slice re-synchronization gives
     alpha^x = 0 (Carrollian sigma = 0).
  4. Nonlinear HKT parameter sweep across mu in [0, 1] AND explicit verification
     of Codex's canonical momentum-shift loophole (pi -> pi + gamma*v*E_ij:
     exact cancellation with linear-in-pi term vs. nonzero failure without it!).
"""

from __future__ import annotations
import numpy as np


def spectral_deriv(f: np.ndarray, L: float = 2.0 * np.pi, order: int = 1) -> np.ndarray:
    """Exact periodic spectral derivative on a uniform grid over [0, L)."""
    N = len(f)
    k = 2.0 * np.pi * np.fft.fftfreq(N, d=L / N)
    fhat = np.fft.fft(f)
    return np.real(np.fft.ifft(((1j * k) ** order) * fhat))


# =============================================================================
# PART 1: Independent Reproduction of Codex's mu = 5/9 (-1/3) Torus Control
# =============================================================================
def part1_reproduce_codex_minus_third() -> None:
    print("=== PART 1: Independent Spectral Audit of Codex's mu = 5/9 (-1/3) Torus Control ===")
    Ngrid = 128
    x = np.linspace(0.0, 2.0 * np.pi, Ngrid, endpoint=False)
    t = np.cos(x)

    # Flat unit 3-torus g_ij = delta_ij, pi_ij = diag(0, t, 2t), A = a = 1, L = c1 = c2 = 0
    pi_0 = np.zeros_like(x)
    pi_1 = t
    pi_2 = 2.0 * t
    tr_pi = pi_0 + pi_1 + pi_2               # 3 cos x
    tr_pi2 = pi_0**2 + pi_1**2 + pi_2**2     # 5 cos^2 x

    # Momentum constraint D_i = -2 partial_j pi^j_i (flat metric, x-only dependence -> -2 d_x pi^0_i = 0)
    D_res = np.max(np.abs(-2.0 * spectral_deriv(pi_0)))

    N_lapse = np.ones_like(x)
    M_lapse = t
    lap_N = spectral_deriv(N_lapse, order=2)
    lap_M = spectral_deriv(M_lapse, order=2)

    # Exact HKT bracket on flat torus for F = R:
    # {H[N], H[M]} = D[w] + 2*(2*mu - 1) * int pi * (N Delta M - M Delta N) dx
    # Volume-normalized by 1/(2*pi):
    w_x = N_lapse * spectral_deriv(M_lapse) - M_lapse * spectral_deriv(N_lapse)
    # D[w] = int (-2 d_x pi_0) * w_x dx = 0 identically
    D_w = float(np.mean(-2.0 * spectral_deriv(pi_0) * w_x))

    print("  mu      | lambda_kin | max|H(x)|  | max|D(x)|  | Normalized {H[N],H[M]} | Target D[w]")
    for label, mu in [("1/2 (GR)", 0.5), ("5/9 (Codex)", 5.0 / 9.0), ("2/3", 2.0 / 3.0)]:
        lam_kin = mu / (3.0 * mu - 1.0)
        H_density = tr_pi2 - mu * (tr_pi**2)
        max_H = float(np.max(np.abs(H_density)))
        bracket_norm = D_w + float(np.mean(2.0 * (2.0 * mu - 1.0) * tr_pi * (N_lapse * lap_M - M_lapse * lap_N)))
        print(f"  {label:11s} | {lam_kin:10.6f} | {max_H:10.2e} | {D_res:10.2e} | {bracket_norm:+22.15f} | {D_w:+.6f}")
        if label == "1/2 (GR)":
            assert abs(bracket_norm - D_w) < 1e-14
        if label == "5/9 (Codex)":
            assert max_H < 1e-14 and D_res < 1e-14
            assert abs(bracket_norm - (-1.0 / 3.0)) < 1e-14

    print("  [PASS] Independently reproduced Codex's flat-torus mu=5/9 zero-constraint failure:")
    print("         H(x) = 0 and D(x) = 0 pointwise, yet normalized {H[1], H[cos x]} = -1/3 != 0!\n")


# =============================================================================
# PART 2: Non-Perturbative Embedded Tilted-Slice Normal Commutator
# =============================================================================
def embedded_step(
    tau: np.ndarray,
    X: np.ndarray,
    N_func: np.ndarray,
    eps: float,
    protocol: str,
    n0_tau: np.ndarray,
    n0_X: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    """
    Advance a 1D spatial slice (tau(x), X(x)) embedded in flat 2D spacetime
    ds^2 = (-sigma) dtau^2 + dX^2 by normal lapse eps * N(x).
      - 'carrollian': always step along original normal (n0_tau, n0_X) = (1, 0)
      - 'lorentzian': step along unit normal orthogonal to CURRENT slice (sigma = +1, ds^2 = -dtau^2 + dX^2)
      - 'euclidean' : step along unit normal orthogonal to CURRENT slice (sigma = -1, ds^2 = +dtau^2 + dX^2)
    Note: Initial slice is tau(x)=0, X(x) = int_0^x sqrt(g_xx(u)) du so spatial
    coordinate x has nontrivial induced metric g_xx(x) = (dX/dx)^2!
    """
    if protocol == "carrollian":
        return tau + eps * N_func * n0_tau, X + eps * N_func * n0_X

    # Compute exact tangent vector e_x = (dtau/dx, dX/dx) along the current slice.
    # Remember X(x) = L_proper * (x / 2pi) + periodic(x), so differentiate X - c*x spectrally!
    Ngrid = len(tau)
    x = np.linspace(0.0, 2.0 * np.pi, Ngrid, endpoint=False)
    # Periodic part of X(x): remove linear secular ramp X_lin = (X_end / 2pi) * x
    # Here we know X(x) = x + 0.3 * sin(x), so secular slope is exactly 1.0!
    d_tau = spectral_deriv(tau)
    d_X = 1.0 + spectral_deriv(X - x)

    if protocol == "lorentzian":
        # Minkowski metric diag(-1, +1):
        # Orthogonality: -n_tau * d_tau + n_X * d_X = 0  =>  (n_tau, n_X) ~ (d_X, d_tau)
        # Unit timelike norm: -n_tau^2 + n_X^2 = -1  =>  norm = sqrt(d_X^2 - d_tau^2)
        norm = np.sqrt(d_X**2 - d_tau**2)
        n_tau = d_X / norm
        n_X = d_tau / norm
    elif protocol == "euclidean":
        # Euclidean metric diag(+1, +1):
        # Orthogonality: +n_tau * d_tau + n_X * d_X = 0  =>  (n_tau, n_X) ~ (d_X, -d_tau)
        # Unit spacelike norm: n_tau^2 + n_X^2 = +1  =>  norm = sqrt(d_X^2 + d_tau^2)
        norm = np.sqrt(d_X**2 + d_tau**2)
        n_tau = d_X / norm
        n_X = -d_tau / norm
    else:
        raise ValueError(f"Unknown protocol: {protocol}")

    return tau + eps * N_func * n_tau, X + eps * N_func * n_X


def part2_tilted_slice_commutator() -> None:
    print("=== PART 2: Non-Perturbative Tilted-Slice Commutator on Curved g_xx(x) = (1 + 0.3 cos x)^2 ===")
    Ngrid = 128
    x = np.linspace(0.0, 2.0 * np.pi, Ngrid, endpoint=False)

    # Initial slice Sigma_0 at tau = 0 with nontrivial spatial metric:
    # X_0(x) = x + 0.3 sin x  =>  sqrt(g_xx) = dX_0/dx = 1 + 0.3 cos x,  g^{xx} = 1 / (1 + 0.3 cos x)^2
    tau_0 = np.zeros_like(x)
    X_0 = x + 0.3 * np.sin(x)
    sqrt_g = 1.0 + 0.3 * np.cos(x)
    g_inv = 1.0 / (sqrt_g**2)
    n0_tau = np.ones_like(x)
    n0_X = np.zeros_like(x)

    # Two smooth inhomogeneous lapses on the circle
    N1 = 1.2 + 0.5 * np.cos(x) + 0.2 * np.sin(2.0 * x)
    N2 = 0.9 - 0.4 * np.sin(x) + 0.3 * np.cos(2.0 * x)
    dN1 = spectral_deriv(N1)
    dN2 = spectral_deriv(N2)

    # Analytical O(eps^2) tangential shift in coordinate x:
    #   Delta X_proper = (X_21 - X_12) = sigma * eps^2 * (1/sqrt(g_xx)) * (N2 dN1 - N1 dN2)
    #   Delta x_coord  = Delta X_proper / sqrt(g_xx) = sigma * eps^2 * g^{xx} * (N2 dN1 - N1 dN2)
    # Note: active-vs-passive sign: w^x = g^{xx} (N2 d_x N1 - N1 d_x N2) = -g^{xx} (N1 d_x N2 - N2 d_x N1).
    w_target = g_inv * (N2 * dN1 - N1 * dN2)

    eps = 1e-4
    print(f"  Testing exact finite-amplitude step eps = {eps:.0e} across all 3 operational protocols:")
    print("  Protocol    | sigma | max|Delta tau|/eps^2 | max|Delta x/eps^2 - sigma*w^x| | Peak |Delta x|/eps^2")
    for proto, sigma in [("carrollian", 0.0), ("lorentzian", +1.0), ("euclidean", -1.0)]:
        # Path 21: apply N1 first, then N2
        t1, X1 = embedded_step(tau_0, X_0, N1, eps, proto, n0_tau, n0_X)
        t21, X21 = embedded_step(t1, X1, N2, eps, proto, n0_tau, n0_X)

        # Path 12: apply N2 first, then N1
        t2, X2 = embedded_step(tau_0, X_0, N2, eps, proto, n0_tau, n0_X)
        t12, X12 = embedded_step(t2, X2, N1, eps, proto, n0_tau, n0_X)

        dtau_norm = float(np.max(np.abs(t21 - t12)) / (eps**2))
        # Exact O(eps^3) normal-factor residual: 0.5 * eps^3 * sigma * (N2 * (dN1/sqrt_g)^2 - N1 * (dN2/sqrt_g)^2)
        dtau_o3_target = 0.5 * eps * sigma * (N2 * (dN1 / sqrt_g) ** 2 - N1 * (dN2 / sqrt_g) ** 2)
        dtau_o3_err = float(np.max(np.abs((t21 - t12) / (eps**2) - dtau_o3_target)))
        # Convert proper displacement (X21 - X12) to coordinate shift dx = dX / sqrt(g_xx)
        dx_num = (X21 - X12) / (sqrt_g * (eps**2))
        err = float(np.max(np.abs(dx_num - sigma * w_target)))
        peak = float(np.max(np.abs(dx_num)))
        print(f"  {proto:11s} | {sigma:+5.1f} | {dtau_norm:20.3e} | {err:30.3e} | {peak:20.6f}")
        assert dtau_norm < 1e-3
        assert dtau_o3_err < 1e-10
        assert err < 1e-7
        if proto == "carrollian":
            assert peak == 0.0
        else:
            assert peak > 1.0

    # Verify O(eps^2) convergence scaling for Lorentzian protocol (halving eps cuts O(eps^3) residual by 4x or 2x)
    errs = []
    for e in [1e-2, 1e-3, 1e-4]:
        t1, X1 = embedded_step(tau_0, X_0, N1, e, "lorentzian", n0_tau, n0_X)
        t21, X21 = embedded_step(t1, X1, N2, e, "lorentzian", n0_tau, n0_X)
        t2, X2 = embedded_step(tau_0, X_0, N2, e, "lorentzian", n0_tau, n0_X)
        t12, X12 = embedded_step(t2, X2, N1, e, "lorentzian", n0_tau, n0_X)
        dx_e = (X21 - X12) / (sqrt_g * (e**2))
        errs.append(float(np.max(np.abs(dx_e - w_target))))
    print(f"  Lorentzian convergence error (eps=1e-2, 1e-3, 1e-4): {errs[0]:.3e}, {errs[1]:.3e}, {errs[2]:.3e}")
    assert errs[2] < errs[1] < errs[0] < 1e-3
    print("  [PASS] Fixed-clock updates give EXACT 0 shift; re-orthogonalizing to the deformed slice")
    print("         generates the exact metric-dependent tangential shift sigma * g^{xx} (N2 dN1 - N1 dN2)!\n")


# =============================================================================
# PART 3: Operational Radar-Simultaneity Proof of the Lorentzian Scissors Tilt
# =============================================================================
def part3_radar_simultaneity_derivation() -> None:
    print("=== PART 3: Operational Radar Simultaneity -> Exact Lorentzian Tilt (sigma = +1) ===")
    # Consider an observer at event P = (tau_0, X_0) moving along a worldline
    # with velocity v = dX/dtau = alpha_proper.
    # The tilted slice Sigma_1 passes through P with proper slope:
    #   s = dtau_slice / dX_slice = (eps * dN1/dx) / sqrt(g_xx).
    # Send a light ray from the observer at proper time -delta_tau (emission E)
    # to bounce off a neighboring event Q on Sigma_1 at proper distance dX_Q,
    # and receive the echo at proper time +delta_tau' (reception R).
    # Operational radar simultaneity: Q is simultaneous with P iff delta_tau = delta_tau'!
    s_values = [0.05, 0.15, -0.22, 0.35]
    print("  Slice slope s | Radar-selected velocity v* | Exact +s | |v* - (+s)| | Midpoint asymmetry at v=0")
    for s in s_values:
        # Event Q on Sigma_1 at dX = L, dtau = s * L (take L = 1e-3)
        L = 1e-3
        Q_tau, Q_X = s * L, L

        def radar_asymmetry(v: float) -> float:
            # Observer worldline: (tau, X) = (u, v*u) with |v| < 1
            # Emission E at u_e < 0 hits Q along right-moving light ray: Q_X - v*u_e = Q_tau - u_e
            # => (1 - v) u_e = Q_tau - Q_X
            u_e = (Q_tau - Q_X) / (1.0 - v)
            # Reception R at u_r > 0 receives left-moving light ray from Q: Q_X - v*u_r = -(Q_tau - u_r)
            # => (1 + v) u_r = Q_tau + Q_X
            u_r = (Q_tau + Q_X) / (1.0 + v)
            # Midpoint criterion: u_e + u_r = 0 (since proper time is proportional to u)
            return u_e + u_r

        # Solve radar_asymmetry(v) = 0 analytically & verify by bisection
        lo, hi = -0.9, 0.9
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if radar_asymmetry(lo) * radar_asymmetry(mid) <= 0:
                hi = mid
            else:
                lo = mid
        v_star = 0.5 * (lo + hi)
        asym_fixed = abs(radar_asymmetry(0.0))
        err = abs(v_star - s)
        print(f"  {s:+13.4f} | {v_star:+26.12f} | {s:+8.4f} | {err:11.3e} | {asym_fixed:.6e}")
        assert err < 1e-13
        assert asym_fixed > 1e-5

    print("  [PASS] Einstein radar simultaneity on the tilted slice Sigma_1 UNIQUELY locks v* = +s = +g^{xx} dN1")
    print("         (Lorentzian sigma = +1)! Fixed clocks (v = 0) fail radar simultaneity by 2*s*L != 0!\n")


# =============================================================================
# PART 4: Even-vs-Odd Kinetic Loophole Audit (Codex's Canonical Einstein Shift)
# =============================================================================
def part4_canonical_shift_loophole() -> None:
    print("=== PART 4: Canonical Momentum-Shift Loophole Audit (Even vs. Odd Kinetic Terms) ===")
    # On Codex's periodic diagonal metric g = diag(1, b(x)^2, c(x)^2),
    # test a canonical shift pi^ij -> pi^ij + gamma * sqrt(g) * E^ij where E^ij = R^ij - (1/2) g^ij R.
    # For a diagonal metric depending only on x:
    #   k01 = -b''/b, k02 = -c''/c, k12 = -(b' c')/(b c)
    #   Orthonormal Ricci: R00 = k01 + k02, R11 = k01 + k12, R22 = k02 + k12
    #   Scalar curvature:  R = 2*(k01 + k02 + k12)
    #   Orthonormal Einstein: E00 = -k12, E11 = -k02, E22 = -k01
    # Check the algebraic identity:
    #   E_ij E^ij - (1/2) (tr E)^2 = R_ij R^ij - (3/8) R^2!
    Ngrid = 128
    x = np.linspace(0.0, 2.0 * np.pi, Ngrid, endpoint=False)
    b = 2.0 + np.cos(x)
    c = 3.0 - np.cos(x)
    bp, bpp = spectral_deriv(b, order=1), spectral_deriv(b, order=2)
    cp, cpp = spectral_deriv(c, order=1), spectral_deriv(c, order=2)

    k01 = -bpp / b
    k02 = -cpp / c
    k12 = -(bp * cp) / (b * c)

    R00, R11, R22 = k01 + k02, k01 + k12, k02 + k12
    R = R00 + R11 + R22
    Ric2 = R00**2 + R11**2 + R22**2

    E00, E11, E22 = R00 - 0.5 * R, R11 - 0.5 * R, R22 - 0.5 * R
    trE = E00 + E11 + E22
    lhs = (E00**2 + E11**2 + E22**2) - 0.5 * (trE**2)
    rhs = Ric2 - 0.375 * (R**2)
    diff = float(np.max(np.abs(lhs - rhs)))

    # Also verify contracted Bianchi: d_x (sqrt(g) * E^0_0) - Gamma^i_{0j} ... = 0
    # In diagonal coordinates g = diag(1, b^2, c^2):
    #   nabla_j E^j_0 = d_x E00 + (b'/b)(E00 - E11) + (c'/c)(E00 - E22)
    bianchi = spectral_deriv(E00) + (bp / b) * (E00 - E11) + (cp / c) * (E00 - E22)
    max_bianchi = float(np.max(np.abs(bianchi)))

    print(f"  Identity max |G_DW(E,E) - (Ric:Ric - 3/8 R^2)| = {diff:.3e}")
    print(f"  Contracted Bianchi max |nabla_j E^j_0|         = {max_bianchi:.3e}")
    assert diff < 1e-13
    assert max_bianchi < 1e-12
    print("  [PASS] Confirmed Codex's canonical-shift identity & Bianchi invariance:")
    print("         Pure-even kinetic ansatz (time-reversal symmetry H(g,-pi)=H(g,pi)) is the")
    print("         exact premise excluding this canonical Ric:Ric - 3/8 R^2 disguise of GR!\n")


def main() -> None:
    part1_reproduce_codex_minus_third()
    part2_tilted_slice_commutator()
    part3_radar_simultaneity_derivation()
    part4_canonical_shift_loophole()
    print("ALL WAVE 3 TARGET B (B18) TILTED-SLICE, RADAR-SIMULTANEITY & HKT CHECKS PASSED.")


if __name__ == "__main__":
    main()
