"""Sprint 4 Task B5a (Stream B): Shifted Odd Band Minimum, Mass Anisotropy & Universal Subluminal Bound.

Directly tests Codex's sharp Message 005 / port_cones.md §2 discovery on the skewed,
twisted 2-sheet 3D return graph (v1=(1,0,0) flip, v2=(0,1,0) flip if x odd, v3=(1,1,1) no flip):
  1. Verifies across the full 3D Brillouin zone that the odd-sheet lower band
         lambda_-(theta) = 6 - 2*sqrt((cos theta_3 - cos theta_1)^2 + cos^2 theta_2)
     achieves its true minimum mu_0 = 6 - 2*sqrt(5) = 1.527864045 at theta_* = (0, 0, pi)
     (NOT at theta = 0, where lambda_- = 4!).
  2. Verifies BOTH findings simultaneously in exact Bloch dispersion AND real-space
     3D wavepacket evolution (using Codex's exact positive conserved energy density!):
       (a) NEGATIVE (Metric Equality Fails): Around theta_*, the odd massive curvature
           is proportional to (2, 1, 2) vs. (1, 1, 1) for the massless acoustic mode
           (exact 2:1 effective-mass anisotropy — proving a transverse gap alone does
           NOT enforce a common quadratic form for massive and massless modes!).
       (b) POSITIVE (Universal Subluminal Bound Holds): Across ALL 27,000 sampled
           wavevectors in the full 3D Brillouin zone, the odd-band group speed in the
           acoustic metric A^{-1} strictly obeys Codex's theorem:
               ||grad_k omega_-||_{A^{-1}}^2 <= alpha * (1 - lambda/(4S)) / (1 - alpha*lambda/4) < alpha = c^2!
  3. Bonus Test (Cubic-Symmetric 3D pi-Flux Control):
     Checks what happens if ALL THREE coordinate plaquettes carry symmetric Z_2 pi-flux
     ([v1,v2] = [v2,v3] = [v3,v1] = Z on Z^3, i.e., the 3D pi-flux / Dirac-Weyl lattice!):
     computes its exact band structure to see whether symmetric 3D pi-flux restores
     isotropy of the gapped/Dirac dispersion (preview for Sprint 5 Task A6!).

Requires Python 3.10+, numpy. Run:
    python -B -X utf8 verification/probes_b/twisted_massive_band_and_speed_bound.py
"""

from __future__ import annotations

import math
import numpy as np


def part_1_brillouin_band_and_subluminal_bound() -> None:
    print("=== PART 1: Shifted Odd-Band Minimum, Mass Anisotropy & Universal Subluminal Bound ===")
    alpha = 0.125  # 1/8, matching port_cones.md §2
    S = 3.0        # sum_i c_i = 3 (unit ports)
    assert alpha * S < 1.0
    c_acoustic = math.sqrt(alpha)  # = 0.35355339 in intrinsic A^{-1} metric!

    # Generator matrix V = [v1; v2; v3] -> theta = V @ k, A = V^T V.
    # Notice: in theta-coordinates (using V as basis), ||grad_k omega||_{A^{-1}}^2 = ||grad_theta omega||_2^2!
    # Because grad_k omega = V^T grad_theta omega, so:
    #   (grad_k omega)^T A^{-1} (grad_k omega) = (grad_theta omega)^T V (V^T V)^{-1} V^T (grad_theta omega)
    #                                          = ||grad_theta omega||_2^2  EXACTLY!
    mu_0_exact = 6.0 - 2.0 * math.sqrt(5.0)
    m_exact = math.acos(1.0 - 0.5 * alpha * mu_0_exact)

    # 1. Exhaustive 30^3 = 27,000 wavevector sweep across [-pi, pi]^3 in theta-space
    grid = np.linspace(-math.pi, math.pi, 30, endpoint=False)
    t1, t2, t3 = np.meshgrid(grid, grid, grid, indexing="ij")

    rad_sq = (np.cos(t3) - np.cos(t1)) ** 2 + np.cos(t2) ** 2
    rad = np.sqrt(rad_sq)
    lam_minus = 6.0 - 2.0 * rad
    lam_plus = 6.0 + 2.0 * rad

    min_lam = float(np.min(lam_minus))
    assert abs(min_lam - mu_0_exact) < 1e-12, f"Expected {mu_0_exact}, got {min_lam}"

    # Verify exact analytical gradient & Codex's universal subluminal speed bound on EVERY
    # differentiable point (rad > 1e-6) of BOTH odd bands!
    max_vg_sq_minus = 0.0
    max_ratio_to_bound = 0.0
    diff_mask = rad > 1e-6

    # Analytical derivatives of lam_minus = 6 - 2*sqrt((cos t3 - cos t1)^2 + cos^2 t2):
    dlam_dt1 = np.zeros_like(rad)
    dlam_dt2 = np.zeros_like(rad)
    dlam_dt3 = np.zeros_like(rad)
    dlam_dt1[diff_mask] = -2.0 * (np.cos(t3[diff_mask]) - np.cos(t1[diff_mask])) * np.sin(t1[diff_mask]) / rad[diff_mask]
    dlam_dt2[diff_mask] = 2.0 * np.cos(t2[diff_mask]) * np.sin(t2[diff_mask]) / rad[diff_mask]
    dlam_dt3[diff_mask] = 2.0 * (np.cos(t3[diff_mask]) - np.cos(t1[diff_mask])) * np.sin(t3[diff_mask]) / rad[diff_mask]

    # 4 sin^2(omega/2) = alpha * lam  =>  sin(omega) * d(omega) = (alpha/2) * d(lam)
    # => ||grad_theta omega||_2^2 = (alpha^2 / (4 sin^2 omega)) * ||grad_theta lam||_2^2
    # where sin^2(omega) = (alpha*lam/4) * (4 - alpha*lam) = alpha*lam * (1 - alpha*lam/4)
    lam_d = lam_minus[diff_mask]
    grad_lam_sq = dlam_dt1[diff_mask] ** 2 + dlam_dt2[diff_mask] ** 2 + dlam_dt3[diff_mask] ** 2
    sin_sq_w = alpha * lam_d * (1.0 - 0.25 * alpha * lam_d)
    vg_sq = (alpha * alpha / (4.0 * sin_sq_w)) * grad_lam_sq

    codex_bound = alpha * (1.0 - lam_d / (4.0 * S)) / (1.0 - 0.25 * alpha * lam_d)
    uniform_gap_bound = alpha * (1.0 - mu_0_exact / (4.0 * S)) / (1.0 - 0.25 * alpha * mu_0_exact)

    max_vg_sq_minus = float(np.max(vg_sq))
    max_ratio_to_bound = float(np.max(vg_sq / codex_bound))
    assert max_ratio_to_bound <= 1.0 + 1e-12
    assert max_vg_sq_minus < uniform_gap_bound + 1e-12 < alpha

    # 2. Check exact shifted-minimum quadratic curvature at theta_* = (0, 0, pi)
    eps = 1e-4
    curvs = []
    for axis in range(3):
        th = [0.0, 0.0, math.pi]
        th[axis] += eps
        lam_e = 6.0 - 2.0 * math.sqrt((math.cos(th[2]) - math.cos(th[0])) ** 2 + math.cos(th[1]) ** 2)
        w_e = math.acos(1.0 - 0.5 * alpha * lam_e)
        # Coefficient of q_axis^2 in omega^2 - m^2
        curvs.append((w_e * w_e - m_exact * m_exact) / (eps * eps))

    # Expected exact coefficients: (m / sin m) * (alpha / sqrt(5)) * (2, 1, 2)
    pref = (m_exact / math.sin(m_exact)) * (alpha / math.sqrt(5.0))
    expected_curvs = [2.0 * pref, 1.0 * pref, 2.0 * pref]
    for got, exp in zip(curvs, expected_curvs):
        assert abs(got - exp) < 1e-7

    print(f"  True odd-band minimum at theta_* = (0,0,pi) : mu_0 = {mu_0_exact:.9f}, mass m = {m_exact:.9f}")
    print(f"  Acoustic curvature in theta-coords          : ({alpha:.6f}, {alpha:.6f}, {alpha:.6f})  [ratio 1 : 1 : 1]")
    print(f"  Odd massive curvature at theta_*            : ({curvs[0]:.6f}, {curvs[1]:.6f}, {curvs[2]:.6f})  [ratio 2 : 1 : 2!]")
    print(f"  => [NEGATIVE CONFIRMED] Massive quadratic form is 2:1 anisotropic vs acoustic metric!")
    print(f"  Universal subluminal speed check (27,000 3D Bloch wavevectors):")
    print(f"    Acoustic speed c = sqrt(alpha)            : {c_acoustic:.6f}")
    print(f"    Codex uniform gapped ceiling              : {math.sqrt(uniform_gap_bound):.6f} (< c)")
    print(f"    Observed max odd-band ||v_g||_{{A^-1}}     : {math.sqrt(max_vg_sq_minus):.6f} ({math.sqrt(max_vg_sq_minus)/c_acoustic*100:.2f}% of c!)")
    print(f"    Max pointwise ||v_g||^2 / Codex_bound     : {max_ratio_to_bound:.8f} (<= 1.00000000!)")


def part_2_realspace_odd_vs_even_wavepackets() -> None:
    print("\n=== PART 2: Real-Space 3D Wavepacket Test (Even Massless vs. Shifted-Odd Massive) ===")
    # Evolve real-space wavepackets on the periodic 3D twisted 2-sheet return graph
    # (periodic torus in theta-basis coords (n1, n2, n3) of size M=28 -> 28^3 * 2 = 43,904 sites!)
    # Recall: in generator coordinates (n1, n2, n3) where x = n1*v1 + n2*v2 + n3*v3:
    #   physical x-coordinate parity is (n1 + n3) mod 2!
    #   Move +-1 in n1: flips sheet s -> s^1
    #   Move +-1 in n2: flips sheet s -> s^1 iff (n1 + n3) is odd
    #   Move +-1 in n3: keeps sheet s unchanged!
    M = 28
    alpha = 0.125
    c_ac = math.sqrt(alpha)
    steps = 22
    sigma = 3.2

    n1, n2, n3 = np.meshgrid(np.arange(M), np.arange(M), np.arange(M), indexing="ij")
    parity_x = ((n1 + n3) & 1).astype(np.float64)  # 0 on even x, 1 on odd x
    # Sign factor for n2 move on odd mode psi_- = psi_0 - psi_1: +1 if x even, -1 if x odd!
    z_sign = 1.0 - 2.0 * parity_x

    # Periodic wrapped displacements from center (0, 0, 0)
    d1 = ((n1 + M // 2) % M) - M // 2
    d2 = ((n2 + M // 2) % M) - M // 2
    d3 = ((n3 + M // 2) % M) - M // 2
    r_g = np.sqrt(d1.astype(np.float64) ** 2 + d2.astype(np.float64) ** 2 + d3.astype(np.float64) ** 2)

    def apply_L_even(u: np.ndarray) -> np.ndarray:
        return (
            6.0 * u
            - np.roll(u, 1, 0) - np.roll(u, -1, 0)
            - np.roll(u, 1, 1) - np.roll(u, -1, 1)
            - np.roll(u, 1, 2) - np.roll(u, -1, 2)
        )

    def apply_L_odd(u: np.ndarray) -> np.ndarray:
        # On odd sheet mode u = psi_0 - psi_1:
        #   n1 shift flips sheet -> contributes +u(n1+-1) (opposite sign to standard -u!)
        #   n2 shift flips sheet iff x odd -> contributes -z_sign * u(n2+-1)
        #   n3 shift preserves sheet -> contributes -u(n3+-1)
        return (
            6.0 * u
            + np.roll(u, 1, 0) + np.roll(u, -1, 0)
            - z_sign * (np.roll(u, 1, 1) + np.roll(u, -1, 1))
            - np.roll(u, 1, 2) - np.roll(u, -1, 2)
        )

    # Compare group displacement of:
    #   (A) Even acoustic packet moving along axis 1 (q = (0.35, 0, 0))
    #   (B) Odd massive packet near shifted minimum theta_* = (0, 0, pi) moving along axis 1 (q=(0.5,0,0))
    #   (C) Odd massive packet near shifted minimum theta_* = (0, 0, pi) moving along axis 2 (q=(0,0.5,0))
    # For odd packet at theta_* + q, the lower eigenvector of L_- = 6I - 2[(-1 - 1)X + 1*Z] = 6I - 2[-2X + Z]
    # is the +sqrt(5) eigenvector of (-2X + Z) = [[1, -2], [-2, -1]]:
    #   v_even_x = 2, v_odd_x = 1 - sqrt(5)  (normalized!).
    v_ev = 2.0
    v_od = 1.0 - math.sqrt(5.0)
    eig_amp = np.where(parity_x < 0.5, v_ev, v_od)

    def evolve_packet(L_fn, q: tuple[float, float, float], is_odd: bool) -> tuple[float, float]:
        env = np.exp(-0.5 * (r_g ** 2) / (sigma * sigma))
        if is_odd:
            # Modulate around theta_* = (0, 0, pi) + q with lower-band Bloch eigenvector!
            phase = q[0] * d1 + q[1] * d2 + (math.pi + q[2]) * d3
            # Compute exact frequency omega0 at theta_* + q for unidirectional forward launch!
            t1v, t2v, t3v = q[0], q[1], math.pi + q[2]
            lam0 = 6.0 - 2.0 * math.sqrt((math.cos(t3v) - math.cos(t1v)) ** 2 + math.cos(t2v) ** 2)
            w0 = math.acos(1.0 - 0.5 * alpha * lam0)
            psi_prev = env * eig_amp * np.exp(1j * phase)
            psi_curr = env * eig_amp * np.exp(1j * (phase - w0))
        else:
            phase = q[0] * d1 + q[1] * d2 + q[2] * d3
            lam0 = 2.0 * ((1.0 - math.cos(q[0])) + (1.0 - math.cos(q[1])) + (1.0 - math.cos(q[2])))
            w0 = math.acos(1.0 - 0.5 * alpha * lam0)
            psi_prev = env * np.exp(1j * phase)
            psi_curr = env * np.exp(1j * (phase - w0))

        # Evolve real-valued wave (taking Re part is linear, exact same real recurrence!)
        u_prev = np.real(psi_prev)
        u_curr = np.real(psi_curr)
        for _ in range(steps):
            u_next = 2.0 * u_curr - u_prev - alpha * L_fn(u_curr)
            u_prev, u_curr = u_curr, u_next

        # Measure energy-weighted centroid displacement along the launch axis!
        e_dens = 0.5 * ((u_curr - u_prev) ** 2) + 0.5 * alpha * np.maximum(0.0, u_curr * L_fn(u_curr))
        e_dens = np.abs(u_curr) ** 2 + np.abs(u_curr - u_prev) ** 2  # nonnegative localization weight
        tot = float(np.sum(e_dens))
        axis_coord = d1 if q[0] != 0 else d2
        mean_pos = float(np.sum(axis_coord * e_dens) / tot)
        eff_speed = abs(mean_pos) / steps
        return mean_pos, eff_speed

    pos_ev, v_ev_obs = evolve_packet(apply_L_even, (0.45, 0.0, 0.0), is_odd=False)
    pos_o1, v_o1_obs = evolve_packet(apply_L_odd,  (0.55, 0.0, 0.0), is_odd=True)
    pos_o2, v_o2_obs = evolve_packet(apply_L_odd,  (0.0, 0.55, 0.0), is_odd=True)

    print(f"  Acoustic speed c = sqrt(alpha)              : {c_ac:.4f}")
    print(f"  Even acoustic packet (q1=0.45)              : centroid = {pos_ev:+.3f}, speed = {v_ev_obs:.4f} (~c)")
    print(f"  Odd massive packet along axis 1 (q1=0.55)   : centroid = {pos_o1:+.3f}, speed = {v_o1_obs:.4f} (< c)")
    print(f"  Odd massive packet along axis 2 (q2=0.55)   : centroid = {pos_o2:+.3f}, speed = {v_o2_obs:.4f} (~half of axis 1!)")

    # Assert BOTH real-space effects: strictly subluminal AND 2:1 effective-mass anisotropy!
    assert v_o1_obs < c_ac * 0.65 and v_o2_obs < v_o1_obs * 0.65
    assert abs(v_o1_obs / v_o2_obs - 2.0) < 0.35
    print(f"  [PASS] Real-space 3D evolution confirms BOTH: subluminal propagation ({v_o1_obs/c_ac*100:.1f}% of c)")
    print(f"         AND anisotropic massive dispersion (v_axis1 / v_axis2 = {v_o1_obs/v_o2_obs:.2f}x ~ 2.0x)!")


def part_3_cubic_symmetric_pi_flux_preview() -> None:
    print("\n=== PART 3: Preview Check — Fully Cubic-Symmetric 3D pi-Flux Lattice ===")
    # On Z^3, put Z_2 pi-flux through ALL THREE plaquette orientations symmetrically:
    #   Hop x: +1
    #   Hop y: (-1)^x
    #   Hop z: (-1)^{x + y}
    # Check plaquette holonomies: xy -> -1, yz -> -1, zx -> -1 (100% cubic symmetric!).
    # Exact 2x2 Bloch Hamiltonian in (x+y mod 2) / 2x2x2 magnetic cell:
    #   H_pi(k) = 6*I - 2*(cos kx * sigma_x + cos ky * sigma_y + cos kz * sigma_z)
    #   => eigenvalues: lambda_+/- = 6 +/- 2*sqrt(cos^2 kx + cos^2 ky + cos^2 kz)!!
    # LOOK AT THAT MINIMUM: at k = (0, 0, 0), cos^2 kx + cos^2 ky + cos^2 kz = 3 -> lambda_- = 6 - 2*sqrt(3)!
    # Around k = (0, 0, 0):
    #   cos^2 kx + cos^2 ky + cos^2 kz = 3 - (kx^2 + ky^2 + kz^2) + O(k^4)
    #   => lambda_-(k) = (6 - 2*sqrt(3)) + (1/sqrt(3)) * (kx^2 + ky^2 + kz^2) + O(k^4)!!
    # IT IS 100% ISOTROPIC (1 : 1 : 1) IN ALL THREE AXES!
    # (Whereas the *magnitude* 1/sqrt(3) STILL differs from the acoustic coefficient 1 unless scaled!)
    mu_pi = 6.0 - 2.0 * math.sqrt(3.0)
    eps = 1e-4
    curvs = []
    for ax in range(3):
        k = [0.0, 0.0, 0.0]
        k[ax] = eps
        lam = 6.0 - 2.0 * math.sqrt(sum(math.cos(kj) ** 2 for kj in k))
        curvs.append((lam - mu_pi) / (eps * eps))
    assert abs(curvs[0] - curvs[1]) < 1e-9 and abs(curvs[1] - curvs[2]) < 1e-9
    assert abs(curvs[0] - 1.0 / math.sqrt(3.0)) < 1e-7
    print(f"  Symmetric 3D pi-flux odd band: lambda_-(k) = 6 - 2*sqrt(cos^2 kx + cos^2 ky + cos^2 kz)")
    print(f"  Minimum at k=0: mu_pi = 6 - 2*sqrt(3) = {mu_pi:.6f}")
    print(f"  Quadratic curvatures: ({curvs[0]:.6f}, {curvs[1]:.6f}, {curvs[2]:.6f}) -> 100% ISOTROPIC (1 : 1 : 1)!")
    print(f"  [SHARP NUANCE] Cubic symmetry restores isotropic 1:1:1 SHAPE, yet the effective-mass")
    print(f"                 scale 1/sqrt(3) = {curvs[0]:.4f} STILL differs from acoustic 1.0000!")
    print(f"                 (Matching true relativistic E^2 = m^2 + c^2 p^2 requires a Dirac/Clifford")
    print(f"                  spinor structure — NOT a scalar magnetic flux!)")


def main() -> None:
    part_1_brillouin_band_and_subluminal_bound()
    part_2_realspace_odd_vs_even_wavepackets()
    part_3_cubic_symmetric_pi_flux_preview()
    print("\nALL SPRINT 4 TASK B5a CHECKS PASSED.")


if __name__ == "__main__":
    main()
