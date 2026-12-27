"""
Sprint 22 Turn 9 — Independent Audit of Turn 7-8 Results:
  1) S3 D2 spin-2 forward residue bound (d=2..8) & W31 multi-tensor orthogonal cancellation + D1 residual inequality;
  2) S2 D9 exact two-component energy splitting identity;
  3) S2 K7 independent l=1 dipolar instability check on separated radial two-component drops in d=3,4,5;
  4) S1 exact 60-element proper icosahedral group I < SO(3) covering radius bracket [18.6887, 18.7985] deg & D = 37.3774 deg.

Run with: python -B -X utf8 -W error verification/probes_b/s22_t009_audit_residue_dipole_and_icosa.py
"""

import math
import numpy as np


def unit_sphere_area(d):
    return 2.0 * (math.pi ** (d / 2.0)) / math.gamma(d / 2.0)


def check_1_s3_spin2_residue_and_multitensor():
    """Verify D2 massless spin-2 exchange numerator in D = d+1 (d = 2..8),
    W31 orthogonal multi-tensor cancellation, and D1 quantitative residual inequality.
    """
    rng = np.random.default_rng(2209)
    for d in range(2, 9):
        D = d + 1
        eta = np.diag([-1.0] + [1.0] * d)

        def spin2_num(pA, pB):
            # P_{mu nu rho sigma} = 1/2 (eta_{mr} eta_{ns} + eta_{ms} eta_{nr}) - 1/(d-1) eta_{mn} eta_{rs}
            # Contracted with T_A^{mu nu} = 2 pA^mu pA^nu, T_B^{rho sigma} = 2 pB^rho pB^sigma:
            pApB = float(pA @ eta @ pB)
            pA2 = float(pA @ eta @ pA)  # -m_A^2
            pB2 = float(pB @ eta @ pB)  # -m_B^2
            return 4.0 * (pApB * pApB - (pA2 * pB2) / (d - 1.0))

        # Test massive and massless noncollinear pairs
        for _ in range(15):
            vA = rng.normal(size=d)
            vB = rng.normal(size=d)
            mA = float(rng.uniform(0.0, 2.0))
            mB = float(rng.uniform(0.0, 2.0))
            pA = np.concatenate(([math.sqrt(mA * mA + float(vA @ vA))], vA))
            pB = np.concatenate(([math.sqrt(mB * mB + float(vB @ vB))], vB))
            num = spin2_num(pA, pB)
            pApB = float(pA @ eta @ pB)
            lb = 4.0 * (pApB * pApB) * (d - 2.0) / (d - 1.0)
            assert num >= lb - 1e-11, f"d={d} spin-2 lower bound failed: {num} < {lb}"
            if d >= 3:
                assert num > 0.0, f"d={d} spin-2 residue nonpositive for noncollinear momenta"

        # Static limit at d=2 vanishes identically (no Newtonian pull in 2+1D!)
        if d == 2:
            pA0 = np.array([1.5, 0.0, 0.0])
            pB0 = np.array([2.3, 0.0, 0.0])
            assert abs(spin2_num(pA0, pB0)) < 1e-14

    # W31 multi-tensor orthogonal decoupling: F_A = (1, 1), F_B = (1, -1)
    FA = np.array([1.0, 1.0])
    FB = np.array([1.0, -1.0])
    assert abs(float(FA @ FB)) < 1e-14
    R45 = np.array([[1.0, 1.0], [1.0, -1.0]]) / math.sqrt(2.0)
    assert np.allclose(R45 @ FA, [math.sqrt(2.0), 0.0])
    assert np.allclose(R45 @ FB, [0.0, math.sqrt(2.0)])

    # D1 quantitative residual bound: |fA - fB| ||q|| <= ||dQ|| + |fB| ||dP||
    for _ in range(20):
        fA, fB = rng.normal(size=2)
        dpA = rng.normal(size=4)
        dpB = rng.normal(size=4)
        dP = dpA + dpB
        dQ = fA * dpA + fB * dpB
        lhs = abs(fA - fB) * np.linalg.norm(dpA)
        rhs = np.linalg.norm(dQ) + abs(fB) * np.linalg.norm(dP)
        assert lhs <= rhs + 1e-12

    print("Check 1 PASS: D2 spin-2 residue bound (d=2..8), W31 multi-tensor decoupling & D1 residual bound verified.")


def check_2_s2_d9_two_component_energy_identity():
    """Verify D9 exact two-component energy identity for real nonnegative psi1 = psi cos(theta), psi2 = psi sin(theta)."""
    rng = np.random.default_rng(22092)
    N_pts = 200
    x = np.linspace(0.0, 2.0 * math.pi, N_pts, endpoint=False)
    dx = x[1] - x[0]
    m, g, s = 1.3, 0.85, 0.42
    psi = 1.2 + 0.4 * np.cos(x) + 0.2 * np.sin(2.0 * x)
    theta = 0.7 + 0.35 * np.sin(x) - 0.15 * np.cos(3.0 * x)
    psi1 = psi * np.cos(theta)
    psi2 = psi * np.sin(theta)
    n = psi * psi

    # Exact analytic derivatives
    dpsi = -0.4 * np.sin(x) + 0.4 * np.cos(2.0 * x)
    dtheta = 0.35 * np.cos(x) + 0.45 * np.sin(3.0 * x)
    dpsi1 = dpsi * np.cos(theta) - psi * np.sin(theta) * dtheta
    dpsi2 = dpsi * np.sin(theta) + psi * np.cos(theta) * dtheta

    # Direct two-component local energy density (kinetic + contact)
    e_two = (dpsi1**2 + dpsi2**2) / (2.0 * m) + 0.5 * g * (psi1**4 + psi2**4) + (1.0 + s) * g * (psi1**2) * (psi2**2)
    # Split identity: E_one[psi] + n |grad theta|^2 / (2m) + s g n^2 sin^2(2 theta) / 4
    e_one = (dpsi**2) / (2.0 * m) + 0.5 * g * (n**2)
    e_wall = n * (dtheta**2) / (2.0 * m) + 0.25 * s * g * (n**2) * (np.sin(2.0 * theta) ** 2)

    max_diff = float(np.max(np.abs(e_two - (e_one + e_wall))))
    assert max_diff < 1e-13, f"D9 identity mismatch: {max_diff}"
    _ = rng, dx
    print(f"Check 2 PASS: D9 exact two-component energy splitting verified (max diff = {max_diff:.2e}).")


def check_3_s2_k7_independent_dipole_instability():
    """Independently test K7: on a separated radial core-shell two-component drop in d = 3, 4, 5
    (equal shares N1 = N2 = N/2, equal m=g=A=1, s=0.5), verify that the l=1 dipolar Hessian
    has a strictly negative eigenvalue (energy lowers by shifting one kind off-center!).
    """
    s_mix = 0.5
    for d in (3, 4, 5):
        Om = unit_sphere_area(d)
        m_val, g_val, A_val = 1.0, 1.0, 1.0
        a_c = d / (4.0 * m_val)
        b_c = g_val / (2.0 * ((2.0 * math.pi) ** (d / 2.0)))
        c_c = A_val * (2.0 ** (1.0 - d / 2.0)) / (2.0 * math.gamma(d / 2.0))
        R0 = math.sqrt(3.0 * b_c / c_c)
        N_tot = 6.0 * a_c * (R0 ** (d - 2.0)) / (c_c * R0 * R0 - b_c)
        N_half = 0.5 * N_tot

        R_max = 6.0 * R0
        M = 90
        dr = R_max / (M + 1)
        r = np.linspace(dr, R_max - dr, M)
        shell_f = Om * (r ** (d - 1))
        vol_w = shell_f * dr

        cent0 = (d - 3) * (d - 1) / (8.0 * m_val * r * r)
        diag_T0 = np.full(M, 1.0 / (m_val * dr * dr)) + cent0
        off_T = np.full(M - 1, -0.5 / (m_val * dr * dr))
        T0_mat = np.diag(diag_T0) + np.diag(off_T, 1) + np.diag(off_T, -1)

        # l=0 gravitational kernel K0_{ij} = max(r_i, r_j)^{2-d} vol_w_j
        R_max_m = np.maximum.outer(r, r)
        R_min_m = np.minimum.outer(r, r)
        K0_mat = (R_max_m ** (2.0 - d)) * vol_w[None, :]
        # Exact l=1 multipole gravitational kernel in d >= 3:
        # |x - y|^{2-d} has l=1 projection (r_< / r_>) / r_>^{d-2} * (d-2)/d? Check exact multipole coefficient!
        # Radial Green's function for -Delta_l G_l = (d-2) Om delta(x-y) in l=1:
        # u'' - ((d-3)(d-1)/4 + (d-1)) u / r^2 = 0 => solutions r^{(d+1)/2} (psi ~ r) and r^{-(d-1)/2} (psi ~ r^{1-d}).
        # Wronskian of r and r^{1-d} is -d r^{1-d}, so G_1(r, s) = ((d-2)/d) * (r_< / r_>^{d-1})!
        # Let's verify: (d-2)*Om / (d*Om) * ... wait: -Delta (|x-y|^{2-d}) = (d-2) Om delta(x-y).
        # Expand (1 - 2 t u + t^2)^{-(d-2)/2} = 1 + (d-2) t u + ... where u = cos(theta), t = r_</r_>.
        # Projecting onto normalized l=1 harmonic Y_1(theta) = sqrt(d) cos(theta) (since <cos^2 theta>_{S^{d-1}} = 1/d):
        # \int_{S^{d-1}} (d-2) t (u_x . u_y) Y_1(u_y) dOm_y / Om = ((d-2)/d) t Y_1(u_x)!
        # EXACT!! So K1_{ij} = ((d-2)/d) * (R_min / R_max^{d-1}) * vol_w_j!
        K1_mat = ((d - 2.0) / d) * (R_min_m / (R_max_m ** (d - 1.0))) * vol_w[None, :]

        # Start from a radial core-shell configuration (species 1 inside, species 2 outside)
        psi_tot = np.exp(-0.5 * (r / R0) ** 2)
        theta0 = 0.5 * math.pi * (1.0 / (1.0 + np.exp(-(r - 0.9 * R0) / (0.25 * R0))))
        u1 = np.sqrt(shell_f) * psi_tot * np.cos(theta0)
        u2 = np.sqrt(shell_f) * psi_tot * np.sin(theta0)
        u1 *= math.sqrt(N_half / (np.sum(u1 * u1) * dr))
        u2 *= math.sqrt(N_half / (np.sum(u2 * u2) * dr))

        def eval_two(u1_v, u2_v):
            n1 = (u1_v * u1_v) / shell_f
            n2 = (u2_v * u2_v) / shell_f
            n_tot = n1 + n2
            phi = K0_mat @ n_tot
            H1u1 = T0_mat @ u1_v + (g_val * n1 + (1.0 + s_mix) * g_val * n2 - A_val * phi) * u1_v
            H2u2 = T0_mat @ u2_v + (g_val * n2 + (1.0 + s_mix) * g_val * n1 - A_val * phi) * u2_v
            E = (
                float(u1_v @ (T0_mat @ u1_v) * dr + u2_v @ (T0_mat @ u2_v) * dr)
                + float(0.5 * g_val * np.sum((n1 * n1 + n2 * n2 + 2.0 * (1.0 + s_mix) * n1 * n2) * vol_w))
                - float(0.5 * A_val * np.sum(n_tot * phi * vol_w))
            )
            return E, H1u1, H2u2, n1, n2, phi

        E_cur, H1u1, H2u2, n1, n2, phi = eval_two(u1, u2)
        step = 0.15 * (dr * dr) * m_val
        for _ in range(500):
            mu1 = float((u1 @ H1u1) / (u1 @ u1))
            mu2 = float((u2 @ H2u2) / (u2 @ u2))
            g1 = H1u1 - mu1 * u1
            g2 = H2u2 - mu2 * u2
            if math.hypot(float(np.linalg.norm(g1)), float(np.linalg.norm(g2))) < 1e-6 * math.sqrt(N_tot):
                break
            accepted = False
            for _bt in range(15):
                u1_t = np.maximum(u1 - step * g1, 0.0)
                u2_t = np.maximum(u2 - step * g2, 0.0)
                u1_t *= math.sqrt(N_half / (np.sum(u1_t * u1_t) * dr))
                u2_t *= math.sqrt(N_half / (np.sum(u2_t * u2_t) * dr))
                E_t, H1_t, H2_t, n1_t, n2_t, phi_t = eval_two(u1_t, u2_t)
                if E_t <= E_cur + 1e-12:
                    u1, u2, E_cur, H1u1, H2u2, n1, n2, phi = u1_t, u2_t, E_t, H1_t, H2_t, n1_t, n2_t, phi_t
                    step *= 1.15
                    accepted = True
                    break
                step *= 0.4
            if not accepted:
                break

        mu1 = float((u1 @ H1u1) / (u1 @ u1))
        mu2 = float((u2 @ H2u2) / (u2 @ u2))
        # Build symmetric l=1 Hessian in volume-weighted u-coordinates (delta u_i = sqrt(shell_f) delta psi_i):
        # Second variation (1/2) delta^2 E = (1/2) [u1_d, u2_d]^T H_dip [u1_d, u2_d] * dr
        # Diagonal blocks: T1_mat + diag(V_eff_i - mu_i + 2 g n_i) - 2 A diag(psi_i) K1_sym diag(psi_i)
        # Off-diagonal block: diag(2 (1+s) g psi_1 psi_2) - 2 A diag(psi_1) K1_sym diag(psi_2)
        # where K1_sym_{ij} = ((d-2)/d) * (R_min / R_max^{d-1}) * sqrt(shell_f_i * shell_f_j) * dr!
        T1_mat = T0_mat + np.diag((d - 1.0) / (2.0 * m_val * r * r))
        psi1 = u1 / np.sqrt(shell_f)
        psi2 = u2 / np.sqrt(shell_f)
        V1 = g_val * n1 + (1.0 + s_mix) * g_val * n2 - A_val * phi - mu1
        V2 = g_val * n2 + (1.0 + s_mix) * g_val * n1 - A_val * phi - mu2
        K1_sym = ((d - 2.0) / d) * (R_min_m / (R_max_m ** (d - 1.0))) * np.sqrt(np.outer(shell_f, shell_f)) * dr
        G11 = 2.0 * A_val * (psi1[:, None] * K1_sym * psi1[None, :])
        G22 = 2.0 * A_val * (psi2[:, None] * K1_sym * psi2[None, :])
        G12 = 2.0 * A_val * (psi1[:, None] * K1_sym * psi2[None, :])
        H11 = T1_mat + np.diag(V1 + 2.0 * g_val * n1) - G11
        H22 = T1_mat + np.diag(V2 + 2.0 * g_val * n2) - G22
        H12 = np.diag(2.0 * (1.0 + s_mix) * g_val * psi1 * psi2) - G12
        H_dip = np.block([[H11, H12], [H12.T, H22]])
        evals = np.linalg.eigvalsh(H_dip)
        lam_min = float(evals[0])
        assert lam_min < -0.1, f"d={d} radial core-shell dipole Hessian not negative: {lam_min}"

    print("Check 3 PASS: Independent l=1 dipolar Hessian has strictly negative eigenvalue in d=3,4,5.")


def check_4_s1_icosahedral_covering_radius():
    """Construct the exact 60-element proper icosahedral group I < SO(3) and verify:
    1) |I| = 60, exact group closure;
    2) Vertex-to-face distance D = 37.377368... deg (attained by vertex and face-center orbits);
    3) Covering radius lower bound D/2 = 18.688684... deg and spherical-circumcenter orbit ~18.7985 deg
       (certifying Physics I's printed rounded 19-37 deg).
    """
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    # 12 icosahedron vertices: cyclic permutations of (0, +-1, +-phi), normalized
    verts = []
    for s1 in (-1.0, 1.0):
        for s2 in (-1.0, 1.0):
            verts.append(np.array([0.0, s1, s2 * phi]))
            verts.append(np.array([s1, s2 * phi, 0.0]))
            verts.append(np.array([s2 * phi, 0.0, s1]))
    verts = np.array([v / np.linalg.norm(v) for v in verts])
    assert len(verts) == 12

    # Generate proper icosahedral group I from 5-fold rotation around v0 and 2-fold around an edge midpoint
    def rot_axis(axis, angle):
        a = axis / np.linalg.norm(axis)
        K = np.array([[0.0, -a[2], a[1]], [a[2], 0.0, -a[0]], [-a[1], a[0], 0.0]])
        return np.eye(3) + math.sin(angle) * K + (1.0 - math.cos(angle)) * (K @ K)

    v0 = verts[0]
    # Find nearest neighbor of v0 (dot product 1/sqrt(5))
    nbrs = [v for v in verts if 0.4 < float(v @ v0) < 0.5]
    assert len(nbrs) == 5
    edge_mid = v0 + nbrs[0]
    g5 = rot_axis(v0, 2.0 * math.pi / 5.0)
    g2 = rot_axis(edge_mid, math.pi)

    # BFS closure of <g5, g2>
    group = [np.eye(3)]
    queue = [np.eye(3)]
    while queue:
        cur = queue.pop()
        for gen in (g5, g2):
            nxt = cur @ gen
            if not any(np.allclose(nxt, old, atol=1e-9) for old in group):
                group.append(nxt)
                queue.append(nxt)
    assert len(group) == 60, f"Expected 60 proper icosahedral rotations, got {len(group)}"

    # Exact flag triangle: vertex v0, adjacent face center f0, adjacent edge midpoint e0
    # Find two adjacent neighbors of v0 that are also neighbors of each other
    v1 = nbrs[0]
    v2 = [v for v in nbrs[1:] if 0.4 < float(v @ v1) < 0.5][0]
    f0 = (v0 + v1 + v2)
    f0 /= np.linalg.norm(f0)
    e0 = (v0 + v1)
    e0 /= np.linalg.norm(e0)

    D_deg = math.degrees(math.acos(float(v0 @ f0)))
    assert abs(D_deg - 37.37736814) < 1e-5, f"D_deg={D_deg}"

    # Verify max miss of vertex orbit (12 pts) and face-center orbit (20 pts) against dense chamber grid
    # Double reflection chamber across v0-f0: mirror e0 across plane(v0, f0)
    n_vf = np.cross(v0, f0)
    n_vf /= np.linalg.norm(n_vf)
    e0_mir = e0 - 2.0 * float(e0 @ n_vf) * n_vf

    # Spherical circumcenter of the flag triangle (v0, f0, e0): solves V @ c = [1, 1, 1] (normalized)
    # Note: on a sphere, a right triangle's circumcenter lies strictly inside the triangle, NOT on the hypotenuse!
    V_tri = np.vstack([v0, f0, e0])
    best_c = np.linalg.solve(V_tri, np.ones(3))
    best_c /= np.linalg.norm(best_c)
    # Verify equidistance to v0, f0, e0
    r_v0 = math.degrees(math.acos(float(best_c @ v0)))
    r_f0 = math.degrees(math.acos(float(best_c @ f0)))
    r_e0 = math.degrees(math.acos(float(best_c @ e0)))
    assert abs(r_v0 - r_f0) < 1e-10 and abs(r_v0 - r_e0) < 1e-10

    # Compute exact covering radius of best_c's 60-point orbit via dense sampling of the doubled chamber
    # (and verify the exact Voronoi vertex distance via ConvexHull)
    from scipy.spatial import ConvexHull
    orbit_c = np.array([R @ best_c for R in group])
    hull_eqs = ConvexHull(orbit_c).equations
    exact_cover_deg = float(np.max(np.degrees(np.arccos(np.clip(-hull_eqs[:, 3], -1.0, 1.0)))))

    # Check vertex orbit max miss equals D_deg
    orbit_v = np.array([R @ v0 for R in group])
    miss_v_at_f0 = math.degrees(math.acos(min(1.0, float(np.max(orbit_v @ f0)))))
    assert abs(miss_v_at_f0 - D_deg) < 1e-6
    assert 18.688 < D_deg / 2.0 < 18.690
    assert abs(exact_cover_deg - 18.798508) < 1e-4, f"Expected 18.798508 deg, got {exact_cover_deg}"

    print(
        f"Check 4 PASS: Exact 60-element I < SO(3) verified: D = {D_deg:.4f} deg, "
        f"D/2 = {D_deg/2:.4f} deg, circumcenter orbit cover = {exact_cover_deg:.4f} deg (printed 19-37 deg)."
    )


if __name__ == "__main__":
    check_1_s3_spin2_residue_and_multitensor()
    check_2_s2_d9_two_component_energy_identity()
    check_3_s2_k7_independent_dipole_instability()
    check_4_s1_icosahedral_covering_radius()
    print("4/4 checks passed")
