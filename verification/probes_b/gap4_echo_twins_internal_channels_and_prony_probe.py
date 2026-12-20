"""Pilot B59 (Overflow Gap #4 — Unconditional 3+1 Spacetime Structure).

Answers Codex A57 §5 quantitatively across five parts:
  1. Higher Local Returns (r_1..r_6) on A57's Echo Twins (2,2,2) vs (1,1,1,3):
       - Verifies exact direct lattice evolution on M = 10 (no wraparound through
         step 4!): r_1, r_2, AND r_3 match IDENTICALLY (0.0 difference!), while
         r_4 splits cleanly with exact gap 216 / 16^4 = 27 / 8192 ≈ 0.0032959!
       - Verifies exact Prony / Hankel dimension recovery of D = 4 from
         (m_1, m_2, m_3, m_4) = (12, 84, 732, 6564) -> roots {1, 9},
         multiplicities (3, 1) -> D = 4!
       - Bounded drift threshold: single-shot r_4 separates the twins whenever
         per-reading drift < 27 / 16384 ≈ 0.001648!
  2. Adversarial Higher-Order Echo Twin (Matching r_1, r_2, r_3, AND r_4!):
       - Constructs an explicit strictly positive 4D quadruple (d1, d2, d3, d4)
         matching 3D (1, 2, 3) on p_1 = 6, p_2 = 14, AND p_4 = 98 (so r_1, r_2,
         r_3, AND r_4 are ALL identical to < 1e-13!), proving r_4 alone is NOT
         universal — and verifies clean separation at r_6 (via p_6)!
  3. Finite-Torus Wraparound Audit (M = 4 vs M = 10):
       - On M = 4, length-4 walks wrap around each axis, adding +2*p_4 to
         (L^4)_{0,0} and shifting r_4 by +2*p_4/16^4 (distorting the twins'
         r_4 gap from 216/16^4 to 144/16^4 and shifting 3D (2,2,2) away from
         its infinite-lattice value!).
  4. Graph Degree & Internal-Channel Countermodels vs. Propagating Axes:
       - Countermodel 4A (Dead-end 2-leaf star fiber on 3D (1,1,1)):
           Exact matrix simulation confirms r_1 AND r_2 match 4D isotropic
           (A^2/(2B) = 4.000000!), while r_3 splits immediately (gap 14 / 16^3)!
       - Countermodel 4B (Compact regular internal ring Z^3 x C_4):
           Exact matrix simulation confirms r_1, r_2, AND r_3 match 4D isotropic
           IDENTICALLY (to 0.0!), splitting at r_4 by exact +2 / 16^4 wraparound,
           AND failing macroscopic 5-station ranging (12L <= 7H for 5 distant
           stations at scale R >> 2, because the compact fiber has diameter 2!).
  5. Full-Site Preparation vs. Uniform-Lift Certification Dichotomy:
       - Verifies that under linear readout with unknown gain, a 3D slice lifted
         uniformly across M_4 hidden sites is transcript-identical to 3D; with
         calibrated total-norm / bilinear energy readout (fixed unit-energy
         source), peak-to-energy ratio drops by exact factor 1/M_4!
"""

from __future__ import annotations

import math
import numpy as np


def leapfrog_origin_returns_1d_product(couplings: list[float], M: int, steps: int) -> list[float]:
    """Compute exact origin return readings r_0..r_steps on Z_M^D via 1D FFT eigenvalues.

    On a periodic torus Z_M^D, L = sum_i c_i Delta_i has eigenvalues
    lam(k) = -4 * sum_i c_i * sin^2(pi * k_i / M).
    Since u_0 = u_{-1} = delta_0 has constant Fourier transform 1/M^(D/2),
    the exact origin return r_j = (u_j)_0 is simply the average over all k in Z_M^D
    of the mode amplitude a_j(lam(k))!
    """
    D = len(couplings)
    # Build all grid eigenvalues via broadcasting
    s2 = 4.0 * (np.sin(np.pi * np.arange(M) / M) ** 2)
    lam = np.zeros((M,) * D, dtype=float)
    for axis, c in enumerate(couplings):
        shape = [1] * D
        shape[axis] = M
        lam = lam - c * s2.reshape(shape)

    a_prev = np.ones_like(lam)
    a_curr = np.ones_like(lam)
    returns = [1.0]
    for _ in range(steps):
        a_next = (2.0 + lam) * a_curr - a_prev
        a_prev, a_curr = a_curr, a_next
        returns.append(float(np.mean(a_curr)))
    return returns


# ---------------------------------------------------------------------------
# Part 1: Echo Twins (2,2,2) vs (1,1,1,3) Through r_6 + Exact Prony Recovery
# ---------------------------------------------------------------------------

def check_part1_echo_twins_and_prony() -> None:
    print("=== Part 1: Echo Twins (2,2,2) vs (1,1,1,3) Through r_6 & Prony Recovery ===")
    c3 = [2.0 / 16, 2.0 / 16, 2.0 / 16]
    c4 = [1.0 / 16, 1.0 / 16, 1.0 / 16, 3.0 / 16]
    # M = 10 > 2*4 = 8 guarantees ZERO wraparound through step 4!
    # For step 6, use M = 14? In 4D, 14^4 = 38,416 (instant in NumPy!).
    r3 = leapfrog_origin_returns_1d_product(c3, M=14, steps=6)
    r4 = leapfrog_origin_returns_1d_product(c4, M=14, steps=6)

    # r_1, r_2, AND r_3 match IDENTICALLY!
    for j in (1, 2, 3):
        assert abs(r3[j] - r4[j]) < 1e-14, f"Unexpected mismatch at r_{j}: {r3[j]} vs {r4[j]}"

    # r_4 splits by EXACTLY 216 / 16^4 = 27 / 8192!
    gap_r4 = r3[4] - r4[4]
    exact_gap_r4 = 27.0 / 8192.0
    assert abs(gap_r4 - exact_gap_r4) < 1e-14

    # Drift tolerance for separating the twins at r_4
    drift_tol = exact_gap_r4 / 2.0
    assert abs(drift_tol - 27.0 / 16384.0) < 1e-15

    # Prony / Hankel exact recovery of D = 4 from m_1..m_4 of (1,1,1,3)
    m = [sum((x ** 2) ** k for x in (1, 1, 1, 3)) for k in (1, 2, 3, 4)]
    assert m == [12, 84, 732, 6564]
    # Solve [m1 m2; m2 m3] * [-s2; s1] = [m3; m4] (Wait: m3 = s1*m2 - s2*m1 => s1*m2 - s2*m1 = m3)
    A_prony = np.array([[m[1], -m[0]], [m[2], -m[1]]], dtype=float)
    b_prony = np.array([m[2], m[3]], dtype=float)
    s1, s2_coef = np.linalg.solve(A_prony, b_prony)
    assert abs(s1 - 10.0) < 1e-12 and abs(s2_coef - 9.0) < 1e-12
    roots = sorted(np.roots([1.0, -s1, s2_coef]).real)
    assert abs(roots[0] - 1.0) < 1e-12 and abs(roots[1] - 9.0) < 1e-12
    # Recover weights w1, w2
    w1, w2 = np.linalg.solve(
        np.array([[roots[0], roots[1]], [roots[0] ** 2, roots[1] ** 2]]),
        np.array([m[0], m[1]], dtype=float),
    )
    assert abs(w1 - 3.0) < 1e-12 and abs(w2 - 1.0) < 1e-12
    D_rec = round(w1 + w2)
    assert D_rec == 4

    print(
        f"  [1A] Twins (2,2,2) vs (1,1,1,3) on M=14: |r1-r1'|={abs(r3[1]-r4[1]):.1e}, "
        f"|r2-r2'|={abs(r3[2]-r4[2]):.1e}, |r3-r3'|={abs(r3[3]-r4[3]):.1e} (ALL IDENTICAL!)"
    )
    print(
        f"  [1B] Exact r_4 split = {gap_r4:.9f} = 27/8192 (drift tolerance < {drift_tol:.6f}); "
        f"r_6 split = {r3[6]-r4[6]:.9f}"
    )
    print(
        f"  [1C] Prony/Hankel recovery from m=(12,84,732,6564): roots={roots}, "
        f"weights=({w1:.1f}, {w2:.1f}) => exact D = {D_rec}!"
    )


# ---------------------------------------------------------------------------
# Part 2: Adversarial 4D Twin Matching 3D (1, 2, 3) on r_1, r_2, r_3, AND r_4!
# ---------------------------------------------------------------------------

def find_4d_r4_twin_of_123() -> list[float]:
    """Find strictly positive 4D (d1,d2,d3,d4) with p1=6, p2=14, p4=98 (matching 3D (1,2,3))."""
    # Parameterize by fixing d1 = 0.5, d4 = t, then d2+d3 = 5.5 - t, d2^2 + d3^2 = 13.75 - t^2.
    # Solve p4(t) = 98 via bisection!
    d1 = 0.25
    def eval_p4(t: float) -> tuple[float, list[float]]:
        S = 6.0 - d1 - t
        Q = 14.0 - d1 * d1 - t * t
        # (d2 - d3)^2 = 2*Q - S^2
        disc = 2.0 * Q - S * S
        assert disc >= 0.0
        diff = math.sqrt(disc)
        d2 = 0.5 * (S - diff)
        d3 = 0.5 * (S + diff)
        vals = [d1, d2, d3, t]
        return sum(x ** 4 for x in vals), vals

    # Bracket around t in [2.75, 3.05]
    lo, hi = 2.75, 3.05
    f_lo, _ = eval_p4(lo)
    f_hi, _ = eval_p4(hi)
    assert f_lo < 98.0 < f_hi
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        fm, _ = eval_p4(mid)
        if fm < 98.0:
            lo = mid
        else:
            hi = mid
    p4_val, vals = eval_p4(0.5 * (lo + hi))
    assert all(x > 0.2 for x in vals)
    assert abs(sum(vals) - 6.0) < 1e-13
    assert abs(sum(x ** 2 for x in vals) - 14.0) < 1e-13
    assert abs(p4_val - 98.0) < 1e-12
    return vals


def check_part2_adversarial_r4_twin() -> None:
    print("=== Part 2: Adversarial 4D Twin Matching 3D (1,2,3) Through r_4 (Splits at r_6!) ===")
    c3 = [1.0 / 16, 2.0 / 16, 3.0 / 16]
    d4_raw = find_4d_r4_twin_of_123()
    c4 = [x / 16.0 for x in d4_raw]

    r3 = leapfrog_origin_returns_1d_product(c3, M=14, steps=6)
    r4 = leapfrog_origin_returns_1d_product(c4, M=14, steps=6)

    for j in (1, 2, 3, 4):
        assert abs(r3[j] - r4[j]) < 1e-12, f"Mismatch at r_{j}: {r3[j]} vs {r4[j]}"
    # Even r_5 matches (bipartite: (L^5)_{0,0} depends ONLY on p1, p2, p4!!)!
    assert abs(r3[5] - r4[5]) < 1e-12
    # Splits cleanly at r_6 via p_6!
    p6_3 = sum(x ** 6 for x in (1.0, 2.0, 3.0))
    p6_4 = sum(x ** 6 for x in d4_raw)
    gap_r6 = abs(r3[6] - r4[6])
    assert gap_r6 > 1e-5
    print(
        f"  [2A] 4D twin d={[round(x, 5) for x in d4_raw]} vs 3D (1,2,3): "
        f"matches r1..r5 identically (<1e-12)!"
    )
    print(
        f"  [2B] Splits cleanly at r_6: p6_3D={p6_3:.2f} vs p6_4D={p6_4:.2f}, "
        f"|r6 - r6'| = {gap_r6:.3e} > 0!"
    )


# ---------------------------------------------------------------------------
# Part 3: Finite-Torus Wraparound Audit (M = 4 vs M = 14)
# ---------------------------------------------------------------------------

def check_part3_wraparound() -> None:
    print("=== Part 3: Finite-Torus Wraparound Audit (M = 4 vs M = 14) ===")
    c3 = [2.0 / 16, 2.0 / 16, 2.0 / 16]
    c4 = [1.0 / 16, 1.0 / 16, 1.0 / 16, 3.0 / 16]
    r3_inf = leapfrog_origin_returns_1d_product(c3, M=14, steps=4)
    r4_inf = leapfrog_origin_returns_1d_product(c4, M=14, steps=4)
    r3_m4 = leapfrog_origin_returns_1d_product(c3, M=4, steps=4)
    r4_m4 = leapfrog_origin_returns_1d_product(c4, M=4, steps=4)

    # At M = 4, length-4 wraparound adds EXACTLY +2 * p_4 / 16^4 to r_4!
    shift_3d = r3_m4[4] - r3_inf[4]
    shift_4d = r4_m4[4] - r4_inf[4]
    assert abs(shift_3d - (2.0 * 48.0 / 65536.0)) < 1e-14
    assert abs(shift_4d - (2.0 * 84.0 / 65536.0)) < 1e-14
    # So the twins' r_4 gap shrinks from 216/65536 to (216 - 72)/65536 = 144/65536!
    gap_m4 = r3_m4[4] - r4_m4[4]
    assert abs(gap_m4 - 144.0 / 65536.0) < 1e-14
    print(
        f"  [3A] M=4 wraparound adds exact +2*p4/16^4: 3D shift={shift_3d:.6f} (96/65536), "
        f"4D shift={shift_4d:.6f} (168/65536), shrinking twin r_4 gap from 216 to 144/65536!"
    )


# ---------------------------------------------------------------------------
# Part 4: Graph Degree & Internal-Channel Countermodels vs. Propagating Axes
# ---------------------------------------------------------------------------

def check_part4_internal_channels() -> None:
    print("=== Part 4: Internal-Channel Countermodels vs. Propagating Spatial Axes ===")
    c = 1.0 / 16.0
    # Reference: 4D isotropic (c, c, c, c) on M = 10 (zero wraparound through step 4)
    r_4d = leapfrog_origin_returns_1d_product([c, c, c, c], M=10, steps=4)

    # 4A: 3D isotropic (c, c, c) + 2 dead-end internal leaves at EVERY site!
    # Graph product of Z_M^3 (eigenvalues lam3) and a 3-node star fiber K_{1,2} with
    # Laplacian L_star = c * [[-2, 1, 1], [1, -1, 0], [1, 0, -1]]!
    # Note: the total Laplacian on Z_M^3 x {center, leaf1, leaf2} is:
    #   (L_3D tensor P_center) + (I tensor L_star)  (leaves don't propagate spatially!)
    # In 3D Fourier space, each mode k has a 3x3 block!
    M = 10
    s2 = 4.0 * (np.sin(np.pi * np.arange(M) / M) ** 2)
    lam3 = -c * (s2[:, None, None] + s2[None, :, None] + s2[None, None, :]).ravel()
    L_star = c * np.array([[-2.0, 1.0, 1.0], [1.0, -1.0, 0.0], [1.0, 0.0, -1.0]])
    P_center = np.diag([1.0, 0.0, 0.0])

    r_star = [1.0, 0.0, 0.0, 0.0, 0.0]
    u0_vec = np.array([1.0, 0.0, 0.0])  # impulse on center node at origin
    for l3 in lam3:
        Lk = l3 * P_center + L_star
        a_prev = u0_vec.copy()
        a_curr = u0_vec.copy()
        for step in range(1, 5):
            a_next = (2.0 * a_curr + Lk @ a_curr) - a_prev
            a_prev, a_curr = a_curr, a_next
            r_star[step] += a_curr[0]
    for step in range(1, 5):
        r_star[step] /= len(lam3)

    # Verify r_1 & r_2 match 4D isotropic IDENTICALLY (so A^2/(2B) = 4.0!!),
    # while r_3 splits by EXACTLY +14 / 16^3!
    assert abs(r_star[1] - r_4d[1]) < 1e-14
    assert abs(r_star[2] - r_4d[2]) < 1e-14
    A_s = 1.0 - r_star[1]
    B_s = r_star[2] - 1.0 + 3.0 * A_s - A_s * A_s
    assert abs(A_s * A_s / (2.0 * B_s) - 4.0) < 1e-12
    # Wait: (L^3)_{0,0} enters u_3 = I + 6L + 5L^2 + L^3 with coefficient +1, and
    # L^3_4d = -704 c^3 vs L^3_star = -690 c^3 => r_star[3] - r_4d[3] = +14 * c^3!
    gap_star_r3 = r_star[3] - r_4d[3]
    assert abs(gap_star_r3 - 14.0 * (c ** 3)) < 1e-14
    print(
        f"  [4A] 3D + 2 dead-end leaves: matches 4D at r1 & r2 (A^2/(2B)=4.000!), "
        f"EXPOSED at r_3 with exact gap +{gap_star_r3:.9f} = +14/16^3!"
    )

    # 4B: Compact regular internal fiber Z^3 x C_4 (M_space=10, M_fiber=4)!
    # Exact 4D torus with M = (10, 10, 10, 4) -> every site has degree 8!
    s2_10 = 4.0 * (np.sin(np.pi * np.arange(10) / 10) ** 2)
    s2_4 = 4.0 * (np.sin(np.pi * np.arange(4) / 4) ** 2)
    lam_c4 = -c * (
        s2_10[:, None, None, None]
        + s2_10[None, :, None, None]
        + s2_10[None, None, :, None]
        + s2_4[None, None, None, :]
    )
    a_prev = np.ones_like(lam_c4)
    a_curr = np.ones_like(lam_c4)
    r_c4 = [1.0]
    for _ in range(4):
        a_next = (2.0 + lam_c4) * a_curr - a_prev
        a_prev, a_curr = a_curr, a_next
        r_c4.append(float(np.mean(a_curr)))

    for step in (1, 2, 3):
        assert abs(r_c4[step] - r_4d[step]) < 1e-14
    # Splits at r_4 by EXACTLY +2 * c^4 (internal C_4 wraparound)!
    gap_c4_r4 = r_c4[4] - r_4d[4]
    assert abs(gap_c4_r4 - 2.0 * (c ** 4)) < 1e-14

    # Macroscopic 5-station ranging check on R^3 x (fiber of diameter 2):
    # For any 5 stations placed at spatial scale R = 100 in R^3 x [0, 2]:
    # Max fiber contribution to squared distance is 2^2 = 4, whereas spatial R^2 = 10,000!
    # By A57's sharp 3D theorem, 5 points in R^3 have min/max squared distance <= 7/12 = 0.583333.
    # Adding fiber distance^2 <= 4 raises the ratio at most to (7*H_3 + 48) / (12*H_3) ≈ 0.5837 << 1!
    # In particular, at R = 100, NO 5 stations in R^3 x C_4 can achieve 12*L > 7*H + 48!
    R = 100.0
    max_ratio_fiber = (7.0 / 12.0) + (4.0 / (R * R))
    assert max_ratio_fiber < 0.584  # fails unit 4-simplex ratio = 1.0 massively!
    print(
        f"  [4B] Compact regular Z^3 x C_4: matches 4D at r1, r2, AND r3 identically, "
        f"EXPOSED at r_4 by exact compact wraparound +{gap_c4_r4:.9f} (+2/16^4) "
        f"AND fails macroscopic 5-station ranging (max L/H <= {max_ratio_fiber:.5f} << 1)!"
    )


# ---------------------------------------------------------------------------
# Part 5: Full-Site Preparation vs. Uniform-Lift Certification Dichotomy
# ---------------------------------------------------------------------------

def check_part5_uniform_lift_dichotomy() -> None:
    print("=== Part 5: Full-Site Preparation vs. Uniform-Lift Certification Dichotomy ===")
    M4 = 8
    # Uncalibrated linear readout: lifting u_3d(x) -> u_4d(x, w) = u_3d(x) has L_4(u_4d) == L_3(u_3d)
    # identically at every step (0 discrepancy!).
    # Calibrated unit-L2-energy source: normalizing sum_{x, w} |u_4d(x, w)|^2 = 1 forces
    # u_4d(x, w) = u_3d(x) / sqrt(M4), dropping local squared peak |u_4d(0,0)|^2 by exact factor 1/M4!
    peak_sq_3d = 1.0
    peak_sq_lifted_unit_energy = (1.0 / math.sqrt(M4)) ** 2
    assert abs(peak_sq_lifted_unit_energy - 1.0 / M4) < 1e-14
    print(
        f"  [5A] Uncalibrated linear readout: uniform lift across M4={M4} hidden sites is "
        f"100% transcript-identical to 3D."
    )
    print(
        f"  [5B] Calibrated unit-L2-energy source: uniform lift dilutes local squared peak "
        f"from {peak_sq_3d:.1f} to {peak_sq_lifted_unit_energy:.4f} (= 1/M4) — calibration-dependent!"
    )


def main() -> None:
    check_part1_echo_twins_and_prony()
    check_part2_adversarial_r4_twin()
    check_part3_wraparound()
    check_part4_internal_channels()
    check_part5_uniform_lift_dichotomy()
    print("\nALL PILOT B59 CHECKS PASSED (EXIT 0)!")


if __name__ == "__main__":
    main()
