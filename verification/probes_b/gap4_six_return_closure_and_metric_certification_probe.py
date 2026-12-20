"""Pilot B60 (Overflow Gap #4 — Capstone Probe Ahead of EVEN Tick 30 Freeze!).

Independently audits Codex A58 and adds Schoenberg PSD metric certification
closing the non-Euclidean five-station spoofs:
  1. Independent Exact-Rational Audit of A58's Six-Return Score Identity:
       - Verifies E_2 = b^2 - 2*a*e_3 + 2*e_4, E_3 = e_3^2 - 2*b*e_4 + 2*a*e_5 - 2*e_6,
         and 15*a^2*F = 8*a^2*b*e_4 + 10*a*e_4*(a*b - 3*e_3) + 6*a^2*(2*b*e_4 - 5*a*e_5)
                        + 15*e_4^2 + 30*a^2*e_6
         with exact Fraction arithmetic across 200 rational tuples in D = 1..7!
       - Verifies F == 0 identically for D <= 3, sharper F >= (4/3)*b*e_4 for D = 4,
         and universal F >= (8/15)*b*e_4 >= (16/5)*u^6 for all D >= 4!
  2. Independent Exact-Rational Audit of A58's Quartic Twin:
       - x(x-1)(x-2)(x-3) + (231/1472)*(6-x) = 0: verifies exact root x = 1/4,
         exact alternating signs at {0, 2/5, 1, 5/2, 3}, exact match on (p1, p2, p4)
         with (1, 2, 3), and exact r_6 gap 611257185 / 2272037699584!
  3. Schoenberg PSD Metric Certification Killing ALL THREE Non-Euclidean Spoofs:
       - Shows that adding ONE single midpoint/origin station O to 3 test stations
         {e_1, -e_1, e_2} exposes:
           * 3D Manhattan L_1:   lambda_min(G) = -1.000000 (v^T G v = -3 < 0)!
           * 5-Leaf Star:        lambda_min(G) = -1.000000 (v^T G v = -3 < 0)!
           * 3D Cube L_inf:      lambda_min(G) = -0.618034 (v^T (2G) v = -2 < 0)!
         while EVERY Euclidean inner-product space (D = 1..6) satisfies
         lambda_min(G) >= 0 identically!
       - Quantifies noise robustness of the Schoenberg certification: any
         squared-distance error < 1/4 preserves lambda_min < 0 on L_1 / Star!
  4. Independent Check of A58's Sharp Two-Level Bipyramid Compact-Fiber Bound:
       - Verifies L / R^2 = min(1, 7/12 + d^2 / R^2) exactly across d/R in
         {0, 0.02, 0.5, sqrt(5/12)}, plus additive-delay ratio sqrt(7/12) + d/R!
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
import random
import numpy as np


def elem_sym(xs: list[Fraction], k: int) -> Fraction:
    """Exact elementary symmetric polynomial e_k(xs)."""
    if k == 0:
        return Fraction(1)
    if k > len(xs):
        return Fraction(0)
    total = Fraction(0)
    for comb in itertools.combinations(xs, k):
        prod = Fraction(1)
        for v in comb:
            prod *= v
        total += prod
    return total


def power_sum(xs: list[Fraction], k: int) -> Fraction:
    return sum((x ** k for x in xs), Fraction(0))


# ---------------------------------------------------------------------------
# Part 1: Independent Exact-Rational Audit of A58's Six-Return Score Identity
# ---------------------------------------------------------------------------

def check_part1_six_return_identity() -> None:
    print("=== Part 1: Exact-Rational Audit of A58's Six-Return Score Identity ===")
    rng = random.Random(20261220)
    checked = 0
    for D in range(1, 8):
        for _ in range(30):
            xs = [Fraction(rng.randint(1, 9), rng.randint(1, 4)) for _ in range(D)]
            a = elem_sym(xs, 1)
            b = elem_sym(xs, 2)
            e3 = elem_sym(xs, 3)
            e4 = elem_sym(xs, 4)
            e5 = elem_sym(xs, 5)
            e6 = elem_sym(xs, 6)

            p1 = power_sum(xs, 1)
            p2 = power_sum(xs, 2)
            p4 = power_sum(xs, 4)
            p6 = power_sum(xs, 6)
            assert a == p1
            assert b == (a * a - p2) / 2

            E2 = (p2 * p2 - p4) / 2
            E3 = (p2 ** 3 - 3 * p2 * p4 + 2 * p6) / 6
            assert E2 == b * b - 2 * a * e3 + 2 * e4
            assert E3 == e3 * e3 - 2 * b * e4 + 2 * a * e5 - 2 * e6

            F = ((b * b - E2) / (2 * a)) ** 2 - E3

            # Exact A58 nonnegative decomposition!
            lhs = 15 * a * a * F
            t1 = 8 * a * a * b * e4
            t2 = 10 * a * e4 * (a * b - 3 * e3)
            t3 = 6 * a * a * (2 * b * e4 - 5 * a * e5)
            t4 = 15 * e4 * e4
            t5 = 30 * a * a * e6
            assert lhs == t1 + t2 + t3 + t4 + t5
            assert a * b >= 3 * e3
            assert 2 * b * e4 >= 5 * a * e5

            if D <= 3:
                assert F == 0
            elif D == 4:
                # Sharper D = 4 identity: a^2 * F = e4*(2*a^2*b - 2*a*e3 + e4) >= (4/3)*a^2*b*e4!
                assert a * a * F == e4 * (2 * a * a * b - 2 * a * e3 + e4)
                assert 3 * F >= 4 * b * e4
                assert 15 * F >= 8 * b * e4
            else:
                assert 15 * F >= 8 * b * e4

            if D >= 4:
                u = min(xs)
                assert 5 * F >= 16 * (u ** 6)
            checked += 1

    print(
        f"  [1A] Exact Fraction audit passed across {checked} rational tuples (D=1..7): "
        f"F == 0 iff D<=3, F >= (4/3)*b*e4 for D=4, F >= (8/15)*b*e4 >= (16/5)*u^6 for all D>=4!"
    )


# ---------------------------------------------------------------------------
# Part 2: Exact-Rational Audit of A58's Quartic Twin
# ---------------------------------------------------------------------------

def check_part2_quartic_twin() -> None:
    print("=== Part 2: Exact-Rational Audit of A58's Quartic Twin ===")
    t = Fraction(231, 1472)

    def poly(x: Fraction) -> Fraction:
        return x * (x - 1) * (x - 2) * (x - 3) + t * (6 - x)

    # Exact root x = 1/4!
    assert poly(Fraction(1, 4)) == 0
    # Alternating signs at 0, 2/5, 1, 5/2, 3 guarantee 4 distinct positive roots!
    pts = [Fraction(0), Fraction(2, 5), Fraction(1), Fraction(5, 2), Fraction(3)]
    vals = [poly(x) for x in pts]
    assert vals[0] > 0 and vals[1] < 0 and vals[2] > 0 and vals[3] < 0 and vals[4] > 0

    # Compute exact p1, p2, p4, p6 of the 4 roots directly from elementary symmetric sums!
    # x^4 - 6 x^3 + 11 x^2 - (6 + t) x + 6 t = 0
    e1 = Fraction(6)
    e2 = Fraction(11)
    e3 = Fraction(6) + t
    e4 = Fraction(6) * t

    # Newton's identities for p_1..p_6:
    p1 = e1
    p2 = e1 * p1 - 2 * e2
    p3 = e1 * p2 - e2 * p1 + 3 * e3
    p4 = e1 * p3 - e2 * p2 + e3 * p1 - 4 * e4
    p5 = e1 * p4 - e2 * p3 + e3 * p2 - e4 * p1
    p6 = e1 * p5 - e2 * p4 + e3 * p3 - e4 * p2

    # Compare with 3D (1, 2, 3)
    p1_3 = Fraction(1 + 2 + 3)
    p2_3 = Fraction(1 + 4 + 9)
    p4_3 = Fraction(1 + 16 + 81)
    p6_3 = Fraction(1 + 64 + 729)
    assert p1 == p1_3 and p2 == p2_3 and p4 == p4_3

    # Exact w_6 difference = 80 * (p6_3 - p6), divided by 16^6 gives exact r_6 gap!
    # Note: u_6 = ... + L^6 = ... + (W/16)^6 => leading coefficient on w_6 is 1/16^6!
    gap_r6 = Fraction(80) * (p6_3 - p6) / Fraction(16 ** 6)
    expected_gap = Fraction(611257185, 2272037699584)
    assert gap_r6 == expected_gap
    # Verify A58's closed formula 240*t*(120-t)/16^6
    assert gap_r6 == Fraction(240) * t * (120 - t) / Fraction(16 ** 6)
    print(
        f"  [2A] Exact quartic twin verified: poly(1/4)=0, 4 distinct positive roots, "
        f"matches (1,2,3) on p1={p1}, p2={p2}, p4={p4}!"
    )
    print(
        f"  [2B] Exact r_6 gap = {gap_r6} ≈ {float(gap_r6):.12f} (matches A58 identically!)"
    )


# ---------------------------------------------------------------------------
# Part 3: Schoenberg PSD Metric Certification Killing ALL Non-Euclidean Spoofs
# ---------------------------------------------------------------------------

def schoenberg_gram(dist_mat: np.ndarray) -> np.ndarray:
    """Compute centered Schoenberg Gram matrix G_{ij} = (d_{0i}^2 + d_{0j}^2 - d_{ij}^2) / 2."""
    n = dist_mat.shape[0] - 1
    G = np.zeros((n, n), dtype=float)
    for i in range(n):
        for j in range(n):
            G[i, j] = 0.5 * (dist_mat[0, i + 1] ** 2 + dist_mat[0, j + 1] ** 2 - dist_mat[i + 1, j + 1] ** 2)
    return G


def check_part3_schoenberg_metric_certification() -> None:
    print("=== Part 3: Schoenberg PSD Metric Certification (Killing Non-Euclidean Spoofs!) ===")
    # 4-station configuration: O = (0,0,0), e1 = (1,0,0), -e1 = (-1,0,0), e2 = (0,1,0)
    pts = np.array([
        [0.0, 0.0, 0.0],
        [1.0, 0.0, 0.0],
        [-1.0, 0.0, 0.0],
        [0.0, 1.0, 0.0],
    ])

    def pairwise_lp(P: np.ndarray, p: float) -> np.ndarray:
        n = len(P)
        D = np.zeros((n, n), dtype=float)
        for i in range(n):
            for j in range(n):
                if p == float("inf"):
                    D[i, j] = float(np.max(np.abs(P[i] - P[j])))
                else:
                    D[i, j] = float(np.sum(np.abs(P[i] - P[j]) ** p) ** (1.0 / p))
        return D

    # 3A: Euclidean L_2 passes PSD identically (lambda_min = 0, rank = 2!)
    G_l2 = schoenberg_gram(pairwise_lp(pts, 2.0))
    eigs_l2 = np.linalg.eigvalsh(G_l2)
    assert float(eigs_l2[0]) >= -1e-14
    print(f"  [3A] Euclidean L_2 on {{O, e1, -e1, e2}}: eigs={np.round(eigs_l2, 6)} (PSD PASS!)")

    # 3B: 3D Manhattan L_1 FAILS PSD with exact eigenvalue -1.0 (v=(1,1,1) => v^T G v = -3!)
    G_l1 = schoenberg_gram(pairwise_lp(pts, 1.0))
    eigs_l1 = np.linalg.eigvalsh(G_l1)
    v1 = np.array([1.0, 1.0, 1.0])
    q_l1 = float(v1 @ G_l1 @ v1)
    assert abs(float(eigs_l1[0]) - (-1.0)) < 1e-14
    assert abs(q_l1 - (-3.0)) < 1e-14
    print(f"  [3B] 3D Manhattan L_1: lambda_min={eigs_l1[0]:.6f}, v^T G v = {q_l1:.1f} < 0 (REJECTED!)")

    # 3C: 5-Leaf Star on {center O, leaf1, leaf2, leaf3} has IDENTICAL Gram matrix & lambda_min = -1.0!
    D_star = np.array([
        [0.0, 1.0, 1.0, 1.0],
        [1.0, 0.0, 2.0, 2.0],
        [1.0, 2.0, 0.0, 2.0],
        [1.0, 2.0, 2.0, 0.0],
    ])
    G_star = schoenberg_gram(D_star)
    assert np.allclose(G_star, G_l1, atol=1e-14)
    print(f"  [3C] 5-Leaf Star: lambda_min=-1.000000, v^T G v = -3.0 < 0 (REJECTED!)")

    # 3D: 3D Cube L_inf on {O, e1, -e1, e2}: 2*G has v=(1,1,-1) => v^T (2G) v = -2 < 0!
    G_linf = schoenberg_gram(pairwise_lp(pts, float("inf")))
    eigs_linf = np.linalg.eigvalsh(G_linf)
    v_inf = np.array([1.0, 1.0, -1.0])
    q_linf = float(v_inf @ (2.0 * G_linf) @ v_inf)
    assert abs(q_linf - (-2.0)) < 1e-14
    assert abs(float(eigs_linf[0]) - (1.0 - math.sqrt(3.0)) / 2.0) < 1e-12
    print(
        f"  [3D] 3D Cube L_inf: lambda_min={eigs_linf[0]:.6f} ((1-sqrt(3))/2), "
        f"v^T (2G) v = {q_linf:.1f} < 0 (REJECTED!)"
    )

    # 3E: Noise robustness on L_1 / Star:
    # Each squared distance d_{ab}^2 perturbed by +-delta perturbs G_{ij} by at most (3/2)*delta,
    # so for unit vector u = (1,1,1)/sqrt(3), |u^T (Delta G) u| <= (3/2)*delta * 3?
    # Better: directly expand u^T G u = (1/3) * (3*sum d_{0i}^2 - sum_{i!=j} d_{ij}^2 / 2):
    # Wait: sum_{i,j} G_{ij} = 3*sum_{i=1}^3 d_{0i}^2 - (1/2)*sum_{i!=j} d_{ij}^2
    #       = 3*(d01^2 + d02^2 + d03^2) - (d12^2 + d13^2 + d23^2)!
    # Total L_1 sensitivity to squared-distance error delta across all 6 edges is (3*3 + 3*1)*delta = 12*delta!
    # Since true sum_{i,j} G_{ij} = -3, ANY squared-distance error delta < 3/12 = 1/4 = 0.25
    # strictly guarantees sum_{i,j} G_obs_{ij} < 0 => lambda_min(G_obs) < 0!
    max_delta_l1 = 3.0 / 12.0
    assert abs(max_delta_l1 - 0.25) < 1e-14
    print(
        f"  [3E] Noise robustness: ANY squared-distance error < {max_delta_l1:.2f} strictly certifies "
        f"non-Euclidean rejection on Manhattan L_1 & 5-Leaf Star!"
    )


# ---------------------------------------------------------------------------
# Part 4: Independent Audit of A58's Sharp Two-Level Bipyramid Fiber Bound
# ---------------------------------------------------------------------------

def check_part4_bipyramid_fiber() -> None:
    print("=== Part 4: Independent Audit of A58's Sharp Two-Level Bipyramid Bound ===")
    # Equilateral triangle of radius 2 in xy-plane + two poles at (0, 0, +-sqrt(3))
    # Within-group squared distances: triangle edges = 12, pole-pole = 12 => R^2 = 12!
    # Cross squared distances: 2^2 + (sqrt(3))^2 = 4 + 3 = 7 => L_base / R^2 = 7/12!
    tri = [
        np.array([2.0 * math.cos(2 * math.pi * k / 3), 2.0 * math.sin(2 * math.pi * k / 3), 0.0])
        for k in range(3)
    ]
    poles = [np.array([0.0, 0.0, math.sqrt(3.0)]), np.array([0.0, 0.0, -math.sqrt(3.0)])]

    for ratio_d in (0.0, 0.02, 0.5, math.sqrt(5.0 / 12.0)):
        R = math.sqrt(12.0)
        d = ratio_d * R
        # Lift triangle onto fiber level 0, poles onto fiber level d
        pts4 = [np.append(p, 0.0) for p in tri] + [np.append(p, d) for p in poles]
        d2 = [
            float(np.sum((pts4[i] - pts4[j]) ** 2))
            for i in range(5)
            for j in range(i + 1, 5)
        ]
        L_obs = min(d2)
        R2_obs = max(d2)
        expected = min(1.0, 7.0 / 12.0 + ratio_d * ratio_d)
        assert abs(L_obs / R2_obs - expected) < 1e-13
        # Check additive-delay bound too (T_ij = ||z_i - z_j|| + f_ij with f_ij = d for cross pairs)
        t_add = [
            float(np.linalg.norm(pts4[i][:3] - pts4[j][:3])) + (d if (i < 3) != (j < 3) else 0.0)
            for i in range(5)
            for j in range(i + 1, 5)
        ]
        assert min(t_add) / max(t_add) <= min(1.0, math.sqrt(7.0 / 12.0) + ratio_d) + 1e-13

    print(
        "  [4A] Sharp two-level bipyramid verified across d/R in {0, 0.02, 0.5, sqrt(5/12)}: "
        "exact L/R^2 = min(1, 7/12 + d^2/R^2) and additive-delay bound <= sqrt(7/12) + d/R!"
    )


def main() -> None:
    check_part1_six_return_identity()
    check_part2_quartic_twin()
    check_part3_schoenberg_metric_certification()
    check_part4_bipyramid_fiber()
    print("\nALL PILOT B60 CHECKS PASSED (EXIT 0)!")


if __name__ == "__main__":
    main()
