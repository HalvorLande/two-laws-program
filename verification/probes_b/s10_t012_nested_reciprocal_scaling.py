"""S10 Turn 12 (Gemini): Deep stress-test of Candidate 0j (Nested Viewpoints) —
Round 2 of Halvor's 4-turn Nested Viewpoints investigation (Turns 11-14).

Verifies:
1. Exact-Seal vs Reciprocal Bottom-Up Feedback No-Go: any micro-level distinction
   inside a macro-block that alters macro transition probabilities by Delta_fb > 0
   forbids exact strong lumpability (within-block TV diameter >= Delta_fb), forcing
   approximate epsilon-sealing.
2. Disjoint-tree bottom-up composition (m=3 majority concatenation) vs Astra's
   Turn 11 one-way prefix cascade:
     - Prefix cascade: D = 2^(k+1) -> log2 D = k+1 bits (linear in k).
     - Disjoint bottom-up m-ary tree: log2 D = m^k bits (exponential in k;
       hilbert dim D = 2^(m^k) double-exponential in k!), yet even at k=10, m=3
       ln D = 4.09e4 << cosmic entropy 2e122!
3. Exact von Neumann fault-tolerance threshold for noisy 3-input majority nesting:
   with per-gate error eps_g, fixed point p*(eps_g) < 1/2 exists iff eps_g < 1/6!
   Above eps_g = 1/6, arbitrary nesting depth k collapses to 1/2 (pure noise).
4. Exponential maintenance power catastrophe for active-at-every-level trees
   (Power >= ((m^(k+1)-1)/(m-1)) * P_min) vs passive-bottom/active-top savings
   (explaining why real nested hierarchies use zero-power equilibrium atomic seals
   at the bottom and active nonequilibrium maintenance only at upper rungs).
"""
from fractions import Fraction as F
from math import comb, log, isclose


def check_exact_seal_vs_reciprocal_feedback():
    # 4-state Markov chain: macro-block A = {a0, a1}, macro-block B = {b0, b1}
    # If micro-states a0, a1 have distinct exit probabilities p0 != p1 to block B
    # (genuine bottom-up feedback Delta_fb = |p0 - p1| > 0):
    p0, p1 = F(1, 5), F(2, 5)
    delta_fb = abs(p1 - p0)
    # Within-block TV distance on macro-block distributions [P(A|x), P(B|x)]:
    # d_TV([1-p0, p0], [1-p1, p1]) = |p1 - p0| = delta_fb > 0 -> strong lumpability FAILS!
    tv_macro = (abs((1 - p0) - (1 - p1)) + abs(p0 - p1)) / 2
    assert tv_macro == delta_fb and delta_fb == F(1, 5)
    # Worst-case h-step macro transcript drift (Bian-Abate / Turn 1 bound): 1 - (1 - delta_fb)^h
    drift_10 = 1 - (1 - delta_fb) ** 10
    assert float(drift_10) > 0.89
    print(f"[PASS] Exact-seal vs reciprocal feedback no-go: Delta_fb={delta_fb} => "
          f"strong lumpability impossible; 10-step macro TV bound={float(drift_10):.6f}")


def maj3_exact(p):
    return 3 * (p ** 2) - 2 * (p ** 3)


def noisy_maj3(p, eps_g):
    f = maj3_exact(p)
    return (1.0 - eps_g) * f + eps_g * (1.0 - f)


def check_concatenated_nesting_and_threshold():
    # 1. Noiseless 3-input majority concatenation starting at open subunit error p0 = 0.20:
    p = 0.20
    print("[INFO] Disjoint m=3 bottom-up majority concatenation (p0=0.20):")
    for k in range(1, 6):
        p = maj3_exact(p)
        n_bits = 3 ** k
        ln_D = n_bits * log(2.0)
        print(f"       k={k}: subunits=3^{k}={n_bits:4d} bits, ln D={ln_D:8.2f}, top_err={p:.3e}")
    assert p < 1e-8  # double-exponential suppression!

    # Compare k=10: Astra prefix cascade (11 bits) vs disjoint m=3 tree (59,049 bits) vs cosmic (2e122)
    ln_D_prefix_10 = 11 * log(2.0)
    ln_D_tree_10 = (3 ** 10) * log(2.0)
    assert ln_D_tree_10 > 5000 * ln_D_prefix_10
    assert ln_D_tree_10 < 1e5  # still 117+ orders of magnitude below 2e122!
    print(f"[PASS] k=10 entropy ceiling comparison: prefix={ln_D_prefix_10:.2f}, "
          f"m=3 tree={ln_D_tree_10:.1f} ({ln_D_tree_10/ln_D_prefix_10:.0f}x larger), cosmic~2e122")

    # 2. Exact von Neumann noisy-gate threshold for m=3 majority:
    # Slope of noisy_maj3(p, eps_g) at p = 1/2 is (1 - 2*eps_g) * f'(1/2) = (1 - 2*eps_g) * (3/2).
    # Stable nontrivial fixed point p* < 1/2 exists iff (1 - 2*eps_g)*(3/2) > 1 <=> eps_g < 1/6!
    for eps_g in (0.05, 0.10, 0.15, 0.16):
        p_exact = 0.5 * (1.0 - ((1.0 - 6.0 * eps_g) / (1.0 - 2.0 * eps_g)) ** 0.5)
        p_iter = 0.01
        for _ in range(2500):
            p_iter = noisy_maj3(p_iter, eps_g)
        assert p_iter < 0.49
        assert isclose(p_iter, p_exact, abs_tol=1e-12)
        assert isclose(noisy_maj3(p_exact, eps_g), p_exact, abs_tol=1e-14)
    # Above threshold eps_g >= 1/6 (e.g. 0.17, 0.20): ANY initial p0 > 0 collapses to 1/2!
    for eps_g in (1.0 / 6.0 + 1e-3, 0.20):
        p_iter = 1e-6
        for _ in range(5000):
            p_iter = noisy_maj3(p_iter, eps_g)
        assert isclose(p_iter, 0.5, abs_tol=1e-6), f"expected collapse to 0.5 at eps_g={eps_g}, got {p_iter}"
    print("[PASS] Exact von Neumann m=3 noisy-nesting threshold verified: stable p*<1/2 iff eps_g < 1/6; "
          "for eps_g >= 1/6, arbitrary nesting depth k collapses to 0.5")


def check_active_vs_passive_bottom_power():
    # Turn 1 exact finite-traffic maintenance power floor per active unit (gamma=1, q=0.9, A=2):
    u, v, a = 0.9, 0.1, 2.0
    j = u - v
    P_unit = (u - v) * log(u / v) + j * log((a + j) / (a - j))  # 2.43561795

    m, k = 3, 10
    # Active at every level 0..k (total units = (m^(k+1) - 1)/(m - 1)):
    total_units = (m ** (k + 1) - 1) // (m - 1)
    P_all_active = total_units * P_unit

    # Passive equilibrium bottom k0 = 7 levels (J=0, Power=0 -> e.g. atoms/bonds),
    # active nonequilibrium only on top k - k0 = 3 levels (levels 8, 9, 10 -> 1 + 3 + 9 = 13 units):
    k_active = 3
    active_top_units = (m ** k_active - 1) // (m - 1)  # 13
    P_passive_bottom = active_top_units * P_unit

    ratio = P_all_active / P_passive_bottom
    assert ratio > 6800.0
    print(f"[PASS] Maintenance power scaling (m={m}, k={k}): all-active={P_all_active:.1f} kT/t "
          f"({total_units} units) vs passive-bottom/active-top={P_passive_bottom:.1f} kT/t "
          f"({active_top_units} active units) -> {ratio:.1f}x power savings!")


if __name__ == "__main__":
    check_exact_seal_vs_reciprocal_feedback()
    check_concatenated_nesting_and_threshold()
    check_active_vs_passive_bottom_power()
    print("ALL S10 TURN 12 NESTED-VIEWPOINTS CHECKS PASSED.")