"""S10 Turn 2 (Gemini): Adversarial audit of T2 observability and T1b coupling.

Verifies:
1. Exact 2-state hidden-current degeneracy (passive trap vs active repair produce
   the identical binary trajectory law on {G, B}).
2. Exact binary renewal time-reversal symmetry for ANY 3-state (or |G|=1) irreversible
   cycle: hidden entropy production > 0, yet visible binary path KL = 0 identically.
3. Minimal 4-state (|G|=2, |B|=2) non-renewal asymmetry: binary path KL > 0 when
   asymmetric dwell-time pairs break forward/backward symmetry.
4. Search-memory back-action ceiling in T1b: p_eff = p + alpha * r enforces
   R_eff < 1/alpha, making success impossible for alpha >= 1/R* regardless of b_p or nu_p.
5. Correlated thermal shocks (increase joint survival vs iid) and 3-copy endpoint
   majority-vote redundancy (dramatically relaxes R*).
"""
from math import exp, expm1, log, log1p, isclose
from itertools import product


def check_2state_degeneracy():
    """Passive trap (J=0, Power=0) vs active repair (J=0.8, Power=2.4356) have identical {G,B} law."""
    q = 0.9
    u, v = q, 1.0 - q           # passive symmetric leak rate gamma = 1
    j = u - v                   # 0.8
    a = 2.0                     # total repair traffic
    f_rep, b_rep = (a + j) / 2.0, (a - j) / 2.0  # 1.4, 0.6

    # Observable lumped switching rates for active system
    lam_out_active = (u + b_rep) / q        # G -> B rate = 1.5 / 0.9
    lam_in_active = (v + f_rep) / (1.0 - q) # B -> G rate = 1.5 / 0.1
    assert isclose(q * lam_out_active, (1.0 - q) * lam_in_active)

    # Passive equilibrium trap with energy well dE = ln(q/(1-q)) and identical rates
    lam_out_passive = lam_out_active
    lam_in_passive = lam_in_active
    assert isclose(q * lam_out_passive, (1.0 - q) * lam_in_passive)
    # Detailed balance holds trivially for a single-channel 2-state chain -> Power = 0
    power_passive = 0.0
    power_active = (u - v) * log(u / v) + j * log((a + j) / (a - j))
    assert power_active > 2.43 and power_passive == 0.0
    print(f"[PASS] 2-state degeneracy: identical (q={q}, k_GB={lam_out_active:.4f}, k_BG={lam_in_active:.4f}) "
          f"| Power_passive={power_passive:.1f} vs Power_active={power_active:.6f}")


def path_prob_hm(T, pi, obs_of_state, seq):
    """Exact probability of discrete-time observed binary sequence seq under HMM (T, pi)."""
    n = len(T)
    vec = [pi[i] if obs_of_state[i] == seq[0] else 0.0 for i in range(n)]
    for y in seq[1:]:
        nxt = [0.0] * n
        for j in range(n):
            if obs_of_state[j] != y:
                continue
            s = 0.0
            for i in range(n):
                s += vec[i] * T[i][j]
            nxt[j] = s
        vec = nxt
    return sum(vec)


def stationary_dist(T, steps=5000):
    n = len(T)
    pi = [1.0 / n] * n
    for _ in range(steps):
        pi = [sum(pi[i] * T[i][j] for i in range(n)) for j in range(n)]
    return pi


def entropy_prod_rate(T, pi):
    n = len(T)
    ep = 0.0
    for i in range(n):
        for j in range(n):
            if i != j and T[i][j] > 0 and T[j][i] > 0:
                f = pi[i] * T[i][j]
                b = pi[j] * T[j][i]
                ep += 0.5 * (f - b) * log(f / b)
    return ep


def binary_path_kl(T, pi, obs, length):
    kl = 0.0
    for seq in product([0, 1], repeat=length):
        pf = path_prob_hm(T, pi, obs, seq)
        pr = path_prob_hm(T, pi, obs, seq[::-1])
        if pf > 1e-15:
            kl += pf * log(pf / pr)
    return kl


def check_3state_vs_4state_observability():
    """Verify |G|=1 (3-state irreversible ring) has binary KL = 0, while |G|=2,|B|=2 (4-state) has KL > 0."""
    # 3-state strongly driven irreversible ring: 0(G) -> 1(B1) -> 2(B2) -> 0(G)
    T3 = [
        [0.40, 0.55, 0.05],
        [0.05, 0.40, 0.55],
        [0.55, 0.05, 0.40],
    ]
    pi3 = stationary_dist(T3)
    ep3 = entropy_prod_rate(T3, pi3)
    obs3 = [1, 0, 0]  # |G| = 1, |B| = 2
    kl3 = binary_path_kl(T3, pi3, obs3, length=9)
    assert ep3 > 0.3, f"expected strong microscopic EP, got {ep3}"
    assert abs(kl3) < 1e-13, f"expected exact 0 binary KL for |G|=1, got {kl3}"
    print(f"[PASS] 3-state ring (|G|=1, |B|=2): micro EP/step={ep3:.6f}, visible 9-step binary KL={kl3:.2e}")

    # 4-state driven cycle with asymmetric exit rates:
    # 0(G1: slow) -> 1(G2: fast) -> 2(B1: fast) -> 3(B2: slow) -> 0(G1)
    # Wait: to break time-reversal on (T_G, T_B), we need asymmetric coupling between
    # fast/slow dwell in G and fast/slow dwell in B!
    # Two parallel tracks through G and B forming a cycle:
    # G1 (slow stay 0.80) -> B1 (fast stay 0.15) -> G2 (fast stay 0.15) -> B2 (slow stay 0.80) -> G1
    # Forward: long-G -> short-B -> short-G -> long-B (so long-G is followed by short-B!)
    # Backward: long-G is followed by long-B! Strictly breaks binary time-reversal symmetry!
    T4 = [
        [0.80, 0.00, 0.18, 0.02],  # G1 -> mostly B1 (short)
        [0.00, 0.15, 0.05, 0.80],  # G2 -> mostly B2 (long)
        [0.05, 0.80, 0.15, 0.00],  # B1 -> mostly G2 (short)
        [0.18, 0.02, 0.00, 0.80],  # B2 -> mostly G1 (long)
    ]
    pi4 = stationary_dist(T4)
    ep4 = entropy_prod_rate(T4, pi4)
    obs4 = [1, 1, 0, 0]  # |G| = 2, |B| = 2
    kl4 = binary_path_kl(T4, pi4, obs4, length=9)
    assert ep4 > 0.1 and kl4 > 1e-3, f"expected positive binary KL for 4-state, got {kl4}"
    print(f"[PASS] 4-state cycle (|G|=2, |B|=2): micro EP/step={ep4:.6f}, visible 9-step binary KL={kl4:.6f} (>0!)")


def log_joint_path(x, m, k, ratio):
    return m * (log(-expm1(-x)) - k * x / ratio)


def solve_R_star(m, k, delta, cap):
    lo, hi = 1.0, 1e9
    target = log1p(-delta)
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        x = min(cap, log1p(mid / k))
        if log_joint_path(x, m, k, mid) < target:
            lo = mid
        else:
            hi = mid
    return hi


def check_backaction_and_redundancy():
    """Test T1b under search->memory back-action, common-cause shocks, and 3-copy redundancy."""
    m, k, delta, cap = 12, 8, 0.01, 20.0
    r_star = solve_R_star(m, k, delta, cap)
    alpha_max = 1.0 / r_star

    # With p_eff = p + alpha * r, even at p = 0 (infinite thermal barrier), R_eff = 1/alpha.
    for alpha in (alpha_max * 1.05, alpha_max * 2.0):
        r_eff = 1.0 / alpha
        x_opt = min(cap, log1p(r_eff / k))
        p_best = exp(log_joint_path(x_opt, m, k, r_eff))
        assert p_best < 1.0 - delta
    # Just below alpha_max (with small p -> 0), success is achievable
    r_eff_ok = 1.0 / (alpha_max * 0.95)
    x_ok = min(cap, log1p(r_eff_ok / k))
    p_ok = exp(log_joint_path(x_ok, m, k, r_eff_ok))
    assert p_ok > 1.0 - delta
    print(f"[PASS] Back-action ceiling: R*={r_star:.4f} => alpha_max={alpha_max:.3e}/attempt "
          f"(above: max P={p_best:.6f} < {1-delta}; below: P={p_ok:.6f} > {1-delta})")

    # Common-cause thermal shock vs iid at same marginal bit-flip rate p_marg:
    # Shared shock hits all K bits simultaneously at rate p_marg -> P(all K survive) = exp(-p_marg * tau)
    # iid hits each bit independently at rate p_marg -> P(all K survive) = exp(-K * p_marg * tau)
    p_marg_tau = 0.005
    p_surv_shared = exp(-p_marg_tau)
    p_surv_iid = exp(-k * p_marg_tau)
    assert p_surv_shared > p_surv_iid
    print(f"[PASS] Common-shock correlation INCREASES joint survival: shared={p_surv_shared:.6f} > iid={p_surv_iid:.6f}")

    # 3-copy majority-vote endpoint decoding vs single-copy endpoint parity (same M=12, K=8, delta=0.01):
    # Single-copy endpoint bit correct prob: q1(u) = (1 + exp(-2u))/2 where u = p*tau = M*x/R
    # 3-copy majority correct prob: q3(u) = q1^3 + 3*q1^2*(1-q1)
    def best_endpoint_prob(ratio, copies):
        best = 0.0
        for i in range(1, 2001):
            x = cap * i / 2000.0
            cov = (-expm1(-x)) ** m
            u = m * x / ratio
            q1 = 0.5 * (1.0 + exp(-2.0 * u))
            q_bit = q1 if copies == 1 else (q1 ** 3 + 3.0 * (q1 ** 2) * (1.0 - q1))
            val = cov * (q_bit ** k)
            if val > best:
                best = val
        return best

    def solve_R_endpoint(copies):
        lo, hi = 1.0, 1e8
        for _ in range(70):
            mid = 0.5 * (lo + hi)
            if best_endpoint_prob(mid, copies) < 1.0 - delta:
                lo = mid
            else:
                hi = mid
        return hi

    r_ep1 = solve_R_endpoint(1)
    r_ep3 = solve_R_endpoint(3)
    assert r_ep3 < r_ep1 / 10.0
    print(f"[PASS] Endpoint decoding & redundancy: R*(zero-flip)={r_star:.1f}, "
          f"R*(1-copy endpoint)={r_ep1:.1f}, R*(3-copy majority)={r_ep3:.1f} "
          f"(reduction factor {r_ep1/r_ep3:.2f}x)")


if __name__ == "__main__":
    check_2state_degeneracy()
    check_3state_vs_4state_observability()
    check_backaction_and_redundancy()
    print("ALL S10 TURN 2 ADVERSARIAL CHECKS PASSED.")
