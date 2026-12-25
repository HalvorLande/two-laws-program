"""S10 Turn 8 (Gemini): Adversarial audit of W = HT under survival censoring,
imperfect sampling, and post-hoc outcome selection.

Verifies:
1. Survival censoring no-go (W14): Dropping the loss column from Astra's 0.15-TV
   witness leaves tilde_W with exact LP distance 0 to W = HT under positive
   survivals p = (1/15, 2/3, 1/15). Any strictly positive tilde_W is compatible
   whenever supp(W0) U supp(W4) subset supp(W2).
2. Exact survival-ratio rescue: tilde_W is compatible with min(p0, p4)/p2 >= rho
   iff rho <= rho*(tilde_W) = min_z [6*tilde_W[2,z] / (tilde_W[0,z] + tilde_W[4,z])].
   For Astra's witness, rho* = 1/5 = 0.20 (ruling out >5x excess outer mortality
   still refutes W = HT without knowing absolute survivals).
3. Untrusted-survival robust regime (B > |Y|): With B = 4 preparations through
   |Y| = 3, balanced survivor accuracy a <= 3/4 holds with ZERO knowledge of H
   and ZERO trust in survival fractions p_i.
4. Imperfect sampling robustness (d_TV(H'T, HT) <= eta_H) and post-hoc outcome
   selection bias (k-singleton union bound vs k=50 null overfitting simulation).
"""
from fractions import Fraction as F
from math import exp
import random


def apply(H, T):
    return [[sum(a * b for a, b in zip(r, c)) for c in zip(*T)] for r in H]


def tv(a, b):
    return sum(abs(x - y) for x, y in zip(a, b)) / 2


def check_censoring_rescue_and_ratio():
    H = [[F(1), F(0), F(0)], [F(1, 6), F(2, 3), F(1, 6)], [F(0), F(0), F(1)]]
    # Survivor-conditioned live rows of Astra's witness (columns: A, B)
    W_live = [
        [F(15, 16), F(1, 16)],
        [F(1, 16), F(15, 16)],
        [F(15, 16), F(1, 16)],
    ]
    # Exact survival-ratio ceiling rho*
    rho_star = min(
        6 * W_live[1][z] / (W_live[0][z] + W_live[2][z])
        for z in range(2)
        if (W_live[0][z] + W_live[2][z]) > 0
    )
    assert rho_star == F(1, 5)

    # Explicit exact nonnegative stochastic T (cols: A, B, loss) achieving EXACT W_live
    # with p0 = p4 = 1/15, p2 = 2/3 (ratio p0/p2 = 1/10 <= 1/5)
    p = [F(1, 15), F(2, 3), F(1, 15)]
    W_full = [[p[i] * W_live[i][0], p[i] * W_live[i][1], 1 - p[i]] for i in range(3)]
    T = [
        W_full[0],
        [(6 * W_full[1][c] - W_full[0][c] - W_full[2][c]) / 4 for c in range(3)],
        W_full[2],
    ]
    assert all(x >= 0 for row in T for x in row), f"Negative entry in T: {T}"
    assert all(sum(row) == 1 for row in T)
    HT = apply(H, T)
    assert HT == W_full
    # Confirm live conditional distributions match W_live identically
    for i in range(3):
        live_sum = HT[i][0] + HT[i][1]
        assert HT[i][0] / live_sum == W_live[i][0]
        assert HT[i][1] / live_sum == W_live[i][1]

    # Verify exact tightness at boundary rho = 1/5 (e.g., p2 = 2/3, p0 = p4 = 2/15 -> T1[A] = 0!)
    p_crit = [F(2, 15), F(2, 3), F(2, 15)]
    W_crit = [[p_crit[i] * W_live[i][0], p_crit[i] * W_live[i][1], 1 - p_crit[i]] for i in range(3)]
    T_crit_mid = [(6 * W_crit[1][c] - W_crit[0][c] - W_crit[2][c]) / 4 for c in range(3)]
    assert T_crit_mid[0] == 0 and all(x >= 0 for x in T_crit_mid) and sum(T_crit_mid) == 1
    # Any rho > 1/5 forces T_mid[0] < 0!
    p_fail = [F(2, 15) + F(1, 1000), F(2, 3), F(2, 15) + F(1, 1000)]
    t_mid_a = (6 * p_fail[1] * W_live[1][0] - p_fail[0] * W_live[0][0] - p_fail[2] * W_live[2][0]) / 4
    assert t_mid_a < 0

    print(f"[PASS] Survival censoring rescues Astra's 0.15-TV witness to EXACT distance 0 "
          f"(T_mid={T[1]})")
    print(f"[PASS] Exact survival-ratio ceiling rho*={rho_star} (0.20): tight at T_mid[A]=0; "
          f"any min(p0,p4)/p2 > 0.20 still refutes W=HT")


def check_untrusted_survival_alphabet_regime():
    # B = 4 parent preparations through ANY port of size |Y| = 3 with arbitrary unknown survivals p_i > 0:
    # Balanced survivor accuracy a = (1/4) sum_{i=0}^3 tilde_W[i, i] <= D(tilde_W)/4 <= |Y|/4 = 3/4.
    # Verify across 1000 random H' (4x3 stochastic), random T' (3x5 stochastic with 4 live + 1 loss),
    # and arbitrary survival conditioning.
    rng = random.Random(7)
    max_bal = 0.0
    for _ in range(1000):
        Hp = []
        for _i in range(4):
            raw = [rng.random() ** 3 + 1e-6 for _ in range(3)]
            s = sum(raw)
            Hp.append([v / s for v in raw])
        Tp = []
        for _y in range(3):
            raw = [rng.random() ** 3 + 1e-6 for _ in range(5)]  # 4 live + 1 loss
            s = sum(raw)
            Tp.append([v / s for v in raw])
        W = apply(Hp, Tp)
        bal = 0.0
        for i in range(4):
            pi = sum(W[i][:4])
            bal += (W[i][i] / pi) / 4.0
        assert bal <= 0.75 + 1e-12
        max_bal = max(max_bal, bal)
    print(f"[PASS] Zero-trust-survival regime (B=4 > |Y|=3, 1000 random H',T'): "
          f"max balanced survivor acc={max_bal:.6f} <= 3/4=0.750000")


def check_imperfect_sampling_and_posthoc():
    # 1. TV contraction for imperfect sampling: d_TV(H'T, HT) <= max_i d_TV(H'_i, H_i)
    H = [[1.0, 0.0, 0.0], [1/6, 2/3, 1/6], [0.0, 0.0, 1.0]]
    rng = random.Random(99)
    max_ratio = 0.0
    for _ in range(1000):
        Hp = []
        for i in range(3):
            raw = [max(0.0, H[i][j] + rng.uniform(-0.08, 0.08)) for j in range(3)]
            s = sum(raw)
            Hp.append([v / s for v in raw])
        eta_H = max(tv(H[i], Hp[i]) for i in range(3))
        T = []
        for _y in range(3):
            raw = [rng.random() for _ in range(3)]
            s = sum(raw)
            T.append([v / s for v in raw])
        dist = max(tv(a, b) for a, b in zip(apply(H, T), apply(Hp, T)))
        assert dist <= eta_H + 1e-12
        if eta_H > 1e-9:
            max_ratio = max(max_ratio, dist / eta_H)
    print(f"[PASS] Imperfect-sampling TV contraction (1000 random H',T): max dist/eta_H={max_ratio:.6f} <= 1.0")

    # 2. Post-hoc outcome selection bias on null W = HT with k=50 categories, n=100 trials/input
    # Null: T_0 = T_2 = uniform over 50 bins, T_1 = uniform over 50 bins (so 6w2 - w0 - w4 = 4/50 > 0,
    # wait: pick boundary null T_1 = [0,...,0, 1] on bin 49 so 6w2 - w0 - w4 = 0 on bins 0..48!)
    k = 50
    n = 100
    # Null with T_0 = T_2 = uniform on bins 0..48 (prob 1/49 each), T_1 = point mass on bin 49:
    # Then true 6w2(z) - w0(z) - w4(z) = 0 identically for all z in 0..48!
    # A post-hoc adversary picks subset A = {z in 0..48 : 6*hat_w2(z) - hat_w0(z) - hat_w4(z) < 0}!
    rng2 = random.Random(2026)
    p_w0 = [1.0 / 49] * 49 + [0.0]
    p_w2 = [1.0 / (6 * 49) * 2] * 49 + [2.0 / 3.0]  # (1/6)*T0 + (2/3)*T1 + (1/6)*T2
    assert abs(sum(p_w2) - 1.0) < 1e-12

    def sample_counts(probs):
        counts = [0] * k
        for _ in range(n):
            u = rng2.random()
            acc = 0.0
            for idx, pr in enumerate(probs):
                acc += pr
                if u <= acc:
                    counts[idx] += 1
                    break
        return [c / n for c in counts]

    posthoc_gaps = []
    for _ in range(400):
        w0 = sample_counts(p_w0)
        w2 = sample_counts(p_w2)
        w4 = sample_counts(p_w0)
        # Adversary selects worst post-hoc subset A maximizing (w0(A) + w4(A))/6 - w2(A)
        gap_A = sum(max(0.0, (w0[z] + w4[z]) / 6.0 - w2[z]) for z in range(k))
        posthoc_gaps.append(gap_A)

    mean_spurious = sum(posthoc_gaps) / len(posthoc_gaps)
    thresh = 0.08
    exceed = sum(1 for g in posthoc_gaps if g >= thresh) / len(posthoc_gaps)
    naive_tail = exp(-2 * n * (thresh ** 2) / (1 + 2 / 36))
    assert exceed > 2.5 * naive_tail and mean_spurious > 0.08
    print(f"[PASS] Post-hoc selection bias (null boundary, k={k}, n={n}, 400 MC runs): "
          f"mean spurious gap={mean_spurious:.4f}, P(gap>={thresh})={exceed:.3f} vs naive Hoeffding={naive_tail:.4f}!")


if __name__ == "__main__":
    check_censoring_rescue_and_ratio()
    check_untrusted_survival_alphabet_regime()
    check_imperfect_sampling_and_posthoc()
    print("ALL S10 TURN 8 SURVIVAL CENSORING & ROBUSTNESS CHECKS PASSED.")
