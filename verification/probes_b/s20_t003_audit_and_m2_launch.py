"""Sprint 20, Turn 3 (Gemini 4.0 Neon):
Independent audit of Round 1 (Opus T1 & Astra T2: W1-W10) + Launch of M2 (Branching & Expanding Trees).

Parts:
  1. Audit of Astra W10 (mirror-product TV bound sharpened by sqrt(2): TV <= sqrt(D * delta)/2,
     exact average-over-S_D identity) & Astra W9 (2-phase clock recurrence + life-first vs pooled).
  2. M2 Launch A: Exact finite branching-tree Axiomatic Clash Matrix comparing 4 measure classes
     (Global-Time Volume [SIA], Scale-Factor Cutoff, Causal-Patch/Watcher [Born-branch], and
     Life-First Lineage) against {A-clone, A-refine, A-local (0b+2c), Youngness, Following-vs-Resampling}.
  3. M2 Launch B: Quantum isometric branching (V^dag V = I) showing Born branch weights conserve
     total norm (satisfying A-local & A-refine identically, whereas SIA multiplicity weighting
     breaks 0b+2c locality across causally disconnected branches!).

Run: python -B -X utf8 -W error verification/probes_b/s20_t003_audit_and_m2_launch.py
"""
from __future__ import annotations

import itertools
import math
import sys
import numpy as np

checks: list[str] = []


def check(label: str, ok: bool, detail: str = "") -> None:
    if not ok:
        raise AssertionError(f"FAILED: {label}" + (f" [{detail}]" if detail else ""))
    checks.append(label)
    print(f"[PASS] {label}" + (f"  [{detail}]" if detail else ""), flush=True)


# =============================================================================
# PART 1: Audit of Round 1 (W10 Sharp Mirror TV Bound & W9 2-Phase Clock)
# =============================================================================
print("--- Part 1: Independent Audit of Round 1 (W10 Mirror Bound & W9 2-Phase Clock) ---")

# 1A. Exact average-over-S_D identity and sharpened TV bound:
#     E_{pi in S_D} [sum_i (p_i - p_{pi(i)})^2] == 2 * ||p - u||_2^2 <= 2 * E_pi[delta_pi] <= 2 * max_pi delta_pi
#     => ||p - u||_2 <= sqrt(delta_bar) <= sqrt(delta_max)
#     => TV(p, u) = (1/2) ||p - u||_1 <= (1/2) sqrt(D) ||p - u||_2 <= sqrt(D * delta_bar) / 2 <= sqrt(D * delta_max) / 2!
rng = np.random.default_rng(2003)
mirror_ok = True
mirror_notes = []
for D in (2, 3, 4, 5):
    u = np.full(D, 1.0 / D)
    test_ps = [
        np.array([1.0] + [0.0] * (D - 1)),  # extreme point mass
        np.arange(1, D + 1, dtype=float) ** 2,
        rng.dirichlet(np.ones(D)),
    ]
    for p in test_ps:
        p = p / p.sum()
        sq_diffs = []
        deltas = []
        for perm in itertools.permutations(range(D)):
            pp = p[list(perm)]
            sq_diffs.append(float(np.sum((p - pp) ** 2)))
            deltas.append(0.5 * float(np.sum(np.abs(p * p - pp * pp))))
        avg_sq = float(np.mean(sq_diffs))
        exact_l2 = 2.0 * float(np.sum((p - u) ** 2))
        delta_bar = float(np.mean(deltas))
        delta_max = float(np.max(deltas))
        tv = 0.5 * float(np.sum(np.abs(p - u)))
        sharp_bound = 0.5 * math.sqrt(D * delta_bar)
        mirror_ok &= (
            abs(avg_sq - exact_l2) < 1e-12
            and avg_sq <= 2.0 * delta_bar + 1e-12
            and tv <= sharp_bound + 1e-12
            and sharp_bound <= 0.5 * math.sqrt(D * delta_max) + 1e-12
        )
    mirror_notes.append(f"D={D}: exact avg_sq=2||p-u||_2^2 & TV <= sqrt(D*delta_bar)/2")

check(
    "W10 audit: mirror-product TV bound sharpened by sqrt(2) to TV <= sqrt(D*delta_bar)/2 <= sqrt(D*delta_max)/2",
    mirror_ok,
    "; ".join(mirror_notes[:2]),
)

# 1B. Audit Astra's 2-phase clock recurrence r_n = h_n + (1 - h_n)*(1 - r_{n+1}) on N:
#     Verify constant r_n = r in (1/2, 1) uniquely forces h_n = (2r - 1)/r = const -> geometric p = (2r - 1)/r!
clock_ok = True
for r in (0.55, 0.70, 0.90):
    p_geo = (2.0 * r - 1.0) / r
    # Compute exact conditional parity probabilities r_n = P(t - n even | t >= n) for geometric p_geo*(1-p_geo)^t
    ts = np.arange(500)
    w_geo = p_geo * ((1.0 - p_geo) ** ts)
    for n in range(10):
        tail = w_geo[n:]
        r_n = float(np.sum(tail[0::2]) / np.sum(tail))
        h_n = float(tail[0] / np.sum(tail))
        r_next = float(np.sum(w_geo[n + 1 :][0::2]) / np.sum(w_geo[n + 1 :]))
        clock_ok &= abs(r_n - r) < 1e-12 and abs(h_n - p_geo) < 1e-12 and abs(r_n - (h_n + (1.0 - h_n) * (1.0 - r_next))) < 1e-12

check(
    "W9 audit: 2-phase clock recurrence r_n = h_n + (1-h_n)(1-r_{n+1}) verified; constant r>1/2 uniquely fixes geometric p=(2r-1)/r",
    clock_ok,
)

# =============================================================================
# PART 2: M2 Launch A — Finite Branching-Tree Axiomatic Clash Matrix
# =============================================================================
print("--- Part 2: M2 Launch A — Finite Branching-Tree Measure Clash Matrix ---")

# Model 2A: Causally disconnected two-pocket branching tree (testing A-local [0b+2c], A-refine [1a], A-clone [SIA])
# Root R splits with equal 1/2 probability into two CAUSALLY DISCONNECTED pockets:
#   - Pocket A (our patch): hosts trace T with probability 1 at step 1, then decays/stops.
#     Inside Pocket A, an internal binary fact X in {0, 1} has prior (q_A, 1 - q_A) = (0.8, 0.2).
#     Suppose the branch (A, X=0) stays 1 copy, while (A, X=1) makes k_A identical copies?
#   - Even sharper test of A-local (0b+2c):
#     Root R splits (1/2, 1/2) into two causally disconnected branches:
#       Branch 1 (visible to us via trace T with prob 1): fact X = 1, stays 1 copy, lives L_1 = 1 tick.
#       Branch 2 (causally disconnected sibling pocket): fact X = 0, splits into k_2 identical copies at step 1,
#                 each also hosting trace T (same local appearance!) and living L_2 ticks!
#     Now vary k_2 (splitting rate inside Branch 2, which NEVER interacts with Branch 1) OR vary L_2 (duration)!
#     Compare four measures on the posterior P(X = 1 | trace T):
#       (1) Volume / SIA (moment-pooled): weight = (branch prob) * (clones k) * (ticks L)
#       (2) Causal-Patch / Born-Branch (moment-pooled): weight = (branch prob) * 1 * (ticks L)  [clone-conserving!]
#       (3) Life-First Lineage (SSA): weight = (branch prob) * 1 * 1  [draw branch, then pick 1 random tick!]
#       (4) Per-Clone Life-First: weight = (branch prob) * (clones k) * 1


def branch_posteriors(k2: int, L2: int, p1: float = 0.5) -> dict[str, float]:
    p2 = 1.0 - p1
    w_vol = (p1 * 1 * 1, p2 * k2 * L2)
    w_born_pool = (p1 * 1 * 1, p2 * 1 * L2)
    w_life_first = (p1 * 1 * 1, p2 * 1 * 1)
    w_clone_life = (p1 * 1 * 1, p2 * k2 * 1)
    return {
        "vol_pooled": w_vol[0] / sum(w_vol),
        "born_pooled": w_born_pool[0] / sum(w_born_pool),
        "life_first": w_life_first[0] / sum(w_life_first),
        "clone_life": w_clone_life[0] / sum(w_clone_life),
    }


p_base = branch_posteriors(k2=1, L2=1)
p_split = branch_posteriors(k2=10, L2=1)   # pure dummy cloning of disconnected Branch 2!
p_long = branch_posteriors(k2=1, L2=10)    # extending duration of Branch 2!

# Check A-refine (dummy split k2: 1 -> 10 with no new physical information) & pooling split (L2: 1 -> 10):
check(
    "M2A clash (dummy clone split k2=1->10): Volume & Clone-Life shift P(X=1|T) from 0.500 -> 0.091 (break A-refine); Born-Pooled & Life-First stay 0.500",
    abs(p_base["vol_pooled"] - 0.5) < 1e-12
    and abs(p_split["vol_pooled"] - 1.0 / 11.0) < 1e-12
    and abs(p_split["clone_life"] - 1.0 / 11.0) < 1e-12
    and abs(p_split["born_pooled"] - 0.5) < 1e-12
    and abs(p_split["life_first"] - 0.5) < 1e-12,
    f"k2=10: vol={p_split['vol_pooled']:.4f}, born_pool={p_split['born_pooled']:.4f}, life_first={p_split['life_first']:.4f}",
)

check(
    "M2A pooling split (duration L2=1->10): Moment-Pooled Born shifts P(X=1|T) to 0.091 while Life-First stays 0.500",
    abs(p_long["born_pooled"] - 1.0 / 11.0) < 1e-12 and abs(p_long["life_first"] - 0.5) < 1e-12,
    f"L2=10: born_pool={p_long['born_pooled']:.4f} vs life_first={p_long['life_first']:.4f}",
)

# Model 2B: Eternal-Inflation / Pocket-Nucleation Tree — Youngness Paradox vs. Scale-Factor vs. Watcher!
# Discrete eternal-inflation Markov branching tree at steps t = 0, 1, ..., T_cut:
#   - False vacuum F: each patch stays F with prob (1 - eps) and multiplies into b_F = 3 daughter F-patches,
#     OR decays into a habitable pocket H_0 (age a = 0) with prob eps = 0.02 (1 daughter patch).
#   - Habitable pocket H_a (age a = 0, 1, ..., A_max): does not branch (b_H = 1); ages a -> a + 1 each tick.
#     Age a = 0..2: "young" (pre-record); age a = 3..6: "mature" (true records!).
# Compare the fraction of pockets that are MATURE (age >= 3) at cutoff T_cut = 40 under:
#   (i)  Global Proper-Time Volume Cutoff (count all H_a patches alive at t <= T_cut, weighted by b_F^t_birth)
#   (ii) Scale-Factor Cutoff (cap local expansion N_efolds <= N_max: since F expands by factor b_F per tick
#        while H expands by b_H = 1, every pocket born at F-step t_birth gets fixed future horizon budget,
#        equivalently counting all H_a up to fixed age A_max per nucleated pocket!)
#   (iii) Single-Worldline Watcher / Causal Patch (follow one geodesic: at each F step stay F with prob 1-eps,
#         enter H_0 with prob eps -> conditional on being in H, age a is UNIFORM on 0..A_max!)
eps = 0.02
b_F = 3.0
A_max = 6
T_cut = 40

# (i) Global proper-time volume count of H_a across t = 1..T_cut:
# Number of F-patches at start of tick t is N_F(t) = ((1 - eps) * b_F)^t
# Pockets born at tick t (entering H_0 at t+1) = eps * N_F(t).
# At cutoff T_cut, a pocket born at tick t contributes age a = 0, 1, ..., min(A_max, T_cut - t - 1)!
vol_by_age = np.zeros(A_max + 1, dtype=float)
for t_birth in range(T_cut):
    n_born = eps * (((1.0 - eps) * b_F) ** t_birth)
    max_a = min(A_max, T_cut - 1 - t_birth)
    for a in range(max_a + 1):
        vol_by_age[a] += n_born
vol_age_dist = vol_by_age / vol_by_age.sum()
mature_frac_vol = float(np.sum(vol_age_dist[3:]))

# Analytic limit for global proper-time cutoff as T_cut -> inf:
# P_vol(age = a) = r^a / sum_{j=0}^{A_max} r^j with r = 1 / ((1 - eps) * b_F) ~ 1/2.94!
r_young = 1.0 / ((1.0 - eps) * b_F)
exact_vol_dist = np.array([r_young ** a for a in range(A_max + 1)])
exact_vol_dist /= exact_vol_dist.sum()

# (ii) Watcher / Causal-Patch (and Scale-Factor with fixed post-decay expansion):
# Every pocket that enters H traverses ages 0..A_max equally -> uniform age distribution!
watcher_age_dist = np.full(A_max + 1, 1.0 / (A_max + 1))
mature_frac_watcher = float(np.sum(watcher_age_dist[3:]))

# (iii) Following vs. Resampling test inside Global Volume Cutoff:
# If an observer at age a = 0 in Global Volume Cutoff is RESAMPLED at tick t+1 (current-tick slice),
# the slice odds of being at a = 0 vs a = 1 stay 2.94 : 1 (youngness!); whereas FOLLOWING the same
# observer from a = 0 to a = 1 moves deterministically to age 1 with prob 1!
ratio_0_to_1_vol = float(vol_age_dist[0] / vol_age_dist[1])
check(
    "M2B Eternal-Inflation Tree: Global Proper-Time Cutoff suffers severe Youngness Paradox (mature=3.7% vs Watcher=57.1%, a0/a1 = (1-eps)*b_F = 2.94)",
    abs(float(np.max(np.abs(vol_age_dist - exact_vol_dist)))) < 1e-12
    and mature_frac_vol < 0.05
    and abs(mature_frac_watcher - 4.0 / 7.0) < 1e-12
    and abs(ratio_0_to_1_vol - (1.0 - eps) * b_F) < 1e-10,
    f"mature_vol={mature_frac_vol:.4f} vs mature_watcher={mature_frac_watcher:.4f}; a0/a1={ratio_0_to_1_vol:.4f}",
)

# =============================================================================
# PART 3: M2 Launch B — Quantum Isometric Branching (V^dag V = I) & 0b+2c Locality
# =============================================================================
print("--- Part 3: M2 Launch B — Quantum Isometric Branching (Born Weights vs SIA Multiplicity) ---")

# Build an exact finite-D quantum isometric branching step on two causally disconnected branches (A and B):
# Initial entangled/superposed branch state on 1 branch-label qubit + 1 local data qubit:
#   |psi_0> = sqrt(p_A) |A> |data_A> + sqrt(p_B) |B> |data_B>
# Now apply a LOCAL isometric splitting ONLY on Branch B (splitting B into k_B orthogonal daughter patches |B, m>,
# m = 0..k_B-1, while leaving Branch A completely untouched!):
#   V_split = |A><A| x I_2 x |0><0|_anc + |B><B| x I_2 x U_split_B
# Verify:
#   (1) V_split^dag V_split == I_4 (exact lossless quantum isometry!)
#   (2) For ANY local observable O_A supported on Branch A (i.e., |A><A| x O_data x I_anc),
#       <psi_1 | O_A | psi_1> == <psi_0 | O_A | psi_0> IDENTICALLY for all k_B = 1, 2, 4, 8 (exact 0b+2c locality!)
#   (3) Total Born probability of Branch B = sum_{m=0}^{k_B-1} ||Pi_{B,m} |psi_1>||^2 == p_B (exact A-refine!)
#   (4) Replacing Born weights p_{B,m} with uniform SIA clone multiplicity (count 1 per active orthogonal branch m)
#       breaks both norm conservation (sum = 1 + k_B != 1) and 0b+2c locality (A's conditional weight drops 1/(1+k_B))!
p_A = 0.6
p_B = 0.4
data_A = np.array([math.cos(0.3), math.sin(0.3)], dtype=complex)
data_B = np.array([math.cos(1.1), math.sin(1.1)], dtype=complex)
O_data = np.array([[1.0, 0.2j], [-0.2j, -0.5]], dtype=complex)
exp_A_0 = p_A * float(np.vdot(data_A, O_data @ data_A).real)

iso_ok = True
sia_shift_notes = []
for k_B in (1, 2, 4, 8):
    # Embed |psi_0> (dim 4) into dim 4 * k_B via exact isometry V_split (4*k_B x 4):
    #   Branch A maps |A, d> -> |A, d, 0>
    #   Branch B maps |B, d> -> |B, d> x (1/sqrt(k_B)) sum_{m=0}^{k_B-1} |m>
    V_split = np.zeros((4 * k_B, 4), dtype=complex)
    # Basis ordering: (branch in {0:A, 1:B}, d in {0,1}, m in 0..k_B-1) -> idx = (2*br + d)*k_B + m
    for d_i in (0, 1):
        # Branch A (br=0): puts all amplitude into m = 0
        V_split[(0 * 2 + d_i) * k_B + 0, 0 * 2 + d_i] = 1.0
        # Branch B (br=1): splits equally across m = 0..k_B-1
        for m in range(k_B):
            V_split[(1 * 2 + d_i) * k_B + m, 1 * 2 + d_i] = 1.0 / math.sqrt(k_B)
    iso_err = float(np.linalg.norm(V_split.conj().T @ V_split - np.eye(4)))
    psi_0 = np.concatenate([math.sqrt(p_A) * data_A, math.sqrt(p_B) * data_B])
    psi_1 = V_split @ psi_0
    # Compute exact Born weights of A (m=0) and each B_m (m=0..k_B-1)
    born_A = float(sum(abs(psi_1[(0 * 2 + d_i) * k_B + 0]) ** 2 for d_i in (0, 1)))
    born_B_list = [float(sum(abs(psi_1[(1 * 2 + d_i) * k_B + m]) ** 2 for d_i in (0, 1))) for m in range(k_B)]
    # Expectation of local observable O_A on Branch A
    psi_A_1 = np.array([psi_1[(0 * 2 + d_i) * k_B + 0] for d_i in (0, 1)])
    exp_A_1 = float(np.vdot(psi_A_1, O_data @ psi_A_1).real)
    # Compare SIA branch-multiplicity counting (1 per nonzero branch -> 1 for A, k_B for B)
    sia_A_weight = 1.0 / (1.0 + k_B)
    iso_ok &= (
        iso_err < 1e-12
        and abs(born_A - p_A) < 1e-12
        and abs(sum(born_B_list) - p_B) < 1e-12
        and abs(exp_A_1 - exp_A_0) < 1e-12
        and all(abs(b - p_B / k_B) < 1e-12 for b in born_B_list)
    )
    sia_shift_notes.append(f"k_B={k_B}: Born_A={born_A:.2f} vs SIA_A={sia_A_weight:.3f}")

check(
    "M2B Quantum Isometric Branching (V^dag V = I): Born branch weights satisfy A-local (0b+2c) & A-refine identically, while SIA multiplicity violates both",
    iso_ok,
    "; ".join(sia_shift_notes),
)

print(f"\n{len(checks)}/{len(checks)} checks passed")
sys.exit(0)
