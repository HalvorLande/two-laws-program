"""
Wave 3 Target C (Task B20):
Workload-Fixed Global Workspace Controls, 4-Regime Observation-Sequence
Retention Curves (L = 1..6), and Fixed 5-Bit Total Budget Trade-Off.

Directly answers Codex A20 §4 Controls #1 & #2 ("hold the communication task
fixed" and "test a sequence of observations / vary how long the observer keeps
its own reports") while keeping bits/message, bits/second, and memory chunks
explicitly distinct!

Parts:
  1. Workload-Fixed Communication Controls (K = 2..16 modules, B = 5 bits):
     - Workload A (Shared B-bit global consensus): broadcast tree uses
       2(K-1)B <= 2KB (central hub) — NO magic wiring savings on consensus!
     - Workload B (All-to-all private D=5 bit payloads): direct mesh takes
       1 round, whereas a B-bit central workspace forces K(K-1) serial rounds!
     - Workload C (Low-rank global action from K raw D_raw=64 bit sensory
       modules governed by a B=5 bit sufficient statistic): local compression
       + B-bit workspace achieves 100% exact decision accuracy at 2KB bits vs
       2K*D_raw (12.8x reduction vs raw hub, 12.8*(K-1)/2 x vs raw mesh)!
  2. 4-Regime Retention-Horizon Curves (L = 1..6 consecutive 5-bit reports):
     Computes exact conditional initial-state entropy H(X_0 | Y_0..Y_{L-1})
     and next-report branching entropy H(Y_L | Y_0..Y_{L-1}) across:
       - Regime 1: inc6 (64 -> 32): lumpable (branching = 0), forever opaque (H = 1.000)!
       - Regime 2: swap6 (64 -> 32): branching = 1.000 at L=1, recovers to H = 0.000 at L=2!
       - Regime 3: 8-bit cyclic shift register (256 -> 32): discrete Takens recovery
         H = 3.000 -> 2.000 -> 1.000 -> 0.000 at L* = 4!
       - Regime 4: 1-bit decoupled hidden sector x 7-bit shift (256 -> 32):
         drops 3.000 -> 2.000 -> 1.000 then plateaus forever at 1.000 bit!
  3. Fixed Total Working-Memory Budget B_tot = 5 Bits (Instantaneous Width vs.
     Retention Split!): compares (b_sens=5, b_mem=0) stateless vs (b_sens=4, b_mem=1)
     self-modeling loop on a 4-bit goal + 1-bit hidden-polarity actuator task
     (connecting Halvor's ~5-bit workspace directly to Codex's ActuatorMemory.agda!).
"""

from __future__ import annotations
from collections import defaultdict
import math
import numpy as np


def log2(x: float) -> float:
    return math.log2(x) if x > 0 else 0.0


# =============================================================================
# PART 1: Workload-Fixed Global Workspace Communication Audit (Codex Control 1)
# =============================================================================
def part1_workload_fixed_workspace() -> None:
    print("=== PART 1: Workload-Fixed Global Workspace Controls (B = 5 bits, D_raw = 64 bits) ===")
    B = 5
    D_priv = 5
    D_raw = 64

    print("   K | Workload A (Shared B=5): Tree vs Hub | Workload B (Private D=5): Hub Serial Rounds | Workload C (Low-Rank Stat): RawHub/CompHub")
    for K in [2, 4, 8, 16]:
        # Workload A: Shared B-bit global plan across K modules
        tree_bits = 2 * (K - 1) * B
        hub_bits = 2 * K * B
        assert tree_bits <= hub_bits  # Tree ALWAYS uses strictly fewer bits than hub!

        # Workload B: K*(K-1) independent private D_priv-bit pairwise messages
        total_priv_bits = K * (K - 1) * D_priv
        # A B-bit central workspace (throughput B bits/round) needs at least ceil(total_priv_bits / B) rounds
        hub_serial_rounds = math.ceil(total_priv_bits / B)
        assert hub_serial_rounds == K * (K - 1)  # Since D_priv == B

        # Workload C: K sensory modules (D_raw=64 bits each) -> unified B=5 bit sufficient statistic
        raw_hub_bits = 2 * K * D_raw
        comp_hub_bits = 2 * K * B
        savings_ratio = raw_hub_bits / comp_hub_bits
        assert abs(savings_ratio - D_raw / B) < 1e-12
        print(
            f"  {K:2d} | {tree_bits:4d} vs {hub_bits:4d} (Tree <= Hub!)       | "
            f"{hub_serial_rounds:4d} rounds (vs 1 in mesh!)              | "
            f"{raw_hub_bits:5d} / {comp_hub_bits:3d} = {savings_ratio:5.1f}x exact saving"
        )

    # Also verify exact decision accuracy = 1.000 on Workload C (exact parity/threshold sufficient stat)
    rng = np.random.default_rng(14)
    trials = 2000
    K_test = 8
    raw_inputs = rng.integers(0, 2, size=(trials, K_test, D_raw))
    # Suppose each module locally computes its 1-bit parity + 4-bit capped popcount (5-bit local summary),
    # and the global decision depends on the modular sum of those 5-bit summaries!
    local_sum_5b = np.sum(raw_inputs, axis=2) % 32  # exact 5-bit summary per module
    global_from_raw = np.sum(raw_inputs, axis=(1, 2)) % 32
    global_from_5b = np.sum(local_sum_5b, axis=1) % 32
    assert np.array_equal(global_from_raw, global_from_5b)

    print("  [PASS] Holding workload fixed kills hand-wavy wiring claims:")
    print("         (A) Shared consensus: broadcast tree <= central hub (no hub magic!).")
    print("         (B) Independent private payloads: B-bit hub forces K(K-1) serial rounds (time-multiplexing!).")
    print("         (C) Low-rank unified decision from high-D sensors: B-bit pre-compressed workspace gives")
    print("             100% exact accuracy at 12.8x lower traffic while discarding 59 raw bits/module!\n")


# =============================================================================
# PART 2: 4-Regime Observation-Sequence Retention Curves (Codex Control 2)
# =============================================================================
def analyze_dynamics(name: str, N: int, step_fn, obs_fn, max_L: int = 6) -> tuple[list[float], list[float]]:
    """
    Exact enumeration over uniform initial microstate X_0 in {0, ..., N-1}.
    Returns:
      H_init[L-1]   = H(X_0 | Y_0, ..., Y_{L-1})   (remaining hidden-state ambiguity in bits)
      H_branch[L-1] = H(Y_L | Y_0, ..., Y_{L-1})   (next-report unpredictability in bits)
    """
    # Precompute full observation trajectories of length max_L + 1 for every initial state
    trajs = []
    for x0 in range(N):
        x = x0
        seq = []
        for _ in range(max_L + 1):
            seq.append(obs_fn(x))
            x = step_fn(x)
        trajs.append(tuple(seq))

    H_init = []
    H_branch = []
    for L in range(1, max_L + 1):
        fibers = defaultdict(list)
        for x0, seq in enumerate(trajs):
            fibers[seq[:L]].append((x0, seq[L]))

        # Uniform X_0 => P(prefix) = |fiber|/N, and within a fiber all x0 are equiprobable!
        h_x0 = 0.0
        h_next = 0.0
        for pref, items in fibers.items():
            p_pref = len(items) / N
            h_x0 += p_pref * log2(len(items))

            # Conditional distribution of Y_L given prefix
            next_counts = defaultdict(int)
            for _, y_next in items:
                next_counts[y_next] += 1
            h_y = 0.0
            for cnt in next_counts.values():
                p_y = cnt / len(items)
                h_y -= p_y * log2(p_y)
            h_next += p_pref * h_y

        H_init.append(h_x0)
        H_branch.append(h_next)
    return H_init, H_branch


def part2_retention_horizon_curves() -> None:
    print("=== PART 2: 4-Regime Retention-Horizon Curves (5-Bit View, L = 1..6 Consecutive Reports) ===")

    obs_low5 = lambda x: x & 0x1F

    # Regime 1: inc6 on 64 states (Codex lumpable forever-opaque control)
    step_inc6 = lambda x: (x + 1) & 0x3F

    # Regime 2: swap6 on 64 states (Codex swap bit 5 <-> bit 0 control)
    def step_swap6(x: int) -> int:
        b5 = (x >> 5) & 1
        b0 = x & 1
        mid = x & 0x1E
        return (b0 << 5) | mid | b5

    # Regime 3: 8-bit cyclic right shift on 256 states (discrete Takens delay embedding!)
    step_shift8 = lambda x: ((x >> 1) | ((x & 1) << 7)) & 0xFF

    # Regime 4: 1-bit decoupled hidden top bit (bit 7) x 7-bit cyclic right shift on bits 0..6 (256 states)
    def step_hybrid8(x: int) -> int:
        b7 = x & 0x80
        low7 = x & 0x7F
        rot7 = ((low7 >> 1) | ((low7 & 1) << 6)) & 0x7F
        return b7 | rot7

    regimes = [
        ("R1: inc6 (64->32, lumpable)", 64, step_inc6),
        ("R2: swap6 (64->32, 2-step)", 64, step_swap6),
        ("R3: shift8 (256->32, Takens)", 256, step_shift8),
        ("R4: hidden1 x shift7 (256->32)", 256, step_hybrid8),
    ]

    print("  Regime                         | H(X0|Y_0..L-1) for L=1..6                | H(Y_L|Y_0..L-1) for L=1..6")
    results = {}
    for name, N, fn in regimes:
        h_x, h_y = analyze_dynamics(name, N, fn, obs_low5, max_L=6)
        results[name] = (h_x, h_y)
        hx_str = " ".join(f"{v:5.2f}" for v in h_x)
        hy_str = " ".join(f"{v:5.2f}" for v in h_y)
        print(f"  {name:30s} | [{hx_str}] | [{hy_str}]")

    # Exact assertions
    r1_x, r1_y = results["R1: inc6 (64->32, lumpable)"]
    assert all(abs(v - 1.0) < 1e-12 for v in r1_x)
    assert all(abs(v - 0.0) < 1e-12 for v in r1_y)

    r2_x, r2_y = results["R2: swap6 (64->32, 2-step)"]
    assert abs(r2_x[0] - 1.0) < 1e-12 and abs(r2_y[0] - 1.0) < 1e-12
    assert all(abs(v - 0.0) < 1e-12 for v in r2_x[1:]) and all(abs(v - 0.0) < 1e-12 for v in r2_y[1:])

    r3_x, r3_y = results["R3: shift8 (256->32, Takens)"]
    for L_idx, exp in enumerate([3.0, 2.0, 1.0, 0.0, 0.0, 0.0]):
        assert abs(r3_x[L_idx] - exp) < 1e-12
    for L_idx, exp in enumerate([1.0, 1.0, 1.0, 0.0, 0.0, 0.0]):
        assert abs(r3_y[L_idx] - exp) < 1e-12

    r4_x, r4_y = results["R4: hidden1 x shift7 (256->32)"]
    for L_idx, exp in enumerate([3.0, 2.0, 1.0, 1.0, 1.0, 1.0]):
        assert abs(r4_x[L_idx] - exp) < 1e-12
    for L_idx, exp in enumerate([1.0, 1.0, 0.0, 0.0, 0.0, 0.0]):
        assert abs(r4_y[L_idx] - exp) < 1e-12

    print("  [PASS] Retention horizon L sharply separates 4 distinct operational opacity regimes:")
    print("         R1 (permanent opacity + closed macro law), R2 (L=2 recovery),")
    print("         R3 (discrete Takens L*=4 full recovery), R4 (partial recovery + permanent 1-bit horizon)!\n")


# =============================================================================
# PART 3: Fixed Total 5-Bit Working Memory — Sensory Width vs. Memory Split!
# =============================================================================
def part3_five_bit_budget_split() -> None:
    print("=== PART 3: Fixed Total 5-Bit Budget (Instantaneous Width b_sens vs. Retained Self-Memory b_mem) ===")
    # Task: Environment has a 5-bit goal vector g in {0..31} AND a stable hidden global
    # actuator polarity p in {0, 1} affecting EVERY bit equally: y = a XOR (p * 0x1F).
    # Total simultaneous working-memory budget at the test boundary is FIXED at B_tot = 5 bits!
    # Compare two allocations of the SAME 5-bit budget:
    #   Allocation 1 (Stateless / Max Sensory Width: b_sens = 5, b_mem = 0):
    #     Sees all 5 goal bits g, retains 0 bits of polarity p.
    #     Expected fraction of matching output bits = 1/2 (50.00%), exact full-word match = 1/2 (50.00%)?
    #     Wait: if polarity p flips ALL 5 bits, guessing p=0 gets all 5 bits right when p=0 (5/5)
    #     and 0/5 right when p=1 -> exact full-word prob = 1/2, per-bit accuracy = 1/2 = 0.5000!
    #   Allocation 2 (Self-Modeling Split: b_sens = 4, b_mem = 1):
    #     Spends 1 of its 5 bits to retain learned polarity p (via Codex's 1-bit efference loop!),
    #     leaving 4 bits to perceive the top 4 goal bits (guessing the 5th goal bit).
    #     On the 4 perceived bits: 100% accuracy (4/4); on the 5th unperceived bit: 50% (0.5/1)!
    #     => Per-bit accuracy = 4.5 / 5 = 90.00% (vs 50.00% for stateless 5-bit sensor!)
    #     => Expected Hamming error drops from 2.50 bits to 0.50 bits (5x reduction)!
    #     => Exact full-word match stays 1/2 (tie on exact 5-bit all-or-nothing, HUGE win on distortion!).
    B_tot = 5
    # Exact enumeration over all 32 goals x 2 polarities = 64 world states
    err_stateless = 0
    exact_stateless = 0
    err_split = 0
    exact_split = 0
    total_cases = 0

    for g in range(32):
        for p in range(2):
            total_cases += 1
            mask_p = 0x1F if p == 1 else 0x00

            # Allocation 1: b_sens = 5, b_mem = 0 (always assumes p=0 -> a = g)
            y1 = g ^ mask_p
            ham1 = bin(y1 ^ g).count("1")
            err_stateless += ham1
            if y1 == g:
                exact_stateless += 1

            # Allocation 2: b_sens = 4 (sees top 4 bits g & 0x1E), b_mem = 1 (knows p!)
            # Guesses bottom bit = 0, applies learned polarity mask_p:
            g_hat = g & 0x1E
            a2 = g_hat ^ mask_p
            y2 = a2 ^ mask_p  # equals g_hat!
            ham2 = bin(y2 ^ g).count("1")
            err_split += ham2
            if y2 == g:
                exact_split += 1

    bit_acc_1 = 1.0 - (err_stateless / (total_cases * B_tot))
    bit_acc_2 = 1.0 - (err_split / (total_cases * B_tot))
    mean_ham_1 = err_stateless / total_cases
    mean_ham_2 = err_split / total_cases
    ex_acc_1 = exact_stateless / total_cases
    ex_acc_2 = exact_split / total_cases

    print(f"  Allocation 1 (b_sens=5, b_mem=0, stateless):     bit-acc = {bit_acc_1:.4f}, mean Hamming err = {mean_ham_1:.2f}, exact-5b = {ex_acc_1:.4f}")
    print(f"  Allocation 2 (b_sens=4, b_mem=1, self-modeling): bit-acc = {bit_acc_2:.4f}, mean Hamming err = {mean_ham_2:.2f}, exact-5b = {ex_acc_2:.4f}")
    assert abs(bit_acc_1 - 0.50) < 1e-12 and abs(bit_acc_2 - 0.90) < 1e-12
    assert abs(mean_ham_1 - 2.50) < 1e-12 and abs(mean_ham_2 - 0.50) < 1e-12
    assert abs(ex_acc_1 - 0.50) < 1e-12 and abs(ex_acc_2 - 0.50) < 1e-12
    print("  [PASS] Inside the EXACT SAME 5-bit workspace budget, dedicating 1 bit to self-model memory")
    print("         raises bit-accuracy from 50% to 90% (5x lower distortion!), while keeping bits/message")
    print("         distinct from retained self-state — and diagnosing architecture, NOT Level 1 qualia!\n")


def main() -> None:
    part1_workload_fixed_workspace()
    part2_retention_horizon_curves()
    part3_five_bit_budget_split()
    print("ALL WAVE 3 TARGET C (B20) WORKLOAD-FIXED BANDWIDTH & RETENTION-HORIZON CHECKS PASSED.")


if __name__ == "__main__":
    main()
