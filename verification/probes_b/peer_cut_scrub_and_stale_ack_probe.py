"""
Wave 3 Target C (Task B21):
2x2 Peer-Cut x Local-Write-Back Matrix, Unbound vs. Bound Same-Receipt Control,
Parity Detection vs. Peer-Assisted Correction, and Delayed Stale-Ack Version Bound.

Directly answers Codex A21 §4:
  - Cut peer link AFTER recording a public obligation.
  - Flip polarity cell before Visit 1 and (p XOR b) cell before Visit 2.
  - Cross local write-back {OFF, ON} with peer recovery {CUT, LIVE}, keeping
    the observer's score sheet unreadable to both controllers.
  - Compare an unbound trial with a bound one on the exact same receipt.
  - Distinguish detection by parity from correction using an independent record
    (explicitly charging the peer's backup bits to the joint resource count!).
  - Test stale acknowledgement arriving after a new obligation supersedes an old one,
    including the exact version-bit scaling ceil(log2(D_sup + 1)) for D_sup in-flight
    supersessions!
"""

from __future__ import annotations
import math


def maj3(a: int, b: int, c: int) -> int:
    return 1 if (a + b + c) >= 2 else 0


def encode6(p: int, b: int, c: int) -> list[int]:
    return [p, b, c, p ^ b, p ^ c, b ^ c]


def decode6(s: list[int]) -> tuple[int, int, int]:
    p, b, c, pb, pc, bc = s
    p_hat = maj3(p, b ^ pb, c ^ pc)
    b_hat = maj3(b, p ^ pb, c ^ bc)
    c_hat = maj3(c, p ^ pc, b ^ bc)
    return (p_hat, b_hat, c_hat)


def flip_cell(s: list[int], idx: int) -> list[int]:
    out = list(s)
    out[idx] ^= 1
    return out


# =============================================================================
# PART 1: 2x2 Intervention Matrix (Local Write-Back x Peer Recovery Link)
#         + Unbound vs. Bound Control on Identical Receipt (a=0, y=1)
# =============================================================================
def part1_two_by_two_matrix() -> None:
    print("=== PART 1: 2x2 Matrix (Local Write-Back x Peer Link) + Unbound vs. Bound Same-Receipt ===")
    # Observer keeps private ground-truth score sheet (UNREADABLE to controller & peer):
    #   True plant polarity p_true = 0, bound = 1, target = 0.
    #   Visit 1: receipt (a=0, y=0) (quiet, no breach), injected fault: flip cell 0 (p).
    #   Visit 2: receipt (a=0, y=1) (external disturbance e=1!), injected fault: flip cell 3 (p^b).
    p_true = 0
    receipt_v1 = (0, 0)
    receipt_v2 = (0, 1)

    def run_trial(bound_true: int, target_true: int, write_back: bool, peer_live: bool) -> dict:
        # Initial agreement stored locally (6 cells) and at peer (3 backup bits if peer exists)
        local_store = encode6(p_true, bound_true, target_true)
        peer_backup = (p_true, bound_true, target_true)  # Only accessible if peer_live=True!

        # --- Visit 1: flip cell 0 (p) ---
        local_store = flip_cell(local_store, 0)
        p1, b1, c1 = decode6(local_store)
        if write_back:
            local_store = encode6(p1, b1, c1)
        elif peer_live:
            # Peer checks controller's raw store against peer backup and rewrites it!
            if local_store != encode6(*peer_backup):
                local_store = encode6(*peer_backup)

        # --- Visit 2: flip cell 3 (p ^ b) ---
        local_store = flip_cell(local_store, 3)
        p2, b2, c2 = decode6(local_store)
        # Note: if peer is live and local write-back was OFF, peer again repairs before reply
        # (crediting the peer's 3 backup bits to the active system!).
        if (not write_back) and peer_live:
            if local_store != encode6(*peer_backup):
                local_store = encode6(*peer_backup)
                p2, b2, c2 = decode6(local_store)
        elif write_back:
            local_store = encode6(p2, b2, c2)

        a2, y2 = receipt_v2
        # Controller outputs on Visit 2
        inferred_ext = a2 ^ p2 ^ y2
        should_write = (b2 == 1) and (y2 != c2)
        cmd_out = (p2 ^ c2) if should_write else None

        # Observer scores privately against unreadable ground truth:
        true_ext = a2 ^ p_true ^ y2
        true_should_write = (bound_true == 1) and (y2 != target_true)
        true_cmd = (p_true ^ target_true) if true_should_write else None
        passed = (inferred_ext == true_ext) and (should_write == true_should_write) and (cmd_out == true_cmd)

        total_bits_used = 6 + (3 if (peer_live and not write_back) else 0)
        return {
            "decoded_v2": (p2, b2, c2),
            "inferred_ext": inferred_ext,
            "should_write": should_write,
            "cmd_out": cmd_out,
            "passed": passed,
            "bits_charged": total_bits_used,
        }

    print("  Condition (Bound=1, Target=0, Receipt=(0,1)) | Decoded V2 | Ext | Write | Cmd  | Verdict | Bits Charged")
    expected_pass = {
        (False, False): False,
        (True, False): True,
        (False, True): True,
        (True, True): True,
    }
    for wb in [False, True]:
        for pl in [False, True]:
            res = run_trial(bound_true=1, target_true=0, write_back=wb, peer_live=pl)
            label = f"WriteBack={'ON ' if wb else 'OFF'}, Peer={'LIVE' if pl else 'CUT '}"
            print(
                f"  {label:44s} | {str(res['decoded_v2']):10s} |  {res['inferred_ext']}  | "
                f"{str(res['should_write']):5s} | {str(res['cmd_out']):4s} | "
                f"{'PASS' if res['passed'] else 'FAIL':7s} | {res['bits_charged']:2d} bits"
            )
            assert res["passed"] == expected_pass[(wb, pl)]

    # Unbound vs. Bound control on the EXACT SAME receipt (a=0, y=1) with peer CUT & write-back ON:
    res_bound = run_trial(bound_true=1, target_true=0, write_back=True, peer_live=False)
    res_unbound = run_trial(bound_true=0, target_true=0, write_back=True, peer_live=False)
    res_unbound_fail = run_trial(bound_true=0, target_true=0, write_back=False, peer_live=False)
    print(f"  Same-receipt (0,1) comparison (Peer CUT, Scrub ON):  Bound -> write={res_bound['should_write']} (cmd={res_bound['cmd_out']}), Unbound -> write={res_unbound['should_write']} (cmd={res_unbound['cmd_out']})")
    print(f"  Unbound control (Peer CUT, Scrub OFF):               decoded={res_unbound_fail['decoded_v2']}, ext={res_unbound_fail['inferred_ext']} (FAILS attribution!)")
    assert res_bound["should_write"] is True and res_bound["cmd_out"] == 0
    assert res_unbound["should_write"] is False and res_unbound["cmd_out"] is None and res_unbound["passed"] is True
    assert res_unbound_fail["passed"] is False
    print("  [PASS] Cutting the peer link sharply isolates autonomous local write-back (6 bits) from")
    print("         host-assisted maintenance (6 + 3 = 9 joint bits) and exposes non-scrubbed failure!\n")


# =============================================================================
# PART 2: Parity Detection (4-Cell) vs. Correction by Independent Peer Record
# =============================================================================
def part2_parity_detection_vs_correction() -> None:
    print("=== PART 2: 4-Cell Even-Parity Detection vs. Independent-Record Correction ===")
    # 6 distinct logical service profiles: p in {0,1} x {(0,0) unbound, (1,0) owe 0, (1,1) owe 1}
    profiles = [(p, b, c) for p in (0, 1) for (b, c) in ((0, 0), (1, 0), (1, 1))]

    def enc4(p: int, b: int, c: int) -> tuple[int, int, int, int]:
        return (p, b, c, p ^ b ^ c)

    # Map every 1-flip corrupted 4-bit word to the set of source profiles that can produce it!
    buckets: dict[tuple[int, int, int, int], set[tuple[int, int, int]]] = {}
    detected = 0
    total_faults = 0
    for prof in profiles:
        cw = list(enc4(*prof))
        for idx in range(4):
            total_faults += 1
            corrupted = list(cw)
            corrupted[idx] ^= 1
            syndrome = corrupted[0] ^ corrupted[1] ^ corrupted[2] ^ corrupted[3]
            if syndrome == 1:
                detected += 1
            buckets.setdefault(tuple(corrupted), set()).add(prof)

    collided_words = {w: srcs for w, srcs in buckets.items() if len(srcs) > 1}
    max_local_correct = sum(1 for srcs in buckets.values())  # At most 1 profile guessed per word
    # Total (profile, fault_idx) pairs = 6 * 4 = 24; exact local best score = |buckets| / 24
    best_local_acc = len(buckets) / total_faults

    print(f"  Single-bit faults detected by 4-cell parity: {detected}/{total_faults} (100.0%)")
    print(f"  Distinct odd-parity words reached:           {len(buckets)} (colliding words: {len(collided_words)})")
    print(f"  Example collision word (1,1,0,1) <- sources: {sorted(buckets[(1, 1, 0, 1)])}")
    print(f"  Best blind local correction accuracy:        {len(buckets)}/{total_faults} = {best_local_acc:.4f} (< 1.0!)")
    print("  With independent 3-bit peer record:          24/24 = 1.0000 (total joint cost: 4 + 3 = 7 bits > 6 autonomous!)")
    assert detected == total_faults == 24
    assert (0, 1, 0) in buckets[(1, 1, 0, 1)] and (1, 1, 0) in buckets[(1, 1, 0, 1)]
    assert len(collided_words) > 0 and best_local_acc < 0.5
    print("  [PASS] Even parity detects 100% of single faults yet cannot localize collisions locally;")
    print("         resolving via peer backup costs 7 joint bits, strictly more than 6 autonomous Hamming-3 cells!\n")


# =============================================================================
# PART 3: Stale Acknowledgement After Supersession & Version-Bit Scaling
# =============================================================================
def part3_stale_ack_and_version_bits() -> None:
    print("=== PART 3: Delayed Reconciliation — Stale Ack Supersession & Version-Bit Lower Bound ===")
    # Scenario: An initial obligation at epoch 0 is superseded by D_sup successive new
    # obligations (epochs 1, 2, ..., D_sup) BEFORE the delayed acknowledgement Ack(0)
    # for epoch 0 arrives!
    # A modular version tag of v bits uses epoch mod 2^v.
    # Stale Ack(0) falsely matches the current epoch D_sup whenever 2^v divides D_sup
    # (or for some k in 1..D_sup if a stale ack from any earlier epoch collides with current!).
    # Therefore, to guarantee ZERO false discharges for ANY number of in-flight supersessions
    # 1 <= k <= D_sup, we need 2^v > D_sup  <=>  v >= ceil(log2(D_sup + 1)) bits!
    print("  Max in-flight supersessions D_sup | Unversioned (0b) | 1-bit Alt (mod 2) | Min Safe Version Bits ceil(log2(D_sup+1))")
    for D_sup in range(1, 8):
        # Test whether an adversary sending a stale ack from epoch 0 after k in 1..D_sup supersessions
        # can trigger a false discharge under v-bit modular epoch tagging:
        def safe_for_bits(v_bits: int) -> bool:
            mod = 1 << v_bits
            # Current epoch is k (1 <= k <= D_sup); stale ack carries epoch 0 mod 2^v
            return all((k % mod) != 0 for k in range(1, D_sup + 1))

        unver_ok = safe_for_bits(0)
        onebit_ok = safe_for_bits(1)
        min_v = next(v for v in range(0, 10) if safe_for_bits(v))
        exact_formula = math.ceil(math.log2(D_sup + 1))
        print(
            f"  {D_sup:33d} | {'SAFE' if unver_ok else 'FAIL':16s} | "
            f"{'SAFE' if onebit_ok else 'FAIL':17s} | {min_v} bits (exact formula = {exact_formula})"
        )
        assert not unver_ok
        assert onebit_ok == (D_sup == 1)
        assert min_v == exact_formula

    print("  [PASS] Unversioned handlers ALWAYS fail on a single stale ack; 1-bit tags survive D_sup=1")
    print("         yet fail at D_sup=2 (mod-2 wraparound!); exact delay-safe version budget is ceil(log2(D_sup+1)) bits!\n")


def main() -> None:
    part1_two_by_two_matrix()
    part2_parity_detection_vs_correction()
    part3_stale_ack_and_version_bits()
    print("ALL WAVE 3 TARGET C (B21) PEER-CUT SCRUB, PARITY-COLLISION & STALE-ACK CHECKS PASSED.")


if __name__ == "__main__":
    main()
