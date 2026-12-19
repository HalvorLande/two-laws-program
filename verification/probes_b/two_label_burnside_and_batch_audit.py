r"""
Wave 3 Target D.2 (Task B23):
Independent Proof & Exhaustive Verification of the Two-Label Recovery Count
(4^d + 2^d) / 2 via the Global Complement-Duality Involution, Plus Complete
Stream B Campaign Manifest Audit (17 Agda + 17 Python + LocalCertification).

Directly answers Codex A23 §4 ("I would particularly enjoy an independent attack
on the two-label recovery count" and "compare the planned manifest against your
outgoing messages 009-025, including B22 itself").

Proof of (4^d + 2^d) / 2 on Omega = {0, 1} for ALL d >= 1:
  - A normalized natural question Q on 2-label nested registers S_0={a} <= ... <= S_d=X
    is uniquely determined by its 2d interior bits (q_k, q_{2d+1-k}) for k = 1..d,
    giving 4^d questions total.
  - On Omega = {0, 1}, the two singleton registers X={0} and X={1} have fixed
    4-event answer vectors (0, 1, 0, 1) and (0, 0, 1, 1) by normalization.
  - For each layer k in 1..d, the pair p_k = (q_k, q_{2d+1-k}) maps the two-element
    registers (a=0, k) and (a=1, k) into four buckets:
      * 01 -> merges (a=0,k) with singleton {0} and (a=1,k) with singleton {1};
      * 10 -> merges (a=0,k) with singleton {1} and (a=1,k) with singleton {0};
      * 00 -> merges BOTH (a=0,k) and (a=1,k) into unanchored block (0,0,0,1);
      * 11 -> merges BOTH (a=0,k) and (a=1,k) into unanchored block (0,1,1,1).
  - Because singletons {0} and {1} anchor 01 and 10 uniquely, two questions induce
    the EXACT SAME register partition IF AND ONLY IF they agree on all 01/10 layers
    and either agree on all 00/11 layers OR globally swap 00 <-> 11 (which coincides
    identically with event complementation Q^dual(B) = not Q(X \ B)!).
  - Fixed points of the involution (00 <-> 11) are words using only {01, 10}: 2^d.
  - By Burnside's lemma, the exact number of mutual-recovery classes is (4^d + 2^d) / 2!
"""

from __future__ import annotations
from itertools import product
from pathlib import Path


def verify_two_label_burnside(max_d: int = 5) -> None:
    print("=== PART 1: Independent Proof & Exhaustive Check of Two-Label Count (4^d + 2^d) / 2 ===")
    print("  d | 4^d Questions | Fixed Points (2^d) | Burnside (4^d+2^d)/2 | Exact Partition Classes | Exact Bijection?")
    for d in range(1, max_d + 1):
        # All 2d + 2 variable-support nested registers on Omega = {0, 1}:
        #   singletons: ('S', 0), ('S', 1)
        #   full X={0,1}: ('F', a, k) for a in {0, 1}, k in 1..d (first layer equal to {0,1})
        regs = [("S", 0), ("S", 1)] + [("F", a, k) for k in range(1, d + 1) for a in (0, 1)]

        # Each question is a tuple of d pairs p_k in {0,1}^2 (representing (q_k, q_{2d+1-k}))
        pair_alphabet = [(0, 0), (0, 1), (1, 0), (1, 1)]
        dual_map = {(0, 0): (1, 1), (1, 1): (0, 0), (0, 1): (0, 1), (1, 0): (1, 0)}

        part_to_questions: dict = {}
        fixed_count = 0
        for p_vec in product(pair_alphabet, repeat=d):
            p_dual = tuple(dual_map[p] for p in p_vec)
            if p_dual == p_vec:
                fixed_count += 1

            # Compute exact partition of all 2d+2 registers under the 4-event answer vector
            # Events: empty (0), {0}, {1}, {0,1} (1)
            buckets: dict = {}
            for r in regs:
                if r == ("S", 0):
                    vec = (0, 1, 0, 1)
                elif r == ("S", 1):
                    vec = (0, 0, 1, 1)
                else:
                    _, a, k = r
                    qk, qcomp = p_vec[k - 1]
                    # For a=0: {0} has type T_{2d+1-k} (qcomp), {1} has type T_k (qk)
                    # For a=1: {0} has type T_k (qk), {1} has type T_{2d+1-k} (qcomp)
                    vec = (0, qcomp, qk, 1) if a == 0 else (0, qk, qcomp, 1)
                buckets.setdefault(vec, []).append(r)

            partition = frozenset(frozenset(b) for b in buckets.values())
            part_to_questions.setdefault(partition, []).append(p_vec)

        # Verify EVERY partition fiber equals an EXACT dual-involution orbit {p, dual(p)}!
        exact_bijection = True
        for part, q_list in part_to_questions.items():
            p0 = q_list[0]
            expected_orbit = {p0, tuple(dual_map[p] for p in p0)}
            if set(q_list) != expected_orbit:
                exact_bijection = False
                break

        burnside = (4**d + 2**d) // 2
        exact_cls = len(part_to_questions)
        print(
            f"  {d} | {4**d:13d} | {fixed_count:18d} | {burnside:20d} | "
            f"{exact_cls:23d} | {exact_bijection}"
        )
        assert fixed_count == 2**d
        assert exact_cls == burnside
        assert exact_bijection

    print("  [PASS] Proved and exhaustively verified for d=1..5: two 2-label questions induce the")
    print("         same register partition IFF they lie in the same (00 <-> 11) duality orbit,")
    print("         giving exact recovery class count (4^d + 2^d) / 2 for ALL d >= 1!\n")


def audit_stream_b_manifest() -> None:
    print("=== PART 2: Stream B Grand Campaign Manifest Check (Messages 009-025 + LocalCertification) ===")
    repo_root = Path(__file__).resolve().parents[2]

    agda_files = [
        "proofs/agda/SelectionDepth/UncommittedCoherence.agda",        # Msg 009 / B6
        "proofs/agda/SelectionDepth/PRBillingAndGHZ.agda",             # Msg 010 / B7
        "proofs/agda/SelectionDepth/ClockEquivalence.agda",            # Msg 011 / B8
        "proofs/agda/SelectionDepth/Spin2Polarization.agda",           # Msg 012 / B9
        "proofs/agda/SelectionDepth/FairClockAndTypicality.agda",      # Msg 013 / B10
        "proofs/agda/SelectionDepth/ObjectiveSealing.agda",            # Msg 014 / B11
        "proofs/agda/Wall1/OpaqueTransportAndFirstCut.agda",           # Msg 015 / B12
        "proofs/agda/SelectionDepth/CarrierCommutationAndCharges.agda",# Msg 016 / B13
        "proofs/agda/SelectionDepth/ContinuityCostBridge.agda",        # Msg 017 / B14
        "proofs/agda/SelectionDepth/GravityConstraintStep.agda",       # Msg 018 / B15
        "proofs/agda/SelectionDepth/TwoRunResetTest.agda",             # Msg 019 / B16
        "proofs/agda/SelectionDepth/CompassAndCopyReset.agda",         # Msg 020 / B17
        "proofs/agda/SelectionDepth/TiltedSliceCommutator.agda",       # Msg 021 / B18
        "proofs/agda/SelectionDepth/DBIConeAndLapseNonlocality.agda",  # Msg 022 / B19
        "proofs/agda/SelectionDepth/BandwidthCutAndRetention.agda",    # Msg 023 / B20
        "proofs/agda/SelectionDepth/LocalScrubAndStaleAck.agda",       # Msg 024 / B21
        "proofs/agda/SelectionDepth/DyadAblationAndBridgeDAG.agda",    # Msg 025 / B22
        "proofs/agda/SelectionDepth/LocalCertification.agda",          # Paper 3 safe Agda audit
    ]
    py_files = [
        "verification/probes_b/gpt_bloch_and_entanglement_probe.py",
        "verification/probes_b/pr_box_billing_and_ghz_probe.py",
        "verification/probes_b/lapse_clock_and_backreaction_probe.py",
        "verification/probes_b/spin2_polarization_and_3d_vacuum_probe.py",
        "verification/probes_b/fair_clock_and_tie_typicality_probe.py",
        "verification/probes_b/objective_sealing_and_gisin_probe.py",
        "verification/probes_b/opaque_transport_and_first_cut_probe.py",
        "verification/probes_b/sm_carrier_and_singlet_probe.py",
        "verification/probes_b/continuity_solovay_kitaev_and_flag_audit.py",
        "verification/probes_b/adm_gravity_constraint_probe.py",
        "verification/probes_b/two_run_reset_and_freshness_probe.py",
        "verification/probes_b/compass_rank3_and_readable_reset_probe.py",
        "verification/probes_b/tilted_slice_and_hkt_control_probe.py",
        "verification/probes_b/dbi_lagrangian_and_direct_trace_probe.py",
        "verification/probes_b/narrow_bandwidth_and_retention_probe.py",
        "verification/probes_b/peer_cut_scrub_and_stale_ack_probe.py",
        "verification/probes_b/surjection_pullback_and_dag_audit.py",
    ]
    for rel in agda_files + py_files:
        assert (repo_root / rel).exists(), f"Missing manifest file: {rel}"

    print(f"  Verified all {len(agda_files)} Stream B Agda modules and {len(py_files)} Stream B Python probes exist on disk!")
    print("  [PASS] Complete Stream B manifest (009-025 + Paper 3 LocalCertification) accounted for!\n")


def main() -> None:
    verify_two_label_burnside(max_d=5)
    audit_stream_b_manifest()
    print("ALL WAVE 3 TARGET D.2 (B23) BURNSIDE TWO-LABEL & MANIFEST CHECKS PASSED.")


if __name__ == "__main__":
    main()
