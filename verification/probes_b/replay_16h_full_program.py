#!/usr/bin/env python3
"""Master Full-Program Isolated Batch Replay — 16-Hour Dual-Agent Research Program.

Covers ALL 121 distinct verified targets produced across Ticks 0-29:
  - Phase 1 + Pivot A (Gaps #1 & #2 + Common Key + C-vs-R QM): 75 targets (c81c3043...)
  - Overflow Gap 3A (R vs. R + alpha R^2 Cauchy Memory):       14 targets (75cc383e...)
  - Overflow Gap 3B (Gravitational Coupling & Modular Shells):  12 targets (92f22cd7...)
  - Overflow Gap 4  (Conditional 3+1 Spacetime Structure):      20 targets (e0742fb3...)
  Total = 121 targets (62 safe Agda modules + 59 Python probes)!

Also independently verifies:
  - Frozen 88/88 Grand Campaign archive (17eecf08...) untouched
  - Frozen 19/19 Q1+Q2 Sprint archive (a62af2b2...) untouched
  - All intermediate prefix digests (41, 49, 67, 75, 14, 12, 20) and combined 121 master SHA-256
  - Zero postulates across all 62 safe Agda modules
  - Strict isolated compilation under collab/_tmp_16h_full_replay (zero .agdai
    written anywhere inside proofs/agda/) with --warning=error --safe --without-K
    --no-libraries --inversion-max-depth=150 and Python -W error!

Usage:
  python -B -X utf8 verification/probes_b/replay_16h_full_program.py --gap4-only
  python -B -X utf8 verification/probes_b/replay_16h_full_program.py --all
"""

from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

REPO = Path(__file__).resolve().parents[2]

# ---------------------------------------------------------------------------
# Frozen Pre-Campaign Archives
# ---------------------------------------------------------------------------

EXPECTED_88_MANIFEST_SHA = "17eecf081f0a9806e8b035822a9962c322c620907356f952874f67040805893b"
EXPECTED_19_Q1Q2_SHA = "a62af2b2179bc644f1a56226d0a6855a1bc7707e62a01c0137f9360fac671749"

FROZEN_19_Q1Q2 = [
    "proofs/agda/RecordGeometry/Delegation.agda",
    "proofs/agda/RecordGeometry/DynamicFrames.agda",
    "proofs/agda/RecordGeometry/ProbeIsolation.agda",
    "proofs/agda/Wall1/OpacityOrigin.agda",
    "proofs/agda/Wall1/BlindFrameComposition.agda",
    "proofs/agda/Wall1/LostBitExpansion.agda",
    "proofs/agda/Wall1/EquivariantCombinators.agda",
    "proofs/agda/Wall1/OrbitBlockImprimitivity.agda",
    "proofs/agda/Wall1/LockAndKeyUnification.agda",
    "verification/paper2_geometry_origin/verify_delegation.py",
    "verification/paper2_geometry_origin/verify_dynamic_frames.py",
    "verification/paper2_geometry_origin/verify_probe_isolation.py",
    "verification/probes_b/opacity_origin_firewall_and_caching_probe.py",
    "verification/probes_b/blind_frame_composition_and_grokking_cost_probe.py",
    "verification/probes_b/lost_bit_and_isolation_boundary_probe.py",
    "verification/probes_b/equivariant_combinators_and_graph_ablation_probe.py",
    "verification/probes_b/orbit_imprimitivity_and_cascade_economics_probe.py",
    "verification/probes_b/lock_and_key_unification_probe.py",
    "verification/probes_b/q1q2_premise_ablation_matrix_probe.py",
]

# ---------------------------------------------------------------------------
# 1. Phase 1 + Pivot A (75 Targets, c81c3043...)
# ---------------------------------------------------------------------------

STREAM_A_AGDA_T10 = [
    "proofs/agda/StreamA/ComparisonPort.agda",
    "proofs/agda/StreamA/ThreePorts.agda",
    "proofs/agda/StreamA/FlatDeadlines.agda",
    "proofs/agda/StreamA/CycleCounts.agda",
    "proofs/agda/StreamA/SharedMedium.agda",
    "proofs/agda/StreamA/CommonTickets.agda",
    "proofs/agda/StreamA/HandshakeBound.agda",
    "proofs/agda/StreamA/MarkedQuarter.agda",
    "proofs/agda/StreamA/AuditBets.agda",
    "proofs/agda/StreamA/PromotionAudit.agda",
    "proofs/agda/StreamA/RefinementBridge.agda",
    "proofs/agda/StreamA/EscrowExposure.agda",
]
STREAM_A_AGDA_T12_ADD = [
    "proofs/agda/StreamA/SweepWallet.agda",
    "proofs/agda/StreamA/BlockAudit.agda",
]
STREAM_A_AGDA_T16_ADD = [
    "proofs/agda/StreamA/SourceParity.agda",
    "proofs/agda/StreamA/NetworkDeficit.agda",
    "proofs/agda/StreamA/FundedTest.agda",
    "proofs/agda/StreamA/ResetCoverage.agda",
]
STREAM_A_AGDA_T18_ADD = [
    "proofs/agda/StreamA/BlindAudit.agda",
    "proofs/agda/StreamA/CovertService.agda",
]

STREAM_B_AGDA_T10 = [
    "proofs/agda/Wall1/EndogenousSymmetryBreak.agda",
    "proofs/agda/SelectionDepth/PeresMerminObstruction.agda",
    "proofs/agda/SelectionDepth/FiniteClockBellObstruction.agda",
    "proofs/agda/SelectionDepth/MicroHistoryRefinement.agda",
    "proofs/agda/SelectionDepth/PrefixFactorizationAndReset.agda",
    "proofs/agda/SelectionDepth/GlobalComplexCoherence.agda",
    "proofs/agda/SelectionDepth/WireActionAndSpectator.agda",
    "proofs/agda/SelectionDepth/ReceiptLedgerAudit.agda",
    "proofs/agda/SelectionDepth/OrbitPriceSymmetry.agda",
    "proofs/agda/SelectionDepth/CertificateSettlement.agda",
]
STREAM_B_AGDA_T12_ADD = [
    "proofs/agda/SelectionDepth/SweepPrecisionGrid.agda",
    "proofs/agda/SelectionDepth/SerialBudgetAndClearing.agda",
]
STREAM_B_AGDA_T16_ADD = [
    "proofs/agda/SelectionDepth/ObservationFeeBarrier.agda",
    "proofs/agda/SelectionDepth/RealFlagMonogamyAndDrift.agda",
    "proofs/agda/SelectionDepth/SingleRunNetworkMartingale.agda",
    "proofs/agda/SelectionDepth/TightNetworkAndLeakageBudget.agda",
    "proofs/agda/SelectionDepth/VectorSkewInversion.agda",
]
STREAM_B_AGDA_T18_ADD = [
    "proofs/agda/SelectionDepth/MatchedProbeAndCovarianceDefect.agda",
    "proofs/agda/SelectionDepth/DisagreementAndIndependenceBoundary.agda",
]

STREAM_A_PY_T10 = [f"verification/probes_a/verify_a{i}.py" for i in range(31, 40)]
STREAM_A_PY_T12_ADD = ["verification/probes_a/verify_a40.py", "verification/probes_a/verify_a41.py"]
STREAM_A_PY_T16_ADD = [f"verification/probes_a/verify_a{i}.py" for i in range(42, 46)]
STREAM_A_PY_T18_ADD = ["verification/probes_a/verify_a46.py", "verification/probes_a/verify_a47.py"]

STREAM_B_PY_T10 = [
    "verification/probes_b/gap1_gap2_kickoff_probe.py",
    "verification/probes_b/lp_reversibility_and_born_uniqueness_probe.py",
    "verification/probes_b/gap1_blocked_storage_and_gap2_clock_pump_probe.py",
    "verification/probes_b/micro_history_refinement_and_two_locus_contention_probe.py",
    "verification/probes_b/gap1_overtaking_causal_order_and_gap2_reset_witness_probe.py",
    "verification/probes_b/three_party_complex_coherence_and_gap1_nonaggregate_probe.py",
    "verification/probes_b/spectator_uniqueness_and_wire_symmetry_probe.py",
    "verification/probes_b/receipt_ledger_compression_and_diagonal_guard_probe.py",
    "verification/probes_b/orbit_price_dutch_book_and_refinement_probe.py",
    "verification/probes_b/shared_certificate_vs_rival_settlement_probe.py",
]
STREAM_B_PY_T12_ADD = [
    "verification/probes_b/slow_grid_precision_and_shadow_cost_probe.py",
    "verification/probes_b/heterogeneous_clearing_and_serial_pipeline_probe.py",
]
STREAM_B_PY_T16_ADD = [
    "verification/probes_b/recurring_observation_fee_and_public_record_probe.py",
    "verification/probes_b/real_flag_bus_drift_and_disturbance_probe.py",
    "verification/probes_b/single_run_renou_martingale_and_cut_probe.py",
    "verification/probes_b/tight_network_quota_and_leakage_probe.py",
    "verification/probes_b/skew_inversion_bob_sector_and_reference_audit_probe.py",
]
STREAM_B_PY_T18_ADD = [
    "verification/probes_b/matched_probe_sign_attack_and_covariance_probe.py",
    "verification/probes_b/disagreement_frontier_and_independence_audit_probe.py",
]

EXPECTED_41_SHA = "0c8445be4b05068b49c6fabf95645063709657404e6c4c6cda0153d512282cf3"
EXPECTED_49_SHA = "80f27097f60ef40eb4e692e1438331c66a00934856c91093b0bcd1f7dfd8b643"
EXPECTED_67_SHA = "9b02ed384737397424fa2032e959aee5c88b7ae0e646317274888b12e5721cb1"
EXPECTED_75_SHA = "c81c304393da9be7a0c12026da85f351a31257164876e4945d70cc33489929d9"

# ---------------------------------------------------------------------------
# 2. Overflow Gap 3A (14 Targets, 75cc383e...)
# ---------------------------------------------------------------------------

GAP3A_14 = [
    "proofs/agda/StreamA/ActivationBoundary.agda",
    "verification/probes_a/verify_a48.py",
    "proofs/agda/SelectionDepth/HigherDerivativeCauchyMemory.agda",
    "verification/probes_b/gap3a_r2_field_tensor_and_cauchy_memory_probe.py",
    "proofs/agda/StreamA/ScalarSlice.agda",
    "verification/probes_a/verify_a49.py",
    "proofs/agda/SelectionDepth/NonlinearStarobinskyPriorSample.agda",
    "verification/probes_b/gap3a_nonlinear_flrw_periodic_and_prior_sample_probe.py",
    "proofs/agda/StreamA/DelayBudget.agda",
    "verification/probes_a/verify_a50.py",
    "proofs/agda/SelectionDepth/NoisyPresentSlicePacking.agda",
    "verification/probes_b/gap3a_noisy_present_packing_and_spatial_conditioning_probe.py",
    "proofs/agda/StreamA/NoisyRibbon.agda",
    "verification/probes_a/verify_a51.py",
]
EXPECTED_GAP3A_14_SHA = "75cc383ee455633b6df5390e52f988b695180171f299265688dc1980435b922e"

# ---------------------------------------------------------------------------
# 3. Overflow Gap 3B (12 Targets, 92f22cd7...)
# ---------------------------------------------------------------------------

GAP3B_12 = [
    "proofs/agda/SelectionDepth/ModularCouplingAndShellRatios.agda",
    "verification/probes_b/gap3b_coupling_rescaling_modular_shells_probe.py",
    "proofs/agda/StreamA/ShellBalance.agda",
    "verification/probes_a/verify_a52.py",
    "proofs/agda/SelectionDepth/LocalBoundarySlopeUniqueness.agda",
    "verification/probes_b/gap3b_birkhoff_chain_rule_and_additivity_probe.py",
    "proofs/agda/StreamA/RoundCut.agda",
    "verification/probes_a/verify_a53.py",
    "proofs/agda/SelectionDepth/MatchedProfileContactAndRegulator.agda",
    "verification/probes_b/gap3b_matched_profiles_and_regulator_closure_probe.py",
    "proofs/agda/StreamA/CutResolution.agda",
    "verification/probes_a/verify_a54.py",
]
EXPECTED_GAP3B_12_SHA = "92f22cd7af72cad9cf73dbc8f555e4d654090080361d91a289ad385739832d64"

# ---------------------------------------------------------------------------
# 4. Overflow Gap 4 (20 Targets, e0742fb3...)
# ---------------------------------------------------------------------------

GAP4_20 = [
    "proofs/agda/SelectionDepth/DimensionOrderAndTolerance.agda",
    "verification/probes_b/gap4_dimension_schedule_tolerance_and_memory_probe.py",
    "proofs/agda/StreamA/CompassOrbit.agda",
    "verification/probes_a/verify_a55.py",
    "proofs/agda/SelectionDepth/ApproximateCovarianceAndConjugation.agda",
    "verification/probes_b/gap4_approx_covariance_kernel_leakage_and_routing_probe.py",
    "proofs/agda/StreamA/SignatureReplay.agda",
    "verification/probes_a/verify_a56.py",
    "proofs/agda/SelectionDepth/LocalConstraintAndSignatureBridge.agda",
    "verification/probes_b/gap4_local_constraint_vs_spectral_filter_and_bridge_probe.py",
    "proofs/agda/StreamA/PhysicalModeBridge.agda",
    "verification/probes_a/verify_a57.py",
    "proofs/agda/SelectionDepth/EchoTwinsAndInternalChannels.agda",
    "verification/probes_b/gap4_echo_twins_internal_channels_and_prony_probe.py",
    "proofs/agda/StreamA/EchoAndRangeMargins.agda",
    "verification/probes_a/verify_a58.py",
    "proofs/agda/SelectionDepth/SixReturnClosureAndMetricCheck.agda",
    "verification/probes_b/gap4_six_return_closure_and_metric_certification_probe.py",
    "proofs/agda/StreamA/CurvedRanging.agda",
    "verification/probes_a/verify_a59.py",
]
EXPECTED_GAP4_20_SHA = "e0742fb34d1f1878d0554b431198a36af00a3b9ba94d414ccb7585d0aa2e7c41"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()


def combined_digest(rel_paths: list[str]) -> str:
    h = hashlib.sha256()
    for rel in rel_paths:
        p = REPO / rel
        assert p.is_file(), f"Missing target: {rel}"
        h.update(f"{sha256_file(p)}  {rel}\n".encode("utf-8"))
    return h.hexdigest()


def check_no_postulates(rel_path: str) -> None:
    text = (REPO / rel_path).read_text(encoding="utf-8")
    cleaned = "\n".join(line.split("--", 1)[0] for line in text.splitlines())
    if re.search(r"\bpostulate\b", cleaned):
        raise AssertionError(f"Postulate keyword found in {rel_path}")


def verify_frozen_archives() -> None:
    # 88/88 Grand Campaign archive
    manifest = REPO / "verification/paper2_geometry_origin/campaign_2026-12-19_88.sha256"
    actual_88 = sha256_file(manifest)
    assert actual_88 == EXPECTED_88_MANIFEST_SHA, f"88-manifest mismatch: {actual_88}"
    lines = [ln.strip() for ln in manifest.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) == 88
    for ln in lines:
        expected_hash, rel_path = ln.split(None, 1)
        rel_path = rel_path.lstrip("*")
        got = sha256_file(REPO / rel_path)
        assert got == expected_hash, f"Frozen 88 file modified: {rel_path}"
    print(f"[OK] Frozen 88/88 Grand Campaign archive intact: {actual_88}")

    # 19/19 Q1+Q2 archive
    actual_19 = combined_digest(FROZEN_19_Q1Q2)
    assert actual_19 == EXPECTED_19_Q1Q2_SHA, f"19-Q1Q2 mismatch: {actual_19}"
    print(f"[OK] Frozen 19/19 Q1+Q2 Sprint archive intact:   {actual_19}")


def build_phase1_75() -> list[str]:
    a_agda_t12 = STREAM_A_AGDA_T10 + STREAM_A_AGDA_T12_ADD
    b_agda_t12 = STREAM_B_AGDA_T10 + STREAM_B_AGDA_T12_ADD
    a_py_t12 = STREAM_A_PY_T10 + STREAM_A_PY_T12_ADD
    b_py_t12 = STREAM_B_PY_T10 + STREAM_B_PY_T12_ADD

    a_agda_t16 = a_agda_t12 + STREAM_A_AGDA_T16_ADD
    b_agda_t16 = b_agda_t12 + STREAM_B_AGDA_T16_ADD
    a_py_t16 = a_py_t12 + STREAM_A_PY_T16_ADD
    b_py_t16 = b_py_t12 + STREAM_B_PY_T16_ADD

    a_agda_75 = a_agda_t16 + STREAM_A_AGDA_T18_ADD
    b_agda_75 = b_agda_t16 + STREAM_B_AGDA_T18_ADD
    a_py_75 = a_py_t16 + STREAM_A_PY_T18_ADD
    b_py_75 = b_py_t16 + STREAM_B_PY_T18_ADD

    t10_41 = STREAM_A_AGDA_T10 + STREAM_B_AGDA_T10 + STREAM_A_PY_T10 + STREAM_B_PY_T10
    t12_49 = a_agda_t12 + b_agda_t12 + a_py_t12 + b_py_t12
    t16_67 = a_agda_t16 + b_agda_t16 + a_py_t16 + b_py_t16
    t18_75 = a_agda_75 + b_agda_75 + a_py_75 + b_py_75

    assert combined_digest(t10_41) == EXPECTED_41_SHA
    assert combined_digest(t12_49) == EXPECTED_49_SHA
    assert combined_digest(t16_67) == EXPECTED_67_SHA
    assert combined_digest(t18_75) == EXPECTED_75_SHA
    print(f"[OK] Phase-1+Pivot-A prefixes intact: 41={EXPECTED_41_SHA[:12]}.. 49={EXPECTED_49_SHA[:12]}.. 67={EXPECTED_67_SHA[:12]}.. 75={EXPECTED_75_SHA}")
    return t18_75


def verify_supplement_digests() -> list[str]:
    d3a = combined_digest(GAP3A_14)
    assert d3a == EXPECTED_GAP3A_14_SHA, f"Gap 3A 14-target digest mismatch: {d3a}"
    print(f"[OK] Gap 3A 14-target digest intact: {d3a}")

    d3b = combined_digest(GAP3B_12)
    assert d3b == EXPECTED_GAP3B_12_SHA, f"Gap 3B 12-target digest mismatch: {d3b}"
    print(f"[OK] Gap 3B 12-target digest intact: {d3b}")

    d4 = combined_digest(GAP4_20)
    assert d4 == EXPECTED_GAP4_20_SHA, f"Gap 4 20-target digest mismatch: {d4}"
    print(f"[OK] Gap 4  20-target digest intact: {d4}")
    return GAP3A_14 + GAP3B_12 + GAP4_20


def replay_targets(targets: list[str], label: str) -> None:
    agda_targets = [t for t in targets if t.endswith(".agda")]
    py_targets = [t for t in targets if t.endswith(".py")]
    print(f"\n=== Replaying {label}: {len(agda_targets)} Agda + {len(py_targets)} Python = {len(targets)} targets ===")

    for rel in agda_targets:
        check_no_postulates(rel)
    print(f"[OK] Zero-postulate scan passed on all {len(agda_targets)} Agda modules.")

    tmp = REPO / "collab/_tmp_16h_full_replay"
    if tmp.exists():
        shutil.rmtree(tmp)
    tmp.mkdir(parents=True)
    t_start = time.time()
    try:
        for sub in ("Wall1", "LawV2", "StreamA", "SelectionDepth"):
            src = REPO / "proofs/agda" / sub
            dst = tmp / sub
            dst.mkdir(parents=True, exist_ok=True)
            for f in src.glob("*.agda"):
                shutil.copy2(f, dst / f.name)

        for idx, rel in enumerate(agda_targets, 1):
            sub_rel = Path(rel).relative_to("proofs/agda")
            target_file = tmp / sub_rel
            cmd = [
                "agda",
                "--transliterate",
                "--ignore-interfaces",
                "--warning=error",
                "--safe",
                "--without-K",
                "--no-libraries",
                "--inversion-max-depth=150",
                "-i",
                str(tmp),
                str(target_file),
            ]
            res = subprocess.run(cmd, cwd=str(REPO), capture_output=True, text=True, encoding="utf-8", errors="replace")
            if res.returncode != 0:
                print(f"[FAIL] Agda ({idx}/{len(agda_targets)}) {rel}\n{res.stdout}\n{res.stderr}")
                sys.exit(res.returncode)
            print(f"  [Agda {idx:2d}/{len(agda_targets)}] PASS: {rel}")

        for idx, rel in enumerate(py_targets, 1):
            cmd = [sys.executable, "-B", "-X", "utf8", "-W", "error", rel]
            res = subprocess.run(cmd, cwd=str(REPO), capture_output=True, text=True, encoding="utf-8", errors="replace")
            if res.returncode != 0:
                print(f"[FAIL] Python ({idx}/{len(py_targets)}) {rel}\n{res.stdout}\n{res.stderr}")
                sys.exit(res.returncode)
            print(f"  [Py   {idx:2d}/{len(py_targets)}] PASS: {rel}")
    finally:
        if tmp.exists():
            shutil.rmtree(tmp)

    elapsed = time.time() - t_start
    print(f"[PASS] {label}: {len(targets)}/{len(targets)} targets PASSED in {elapsed:.1f}s (ZERO Agda/Python warnings, ZERO postulates)!")


EXPECTED_MASTER_121_SHA = "7bc5158bcf67f42190e509fa46799c675796bd2e468625300fa9ab6a8661a84f"


def main() -> None:
    parser = argparse.ArgumentParser(description="16-Hour Full-Program Isolated Replay")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--gap4-only", action="store_true", help="Verify all digests + replay 20/20 Gap 4 targets")
    group.add_argument("--all", action="store_true", help="Verify all digests + replay ALL 121/121 16-hour targets")
    args = parser.parse_args()

    verify_frozen_archives()
    phase1_75 = build_phase1_75()
    supplements_46 = verify_supplement_digests()
    all_121 = phase1_75 + supplements_46
    assert len(all_121) == 121 and len(set(all_121)) == 121
    master_121_sha = combined_digest(all_121)
    assert master_121_sha == EXPECTED_MASTER_121_SHA, f"Master 121 SHA mismatch: {master_121_sha}"
    print(f"[OK] Combined 121-target 16-Hour Master SHA-256 verified: {master_121_sha}")

    if args.gap4_only:
        replay_targets(GAP4_20, "Gap 4 Conditional Freeze (20/20)")
    else:
        replay_targets(all_121, "Full 16-Hour Research Program (121/121)")


if __name__ == "__main__":
    main()
