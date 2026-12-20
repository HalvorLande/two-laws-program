#!/usr/bin/env python3
"""
Tick 18 Closure Master Batch Replay — Gaps #1 & #2 + Common Key + Pivot A
Complete Milestone (Ticks 0-18: A31-A47 & B31-B49).

Independently verifies in a clean isolated scratch mirror under collab/_tmp_g1g2_master_replay:
  - All 20 Stream A safe Agda modules (A31-A47), zero postulates, zero .agdai written to StreamA/
  - All 19 Stream B safe Agda modules (B31-B49), zero postulates
  - All 17 Stream A Python verification scripts (verify_a31.py .. verify_a47.py)
  - All 19 Stream B Python verification probes (B31-B49)
  Total: 39 Agda + 36 Python = 75 pilot targets!

Also verifies:
  - Backwards-compatible 41-entry Tick 10 prefix digest (0c8445be4b05068b...)
  - Backwards-compatible 49-entry Tick 12 prefix digest (80f27097f60ef40e...)
  - Backwards-compatible 67-entry Tick 16 prefix digest (9b02ed3847373974...)
  - Frozen 88/88 Grand Campaign manifest (campaign_2026-12-19_88.sha256, 17eecf08...) intact
  - Deterministic combined SHA-256 digest of all 75 Gaps #1/#2 pilot source files!

Replay command:
  python -B -X utf8 verification/probes_b/replay_g1g2_common_key.py
"""
from __future__ import annotations

import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import time

REPO = Path(__file__).resolve().parents[2]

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

STREAM_A_PY_T10 = [
    "verification/probes_a/verify_a31.py",
    "verification/probes_a/verify_a32.py",
    "verification/probes_a/verify_a33.py",
    "verification/probes_a/verify_a34.py",
    "verification/probes_a/verify_a35.py",
    "verification/probes_a/verify_a36.py",
    "verification/probes_a/verify_a37.py",
    "verification/probes_a/verify_a38.py",
    "verification/probes_a/verify_a39.py",
]

STREAM_A_PY_T12_ADD = [
    "verification/probes_a/verify_a40.py",
    "verification/probes_a/verify_a41.py",
]

STREAM_A_PY_T16_ADD = [
    "verification/probes_a/verify_a42.py",
    "verification/probes_a/verify_a43.py",
    "verification/probes_a/verify_a44.py",
    "verification/probes_a/verify_a45.py",
]

STREAM_A_PY_T18_ADD = [
    "verification/probes_a/verify_a46.py",
    "verification/probes_a/verify_a47.py",
]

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

EXPECTED_88_MANIFEST_SHA = "17eecf081f0a9806e8b035822a9962c322c620907356f952874f67040805893b"
EXPECTED_41_PREFIX_SHA = "0c8445be4b05068b49c6fabf95645063709657404e6c4c6cda0153d512282cf3"
EXPECTED_49_PREFIX_SHA = "80f27097f60ef40eb4e692e1438331c66a00934856c91093b0bcd1f7dfd8b643"
EXPECTED_67_PREFIX_SHA = "9b02ed384737397424fa2032e959aee5c88b7ae0e646317274888b12e5721cb1"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()


def combined_digest(rel_paths: list[str]) -> str:
    h = hashlib.sha256()
    for rel in rel_paths:
        p = REPO / rel
        assert p.exists(), f"Missing target: {rel}"
        h.update(f"{sha256_file(p)}  {rel}\n".encode("utf-8"))
    return h.hexdigest()


def verify_frozen_88_manifest() -> None:
    manifest = REPO / "verification/paper2_geometry_origin/campaign_2026-12-19_88.sha256"
    actual_manifest_sha = sha256_file(manifest)
    assert actual_manifest_sha == EXPECTED_88_MANIFEST_SHA, (
        f"88-manifest SHA mismatch: {actual_manifest_sha} != {EXPECTED_88_MANIFEST_SHA}"
    )
    lines = [ln.strip() for ln in manifest.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) == 88, f"Expected 88 entries, got {len(lines)}"
    for ln in lines:
        expected_hash, rel_path = ln.split(None, 1)
        rel_path = rel_path.lstrip("*")
        fpath = REPO / rel_path
        assert fpath.exists(), f"Missing frozen file: {rel_path}"
        got = sha256_file(fpath)
        assert got == expected_hash, f"Frozen file modified: {rel_path} ({got} != {expected_hash})"
    print(f"[OK] Frozen 88/88 Grand Campaign archive verified intact (manifest SHA-256: {actual_manifest_sha[:16]}...).")


def main() -> None:
    t0 = time.time()
    all_a_agda_t12 = STREAM_A_AGDA_T10 + STREAM_A_AGDA_T12_ADD
    all_b_agda_t12 = STREAM_B_AGDA_T10 + STREAM_B_AGDA_T12_ADD
    all_a_py_t12 = STREAM_A_PY_T10 + STREAM_A_PY_T12_ADD
    all_b_py_t12 = STREAM_B_PY_T10 + STREAM_B_PY_T12_ADD

    all_a_agda_t16 = all_a_agda_t12 + STREAM_A_AGDA_T16_ADD
    all_b_agda_t16 = all_b_agda_t12 + STREAM_B_AGDA_T16_ADD
    all_a_py_t16 = all_a_py_t12 + STREAM_A_PY_T16_ADD
    all_b_py_t16 = all_b_py_t12 + STREAM_B_PY_T16_ADD

    all_a_agda = all_a_agda_t16 + STREAM_A_AGDA_T18_ADD
    all_b_agda = all_b_agda_t16 + STREAM_B_AGDA_T18_ADD
    all_a_py = all_a_py_t16 + STREAM_A_PY_T18_ADD
    all_b_py = all_b_py_t16 + STREAM_B_PY_T18_ADD

    assert len(all_a_agda) == 20 and len(all_b_agda) == 19
    assert len(all_a_py) == 17 and len(all_b_py) == 19
    all_agda = all_a_agda + all_b_agda
    all_py = all_a_py + all_b_py
    all_75 = all_agda + all_py
    assert len(all_75) == 75 and len(set(all_75)) == 75

    # 1. Verify frozen 88/88 archive untouched + Tick 10 (41), Tick 12 (49), Tick 16 (67) prefix digests intact!
    verify_frozen_88_manifest()
    t10_41 = STREAM_A_AGDA_T10 + STREAM_B_AGDA_T10 + STREAM_A_PY_T10 + STREAM_B_PY_T10
    got_41 = combined_digest(t10_41)
    assert got_41 == EXPECTED_41_PREFIX_SHA, f"41-prefix digest drifted: {got_41}"
    print(f"[OK] Tick 10 41-entry prefix digest verified intact: {got_41[:16]}...")

    t12_49 = all_a_agda_t12 + all_b_agda_t12 + all_a_py_t12 + all_b_py_t12
    got_49 = combined_digest(t12_49)
    assert got_49 == EXPECTED_49_PREFIX_SHA, f"49-prefix digest drifted: {got_49}"
    print(f"[OK] Tick 12 49-entry prefix digest verified intact: {got_49[:16]}...")

    t16_67 = all_a_agda_t16 + all_b_agda_t16 + all_a_py_t16 + all_b_py_t16
    got_67 = combined_digest(t16_67)
    assert got_67 == EXPECTED_67_PREFIX_SHA, f"67-prefix digest drifted: {got_67}"
    print(f"[OK] Tick 16 67-entry prefix digest verified intact: {got_67[:16]}...")

    # 2. Compute deterministic combined SHA-256 across all 75 pilot source files
    sha_75 = combined_digest(all_75)

    # 3. Prepare clean isolated Agda source mirror under collab/_tmp_g1g2_master_replay
    tmp = REPO / "collab/_tmp_g1g2_master_replay"
    if tmp.exists():
        shutil.rmtree(tmp)
    tmp.mkdir(parents=True)
    try:
        for sub in ("Wall1", "LawV2", "StreamA", "SelectionDepth"):
            src = REPO / "proofs/agda" / sub
            dst = tmp / sub
            dst.mkdir(parents=True, exist_ok=True)
            for f in src.glob("*.agda"):
                shutil.copy2(f, dst / f.name)

        # 4. Replay all 39 Agda modules in strict isolation
        print(f"=== Replaying {len(all_agda)} Safe Agda Modules (20 Stream A + 19 Stream B) ===")
        for idx, rel in enumerate(all_agda, 1):
            rel_in_agda = rel.replace("proofs/agda/", "")
            target = tmp / rel_in_agda
            cmd = [
                "agda",
                "--transliterate",
                "--ignore-interfaces",
                "--safe",
                "--without-K",
                "--no-libraries",
                "-i",
                str(tmp),
                str(target),
            ]
            proc = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace")
            if proc.returncode != 0:
                print(f"[FAIL] ({idx}/{len(all_agda)}) {rel}\n{proc.stdout}\n{proc.stderr}")
                sys.exit(1)
            print(f"  [PASS {idx:2d}/{len(all_agda)}] {rel}")
    finally:
        if tmp.exists():
            shutil.rmtree(tmp)

    # 5. Replay all 36 Python verification scripts
    print(f"\n=== Replaying {len(all_py)} Python Verification Probes (17 Stream A + 19 Stream B) ===")
    for idx, rel in enumerate(all_py, 1):
        cmd = [sys.executable, "-B", "-X", "utf8", str(REPO / rel)]
        proc = subprocess.run(cmd, cwd=str(REPO), capture_output=True, text=True, encoding="utf-8", errors="replace")
        if proc.returncode != 0:
            print(f"[FAIL] ({idx}/{len(all_py)}) {rel}\n{proc.stdout}\n{proc.stderr}")
            sys.exit(1)
        print(f"  [PASS {idx:2d}/{len(all_py)}] {rel}")

    dt = time.time() - t0
    print("\n========================================================================")
    print(f"MASTER REPLAY PASSED: 75/75 (39 Agda + 36 Python) in {dt:.1f}s!")
    print(f"Tick 10 41-entry prefix SHA-256: {got_41}")
    print(f"Tick 12 49-entry prefix SHA-256: {got_49}")
    print(f"Tick 16 67-entry prefix SHA-256: {got_67}")
    print(f"Tick 18 75-entry full   SHA-256: {sha_75}")
    print("Frozen 88/88 archive: INTACT (17eecf081f0a9806...).")
    print("========================================================================")


if __name__ == "__main__":
    main()
