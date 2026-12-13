#!/usr/bin/env python3
"""
Standalone verification runner for the Two Laws & Constructive Idealism Program.

Default run executes:
  - Paper 2 operational geometry (9 scripts)
  - Paper 2 core verification suite (7 scripts)
  - Paper 2 public ledger capacity unit tests
  - Paper 3 horizon turnstile verification suite (16 scripts)

Optional flags:
  --geometry-only   Run just the 9 standard-library Paper 2 operational geometry scripts
  --agda            Also type-check all 13 --safe --without-K Agda modules (requires `agda` on PATH)
  --include-lemmas  Also run the Astra & Gemini independent Lemma A-C audit scripts (several minutes)
"""

from __future__ import annotations

import argparse
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent

GEOMETRY_SCRIPTS: list[tuple[str, Path]] = [
    ("Paper 2 | check_jet_tower", ROOT / "verification/paper2_cohesive_pilot/check_jet_tower.py"),
    ("Paper 2 | verify_records", ROOT / "verification/paper2_cohesive_pilot/verify_records.py"),
    ("Paper 2 | check_smooth", ROOT / "verification/paper2_cohesive_pilot/check_smooth.py"),
    ("Paper 2 | verify_calibration", ROOT / "verification/paper2_chart_free/verify_calibration.py"),
    ("Paper 2 | check_obstructions", ROOT / "verification/paper2_chart_free/check_obstructions.py"),
    ("Paper 2 | verify_radar", ROOT / "verification/paper2_chart_free/verify_radar.py"),
    ("Paper 2 | holonomy", ROOT / "verification/paper2_curvature/holonomy.py"),
    ("Paper 2 | ranges", ROOT / "verification/paper2_curvature/ranges.py"),
    ("Paper 2 | motion", ROOT / "verification/paper2_curvature/motion.py"),
]

CORE_SCRIPTS: list[tuple[str, Path]] = [
    *GEOMETRY_SCRIPTS,
    # Paper 2: Parity selection, continuum, gauge freeze-out, and critical points
    ("Paper 2 | signature_lattice", ROOT / "verification/paper2_parity_and_continuum/signature_lattice.py"),
    ("Paper 2 | algebra_tomography", ROOT / "verification/paper2_parity_and_continuum/algebra_tomography.py"),
    ("Paper 2 | parity_tournament", ROOT / "verification/paper2_parity_and_continuum/parity_tournament.py"),
    ("Paper 2 | exhaustiveness_audit", ROOT / "verification/paper2_parity_and_continuum/exhaustiveness_audit.py"),
    ("Paper 2 | gauge_selection_audit", ROOT / "verification/paper2_parity_and_continuum/gauge_selection_audit.py"),
    ("Paper 2 | m10_to_manifold_audit", ROOT / "verification/paper2_parity_and_continuum/m10_to_manifold_audit.py"),
    ("Paper 2 | critical_point_audit", ROOT / "verification/paper2_parity_and_continuum/critical_point_audit.py"),
    # Paper 2 companion: Public ledger capacity tests
    ("Paper 2 | ledger_capacity_tests", ROOT / "verification/paper2_public_ledger_capacity/tests/test_ledger_capacity.py"),
    # Paper 3: Legacy geometric proxies and independent area and decoder audits
    ("Paper 3 | derive_horizon_bit", ROOT / "verification/paper3_horizon_turnstile/derive_horizon_bit.py"),
    ("Paper 3 | verify_convergence", ROOT / "verification/paper3_horizon_turnstile/verify_convergence.py"),
    ("Paper 3 | verify_snr_cutoff", ROOT / "verification/paper3_horizon_turnstile/verify_snr_cutoff.py"),
    ("Paper 3 | causal_diamond_exact", ROOT / "verification/paper3_horizon_turnstile/causal_diamond_exact.py"),
    ("Paper 3 | verify_area_tail", ROOT / "verification/paper3_horizon_turnstile/verify_area_tail.py"),
    ("Paper 3 | verify_decoder", ROOT / "verification/paper3_horizon_turnstile/verify_decoder.py"),
    # Paper 3: Finite tidal readout, resource bounds and escaped records
    ("Paper 3 | verify_tidal_channel", ROOT / "verification/paper3_horizon_turnstile/verify_tidal_channel.py"),
    ("Paper 3 | verify_window_bound", ROOT / "verification/paper3_horizon_turnstile/verify_window_bound.py"),
    ("Paper 3 | verify_record_recovery", ROOT / "verification/paper3_horizon_turnstile/verify_record_recovery.py"),
    ("Paper 3 | verify_escaped_radiation", ROOT / "verification/paper3_horizon_turnstile/verify_escaped_radiation.py"),
    # Paper 3: Collection, horizon spectra and causal recovery windows
    ("Paper 3 | verify_collector", ROOT / "verification/paper3_horizon_turnstile/verify_collector.py"),
    ("Paper 3 | verify_rindler_spectrum", ROOT / "verification/paper3_horizon_turnstile/verify_rindler_spectrum.py"),
    ("Paper 3 | verify_curved_horizon", ROOT / "verification/paper3_horizon_turnstile/verify_curved_horizon.py"),
    ("Paper 3 | verify_horizon_cut", ROOT / "verification/paper3_horizon_turnstile/verify_horizon_cut.py"),
    ("Paper 3 | verify_schwarzschild_rate", ROOT / "verification/paper3_horizon_turnstile/verify_schwarzschild_rate.py"),
    ("Paper 3 | verify_causal_locality", ROOT / "verification/paper3_horizon_turnstile/verify_causal_locality.py"),
]

LEMMA_SCRIPTS: list[tuple[str, Path]] = [
    ("Audit (Astra) | lemma_a_frg", ROOT / "verification/paper2_parity_and_continuum/lemmas_astra/lemma_a_frg.py"),
    ("Audit (Astra) | lemma_b_simplicial", ROOT / "verification/paper2_parity_and_continuum/lemmas_astra/lemma_b_simplicial.py"),
    ("Audit (Astra) | lemma_c_unfoliated", ROOT / "verification/paper2_parity_and_continuum/lemmas_astra/lemma_c_unfoliated.py"),
    ("Audit (Gemini) | lemma_a_frg", ROOT / "verification/paper2_parity_and_continuum/lemmas_gemini/lemma_a_frg.py"),
    ("Audit (Gemini) | lemma_b_simplicial", ROOT / "verification/paper2_parity_and_continuum/lemmas_gemini/lemma_b_simplicial.py"),
    ("Audit (Gemini) | lemma_c_unfoliated", ROOT / "verification/paper2_parity_and_continuum/lemmas_gemini/lemma_c_unfoliated.py"),
]


def run_step(label: str, cmd: list[str], cwd: Path) -> tuple[bool, float, str]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        capture_output=True,
        text=True,
    )
    dt = time.perf_counter() - t0
    ok = proc.returncode == 0
    detail = ""
    if not ok:
        detail = (proc.stderr or proc.stdout or f"exit code {proc.returncode}").strip()
        detail = "\n".join(detail.splitlines()[-12:])
    return ok, dt, detail


def verify_agda() -> list[tuple[str, bool, float, str]]:
    agda_exe = shutil.which("agda")
    if not agda_exe:
        return [("Agda | executable check", False, 0.0, "`agda` not found on PATH (tested with Agda 2.8.0)")]
    agda_root = ROOT / "proofs/agda"
    modules = sorted((agda_root / "LawV2").glob("*.agda"))
    results = []
    for mod in modules:
        rel = mod.relative_to(agda_root)
        ok, dt, detail = run_step(f"Agda | {rel.as_posix()}", [agda_exe, str(rel)], cwd=agda_root)
        results.append((f"Agda | {rel.as_posix()}", ok, dt, detail))
    return results


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify the Two Laws & Constructive Idealism repository.")
    parser.add_argument("--geometry-only", action="store_true", help="Run the nine Paper 2 geometry checks only.")
    parser.add_argument("--agda", action="store_true", help="Also verify all 13 Agda LawV2 modules.")
    parser.add_argument("--include-lemmas", action="store_true", help="Also run Astra & Gemini Lemma A-C audit scripts.")
    args = parser.parse_args()
    if args.geometry_only and (args.agda or args.include_lemmas):
        parser.error("--geometry-only cannot be combined with --agda or --include-lemmas")

    results: list[tuple[str, bool, float, str]] = []

    if args.agda:
        print("=== Verifying Agda LawV2 Proofs (--safe --without-K) ===")
        for label, ok, dt, detail in verify_agda():
            status = "PASS" if ok else "FAIL"
            print(f"  [{status}] {label:<48} ({dt:5.2f}s)")
            if detail:
                print(f"         {detail}")
            results.append((label, ok, dt, detail))
        print()

    scripts = list(GEOMETRY_SCRIPTS if args.geometry_only else CORE_SCRIPTS)
    if args.include_lemmas:
        scripts.extend(LEMMA_SCRIPTS)

    print("=== Verifying Python Computational Suites ===")
    for label, script in scripts:
        if script.name.startswith("test_"):
            cmd = [sys.executable, "-m", "unittest", str(script.name)]
        else:
            cmd = [sys.executable, str(script.name)]
        ok, dt, detail = run_step(label, cmd, cwd=script.parent)
        status = "PASS" if ok else "FAIL"
        print(f"  [{status}] {label:<48} ({dt:5.2f}s)")
        if detail:
            print(f"         {detail}")
        results.append((label, ok, dt, detail))

    passed = sum(1 for _, ok, _, _ in results if ok)
    total = len(results)
    total_time = sum(dt for _, _, dt, _ in results)
    print(f"\nSummary: {passed}/{total} checks passed in {total_time:.2f}s.")
    return 0 if passed == total else 1


if __name__ == "__main__":
    raise SystemExit(main())
