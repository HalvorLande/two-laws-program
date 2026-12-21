"""
Tick 7 — Full Fresh Batch Verification Replay & Archive Integrity Audit
for the 4-Hour Q1+Q2 Research Program (2026-12-19, A28-A30 + B24-B30).

Checks performed from repository root:
  1. Zero-postulate scan on all 9 Q1+Q2 safe Agda modules.
  2. Fresh Agda replay (`--transliterate --ignore-interfaces --safe --without-K --no-libraries`)
     on all 9 Agda modules (with Stream A modules checked in byte-identical isolated temp copies
     under collab/ so proofs/agda/RecordGeometry/ is never touched!).
  3. Fresh Python replay (`python -B -X utf8`) on all 10 Q1+Q2 verification scripts.
  4. SHA-256 digest of all 19 Q1+Q2 sprint artifacts (and combined sprint digest).
  5. Independent verification of ALL 88/88 archived SHA-256 hashes in
     `verification/paper2_geometry_origin/campaign_2026-12-19_88.sha256` AND its manifest digest
     `17eecf081f0a9806e8b035822a9962c322c620907356f952874f67040805893b`.
"""

from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import List, Tuple

REPO_ROOT = Path(__file__).resolve().parents[2]

AGDA_MODULES: List[Tuple[str, str, bool]] = [
    # (label, rel_path, isolate_copy_in_collab)
    ("A28", "proofs/agda/RecordGeometry/Delegation.agda", True),
    ("A29", "proofs/agda/RecordGeometry/DynamicFrames.agda", True),
    ("A30", "proofs/agda/RecordGeometry/ProbeIsolation.agda", True),
    ("B24", "proofs/agda/Wall1/OpacityOrigin.agda", False),
    ("B25", "proofs/agda/Wall1/BlindFrameComposition.agda", False),
    ("B26", "proofs/agda/Wall1/LostBitExpansion.agda", False),
    ("B27", "proofs/agda/Wall1/EquivariantCombinators.agda", False),
    ("B28", "proofs/agda/Wall1/OrbitBlockImprimitivity.agda", False),
    ("B29", "proofs/agda/Wall1/LockAndKeyUnification.agda", False),
]

PYTHON_SCRIPTS: List[Tuple[str, str]] = [
    ("A28", "verification/paper2_geometry_origin/verify_delegation.py"),
    ("A29", "verification/paper2_geometry_origin/verify_dynamic_frames.py"),
    ("A30", "verification/paper2_geometry_origin/verify_probe_isolation.py"),
    ("B24", "verification/probes_b/opacity_origin_firewall_and_caching_probe.py"),
    ("B25", "verification/probes_b/blind_frame_composition_and_grokking_cost_probe.py"),
    ("B26", "verification/probes_b/lost_bit_and_isolation_boundary_probe.py"),
    ("B27", "verification/probes_b/equivariant_combinators_and_graph_ablation_probe.py"),
    ("B28", "verification/probes_b/orbit_imprimitivity_and_cascade_economics_probe.py"),
    ("B29", "verification/probes_b/lock_and_key_unification_probe.py"),
    ("B30", "verification/probes_b/q1q2_premise_ablation_matrix_probe.py"),
]

ARCHIVE_MANIFEST = REPO_ROOT / "verification/paper2_geometry_origin/campaign_2026-12-19_88.sha256"
EXPECTED_MANIFEST_SHA256 = "17eecf081f0a9806e8b035822a9962c322c620907356f952874f67040805893b"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def check_no_postulates(path: Path) -> None:
    text = path.read_text(encoding="utf-8")
    # Strip line comments (-- ...) before scanning for keyword 'postulate'
    cleaned = "\n".join(line.split("--", 1)[0] for line in text.splitlines())
    if re.search(r"\bpostulate\b", cleaned):
        raise AssertionError(f"Postulate found in {path}")


def run_agda_module(label: str, rel_path: str, isolate: bool) -> float:
    src = REPO_ROOT / rel_path
    assert src.is_file(), f"Missing Agda file: {src}"
    check_no_postulates(src)

    t0 = time.perf_counter()
    if isolate:
        # Copy into temp dir under collab/ matching module directory structure (RecordGeometry/...)
        parent_name = src.parent.name
        (REPO_ROOT / "collab").mkdir(exist_ok=True)  # git-ignored, so absent in a fresh clone
        tmp_root = Path(tempfile.mkdtemp(prefix=f"tick7-{label.lower()}-", dir=str(REPO_ROOT / "collab")))
        try:
            sub = tmp_root / parent_name
            sub.mkdir(parents=True, exist_ok=True)
            dst = sub / src.name
            shutil.copy2(src, dst)
            assert sha256_file(src) == sha256_file(dst), "Isolated copy hash mismatch"
            cmd = [
                "agda",
                "--transliterate",
                "--ignore-interfaces",
                "--safe",
                "--without-K",
                "--no-libraries",
                "-i",
                str(tmp_root),
                str(dst),
            ]
            proc = subprocess.run(cmd, cwd=str(REPO_ROOT), capture_output=True, text=True, encoding="utf-8", errors="replace")
            if proc.returncode != 0:
                raise RuntimeError(f"Agda {label} ({rel_path}) failed:\n{proc.stdout}\n{proc.stderr}")
        finally:
            shutil.rmtree(tmp_root, ignore_errors=True)
    else:
        cmd = [
            "agda",
            "--transliterate",
            "--ignore-interfaces",
            "--safe",
            "--without-K",
            "--no-libraries",
            "-i",
            "proofs/agda",
            rel_path,
        ]
        proc = subprocess.run(cmd, cwd=str(REPO_ROOT), capture_output=True, text=True, encoding="utf-8", errors="replace")
        if proc.returncode != 0:
            raise RuntimeError(f"Agda {label} ({rel_path}) failed:\n{proc.stdout}\n{proc.stderr}")
    return time.perf_counter() - t0


def run_python_script(label: str, rel_path: str) -> float:
    src = REPO_ROOT / rel_path
    assert src.is_file(), f"Missing Python script: {src}"
    t0 = time.perf_counter()
    cmd = [sys.executable, "-B", "-X", "utf8", rel_path]
    proc = subprocess.run(cmd, cwd=str(REPO_ROOT), capture_output=True, text=True, encoding="utf-8", errors="replace")
    if proc.returncode != 0:
        raise RuntimeError(f"Python {label} ({rel_path}) failed:\n{proc.stdout}\n{proc.stderr}")
    return time.perf_counter() - t0


def verify_archived_88_manifest() -> int:
    assert ARCHIVE_MANIFEST.is_file(), f"Missing archived manifest: {ARCHIVE_MANIFEST}"
    m_hash = sha256_file(ARCHIVE_MANIFEST)
    assert m_hash == EXPECTED_MANIFEST_SHA256, f"Manifest SHA-256 drift: {m_hash} != {EXPECTED_MANIFEST_SHA256}"

    lines = [ln.strip() for ln in ARCHIVE_MANIFEST.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) == 88, f"Expected 88 manifest entries, found {len(lines)}"
    for ln in lines:
        parts = ln.split()
        expected_hex = parts[0].lower()
        rel = parts[-1].lstrip("*")
        fpath = REPO_ROOT / rel
        assert fpath.is_file(), f"Archived file missing: {rel}"
        actual_hex = sha256_file(fpath).lower()
        assert actual_hex == expected_hex, f"Archived file hash drift: {rel} ({actual_hex} != {expected_hex})"
    return len(lines)


def main() -> None:
    print("=" * 90)
    print("TICK 7: FULL FRESH BATCH REPLAY (9 AGDA + 10 PYTHON = 19/19) & 88/88 ARCHIVE AUDIT")
    print("=" * 90)

    digest_lines: List[str] = []

    print("\n[1/3] Replaying all 9 Q1+Q2 Safe Agda Modules (zero postulates, --safe --without-K --no-libraries):")
    for label, rel, iso in AGDA_MODULES:
        dt = run_agda_module(label, rel, iso)
        h = sha256_file(REPO_ROOT / rel)
        digest_lines.append(f"{h}  {rel}")
        mode = "isolated" if iso else "in-tree "
        print(f"  PASS [{label}] ({mode}, {dt:5.2f}s) {rel}  [{h[:12]}]")

    print("\n[2/3] Replaying all 10 Q1+Q2 Python Verification Scripts (python -B -X utf8):")
    for label, rel in PYTHON_SCRIPTS:
        dt = run_python_script(label, rel)
        h = sha256_file(REPO_ROOT / rel)
        digest_lines.append(f"{h}  {rel}")
        print(f"  PASS [{label}] ({dt:5.2f}s) {rel}  [{h[:12]}]")

    sprint_digest = hashlib.sha256(("\n".join(digest_lines) + "\n").encode("utf-8")).hexdigest()
    print(f"\n  Q1+Q2 Sprint 19-File Combined SHA-256: {sprint_digest}")

    print("\n[3/3] Auditing Frozen 12-Hour Grand Campaign 88/88 Manifest:")
    n_arch = verify_archived_88_manifest()
    print(f"  PASS Manifest SHA-256 exact match: {EXPECTED_MANIFEST_SHA256}")
    print(f"  PASS All {n_arch}/88 archived source file hashes verified untouched!")

    print("\nALL 19/19 Q1+Q2 SPRINT CHECKS + 88/88 ARCHIVE INTEGRITY PASSED (EXIT 0).")


if __name__ == "__main__":
    main()
