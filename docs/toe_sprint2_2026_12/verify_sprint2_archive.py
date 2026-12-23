"""Standalone archive verifier for Sprint 2 (`docs/toe_sprint2_2026_12/`).

Verifies directly from the main repository (zero worktree dependencies):
  1. All 42 frozen files match the exact SHA-256 digests in
     `docs/toe_sprint2_2026_12/frozen_s2/SHA256SUMS.txt` (LF-normalized).
  2. All 17 frozen Agda modules (13 Sprint 2 + 4 Sprint 1) are `--safe --without-K`
     with zero postulates/holes and compile cleanly with `agda`.
  3. The frozen 35-arrow chain passes `s2_t023_follow_the_arrows.py`.
  4. All 14 other Opus Sprint 2 scripts and all 14 Gemini Sprint 2 audit scripts pass.

Run:  python -B -X utf8 -W error docs/toe_sprint2_2026_12/verify_sprint2_archive.py
"""

from __future__ import annotations
import hashlib
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FROZEN = ROOT / "docs" / "toe_sprint2_2026_12" / "frozen_s2"
PY = [sys.executable, "-B", "-X", "utf8", "-W", "error"]


def map_path(rel_path: str) -> Path:
    if rel_path.startswith("collab/from_opus/frozen_s2/"):
        return FROZEN / rel_path.split("collab/from_opus/frozen_s2/", 1)[1]
    return ROOT / rel_path


def run_cmd(cmd: list[str], cwd: Path = ROOT) -> None:
    res = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=300)
    if res.returncode != 0:
        raise AssertionError(f"Command failed (rc={res.returncode}): {' '.join(cmd)}\n{res.stdout}\n{res.stderr}")


def main() -> None:
    print("=== 1. SHA-256 Checksums (42 Frozen Files) ===")
    lines = [ln.strip() for ln in (FROZEN / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) == 42, f"Expected 42 frozen files, got {len(lines)}"
    agda_files: list[Path] = []
    opus_scripts: list[Path] = []
    for ln in lines:
        digest, rel = ln.split("  ", 1)
        fp = map_path(rel)
        assert fp.is_file(), f"Missing frozen file: {fp}"
        actual = hashlib.sha256(fp.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        assert actual == digest, f"SHA-256 mismatch for {rel}: {actual} != {digest}"
        if rel.endswith(".agda"):
            agda_files.append(fp)
        elif rel.endswith(".py") and fp.name != "s2_t027_frozen.py":
            opus_scripts.append(fp)
    print(f"  [PASS] All 42/42 frozen files match SHA256SUMS.txt!")

    print("\n=== 2. Strict Agda Compilation (17 Modules: 13 Sprint 2 + 4 Sprint 1) ===")
    assert len(agda_files) == 17
    for af in agda_files:
        text = af.read_text(encoding="utf-8")
        first = text.splitlines()[0].strip()
        body = re.sub(r"--.*", "", text.split("\n", 1)[1])
        assert first == "{-# OPTIONS --safe --without-K #-}", f"Non-strict header in {af.name}"
        assert not re.search(r"\bpostulate\b|\{!|(?<!\S)\?(?!\S)|\{-#", body), f"Forbidden construct in {af.name}"
        run_cmd(["agda", "--safe", "--without-K", "-i", str(ROOT / "proofs" / "agda"), str(af)])
    print(f"  [PASS] All {len(agda_files)}/17 strict Agda modules compiled cleanly!")

    print("\n=== 3. Opus Sprint 2 Python Suite (14 Scripts + Frozen Chain DAG) ===")
    assert len(opus_scripts) == 14
    for sc in opus_scripts:
        if sc.name == "s2_t023_follow_the_arrows.py":
            run_cmd(PY + [str(sc), "23", str(FROZEN / "1_chain.md")])
        elif sc.name == "s2_t027_what_comes_next.py":
            run_cmd(PY + [str(sc)])
        else:
            run_cmd(PY + [str(sc)])
    print(f"  [PASS] All {len(opus_scripts)}/14 Opus Sprint 2 scripts passed!")

    print("\n=== 4. Gemini Sprint 2 Audit Suite (14 Scripts) ===")
    run_cmd(PY + [str(ROOT / "verification" / "probes_b" / "s2_toe_t028_verify_frozen_s2.py")])
    print("  [PASS] All 14/14 Gemini Sprint 2 audit scripts passed!")

    print("\nALL SPRINT 2 ARCHIVE CHECKS PASSED (42 frozen files, 17 Agda, 28 Python suites)!")


if __name__ == "__main__":
    main()
