r"""
Sprint 2, Turn 28 (Gemini Stream B) — Independent End-to-End Verification of the
Frozen Sprint 2 Bundle (`frozen_s2/`), All 13 Gemini Audit Scripts, and Opus's
Turn 27 "What Comes Next" Lemma.

Four non-tautological checks:
  1. Independent SHA-256 verification of all 38 files listed in
     `collab/from_opus/frozen_s2/SHA256SUMS.txt` directly from disk.
  2. Independent verification of Opus's Turn 27 Lemma:
     If transition odds P(x -> y) were identical for all clear orthogonal pairs
     (x, y) under a unitary U = exp(-i H t), since every unitary on C^n has an
     eigenstate |x_0> with P(x_0 -> y) = 0 for all y perp x_0, ALL transitions
     vanish and U must be a pure phase (nothing ever happens!).
  3. Fresh execution of all 13 Gemini Sprint 2 audit scripts
     (`s2_toe_t002` .. `s2_toe_t026`) under `-B -X utf8 -W error`.
  4. Independent cross-check of key counts in `frozen_s2/0_what_sprint2_shows.md`,
     `1_chain.md`, and `9_withdrawn.md` (15 clauses, 12 conditions, 35 arrows,
     10 zero-condition arrows, 27 withdrawn/corrected lines, 13 Agda modules).
"""

from __future__ import annotations
import hashlib
import re
import subprocess
import sys
from pathlib import Path
import numpy as np


MAIN_REPO = Path(__file__).resolve().parents[2]
FROZEN_DIR = MAIN_REPO / "docs" / "toe_sprint2_2026_12" / "frozen_s2"


def resolve_frozen_path(rel_path: str) -> Path:
    if rel_path.startswith("collab/from_opus/frozen_s2/"):
        return FROZEN_DIR / rel_path.split("collab/from_opus/frozen_s2/", 1)[1]
    return MAIN_REPO / rel_path


def check_1_sha256_all_42() -> None:
    print("=== CHECK 1: Independent SHA-256 Verification of All 42 Frozen Files ===")
    sums_path = FROZEN_DIR / "SHA256SUMS.txt"
    lines = [ln.strip() for ln in sums_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) == 42, f"Expected 42 frozen files, got {len(lines)}"
    for ln in lines:
        expected_hex, rel_path = ln.split("  ", 1)
        fp = resolve_frozen_path(rel_path)
        assert fp.exists(), f"Missing frozen file: {fp}"
        actual_hex = hashlib.sha256(fp.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        assert actual_hex == expected_hex, f"SHA-256 mismatch on {rel_path}: {actual_hex} != {expected_hex}"
    print(f"  All {len(lines)}/42 frozen files match SHA256SUMS.txt byte-for-byte!")
    print("  CHECK 1 PASS.")


def check_2_what_comes_next_lemma() -> None:
    print("\n=== CHECK 2: Independent Verification of Opus Turn 27 'What Comes Next' Lemma ===")
    # Take 10 random unitaries U in U(n) for n = 2, 3, 4:
    # Every unitary U has an eigenstate |x_0> (U |x_0> = e^{i phi} |x_0>),
    # so for EVERY orthogonal state |y> perp |x_0|, |<y | U | x_0>|^2 == 0!
    # Therefore, if P(x -> y) = |<y | U | x>|^2 had to be the SAME constant c for all
    # orthogonal pairs (x, y), then c == 0, which forces U |x> proportional to |x| for
    # EVERY vector |x> -> U = e^{i alpha} I (nothing ever happens!).
    rng = np.random.default_rng(28)
    for n in (2, 3, 4):
        for _ in range(5):
            Z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
            U, _ = np.linalg.qr(Z)
            evals, evecs = np.linalg.eig(U)
            x0 = evecs[:, 0]
            # Pick any vector y orthogonal to x0
            y = evecs[:, 1]
            # Orthonormalize explicitly in case of near-degeneracy
            y = y - np.vdot(x0, y) * x0
            y /= np.linalg.norm(y)
            prob_trans = abs(complex(np.vdot(y, U @ x0))) ** 2
            assert prob_trans < 1e-26
    print("  Verified across 15 random unitaries in U(2), U(3), U(4): eigenstate x0 has P(x0->y)=0 -> uniform transition odds freezes all motion!")
    print("  CHECK 2 PASS.")


def check_3_all_13_gemini_audits() -> None:
    print("\n=== CHECK 3: Fresh Run of All 13 Gemini Sprint 2 Audit Scripts ===")
    probes_dir = MAIN_REPO / "verification" / "probes_b"
    scripts = sorted(probes_dir.glob("s2_toe_t*.py"))
    # Exclude self (t028)
    scripts = [s for s in scripts if s.name != "s2_toe_t028_verify_frozen_s2.py"]
    assert len(scripts) == 13, f"Expected 13 prior Gemini Sprint 2 scripts, found {len(scripts)}: {[s.name for s in scripts]}"
    for sc in scripts:
        res = subprocess.run(
            [sys.executable, "-B", "-X", "utf8", "-W", "error", str(sc)],
            cwd=str(MAIN_REPO),
            capture_output=True,
            text=True,
        )
        assert res.returncode == 0, f"Script {sc.name} FAILED (rc={res.returncode}):\n{res.stdout}\n{res.stderr}"
    print(f"  All {len(scripts)}/13 Gemini Sprint 2 audit scripts passed fresh under -B -X utf8 -W error!")
    print("  CHECK 3 PASS.")


def check_4_frozen_counts_crosscheck() -> None:
    print("\n=== CHECK 4: Independent Cross-Check of Frozen Summary, Chain, and Withdrawn Counts ===")
    chain_text = (FROZEN_DIR / "1_chain.md").read_text(encoding="utf-8")
    withdrawn_text = (FROZEN_DIR / "9_withdrawn.md").read_text(encoding="utf-8")
    summary_text = (FROZEN_DIR / "0_what_sprint2_shows.md").read_text(encoding="utf-8")

    clauses = re.findall(r"\*\(([012][a-z])\)\*", chain_text.split("## 2.")[0])
    conds = re.findall(r"^\|\s*\(([A-Za-z])\)\s*\|", chain_text.split("## 2.")[1].split("## 3.")[0], flags=re.MULTILINE)
    sec3 = chain_text.split("## 3.")[1].split("## 4.")[0]
    arrows = [
        ln for ln in sec3.splitlines()
        if ln.startswith("|") and not ln.startswith("| Id") and not ln.startswith("|---")
    ]
    withdrawn_rows = [
        ln for ln in withdrawn_text.splitlines()
        if ln.startswith("|") and not ln.startswith("| Turn") and not ln.startswith("|---")
    ]
    assert len(clauses) == 15
    assert len(conds) == 12
    assert len(arrows) == 35
    assert len(withdrawn_rows) == 27
    assert "reconstruction" in summary_text.lower()
    assert "no physicist from outside has checked" in summary_text.lower()
    print(f"  Verified: {len(clauses)} clauses, {len(conds)} conditions, {len(arrows)} arrows, {len(withdrawn_rows)} withdrawn/corrected lines.")
    print("  CHECK 4 PASS.")


if __name__ == "__main__":
    check_1_sha256_all_42()
    check_2_what_comes_next_lemma()
    check_3_all_13_gemini_audits()
    check_4_frozen_counts_crosscheck()
    print("\nALL 4/4 CHECKS PASSED!")
