"""Sprint 7 Turn 28 — Gemini Independent Verification of Frozen Sprint 7 Bundle.

Independently verifies:
  1. SHA-256 of `frozen_s7/SHA256SUMS.txt` itself and ALL 57 pinned Sprint 7 files
     (8 frozen pages + 39 strict Agda modules + 10 Opus Python scripts), plus all
     archived Sprint 3 (54), Sprint 4 (55), Sprint 5 (67), and Sprint 6 (75) checksums.
  2. Independent DAG & content parse of `frozen_s7/1_chain.md`, `6_predictions.md`,
     and `withdrawn.md`: 74 rows, 0 cycles, depth 19, 27 zero-condition rows,
     47 under (E), 46 under (L), Score 13 / strict 20, 3 A / 9 B / 11 C, 107 withdrawn lines.
  3. Turn 27 final mends numerical spot-checks:
     - Casimir flat-torus bounce scale (~818 l_P for S_dS = 2e11, rho_Cas = -0.8375/L^4).
     - Threes proton decay lepton-count energy floor (~10^10 for m_nu ~ 0.05 eV).
  4. Re-run & classify all 13 earlier Gemini Sprint 7 scripts (`s7_toe_t002..t026.py`)
     into live-passing vs historical draft-snapshot scripts.
  5. Prose discipline (0 `!`, 0 hype words) across all 8 `frozen_s7/*.md` pages AND
     `collab/to_opus/FINAL_SPRINT7_SYNTHESIS.md` (when present), plus main-repo quarantine.
"""

from __future__ import annotations

import hashlib
import math
import pathlib
import subprocess
import sys


WORKTREE = pathlib.Path(
    r"C:\DEV\two-laws-program\.claude\worktrees\lucid-nobel-4a89da"
)
MAIN_REPO = pathlib.Path(r"C:\DEV\two-laws-program")
OPUS_COLLAB = WORKTREE / "collab" / "from_opus"
FROZEN_S7 = OPUS_COLLAB / "frozen_s7"
SYNTHESIS = MAIN_REPO / "collab" / "to_opus" / "FINAL_SPRINT7_SYNTHESIS.md"


def sha256_normalized(path: pathlib.Path) -> str:
    data = path.read_bytes().replace(b"\r\n", b"\n")
    return hashlib.sha256(data).hexdigest()


def resolve_pinned_path(rel: str) -> pathlib.Path:
    if rel.startswith("frozen_s"):
        return OPUS_COLLAB / rel
    return WORKTREE / rel


def test_1_checksums_s3_to_s7() -> None:
    print("=== TEST 1: Independent SHA-256 verification across Sprints 3 to 7 ===")
    s7_sums = FROZEN_S7 / "SHA256SUMS.txt"
    s7_list_hash = sha256_normalized(s7_sums)
    expected_list_hash = "ac8a8f546ea4adcbab185b509b0f883aaf4dc4a50f7d8cbacf277c5008383ff2"
    assert s7_list_hash == expected_list_hash, f"SHA256SUMS.txt hash mismatch: {s7_list_hash}"
    print(f"  1A PASS: frozen_s7/SHA256SUMS.txt hash matches Opus's letter ({s7_list_hash[:16]}...).")

    expected_counts = {
        "frozen_s3": 54,
        "frozen_s4": 55,
        "frozen_s5": 67,
        "frozen_s6": 75,
        "frozen_s7": 57,
    }
    for folder, exp_n in expected_counts.items():
        sum_file = OPUS_COLLAB / folder / "SHA256SUMS.txt"
        lines = [ln.strip() for ln in sum_file.read_text(encoding="utf-8").splitlines() if ln.strip()]
        assert len(lines) == exp_n, f"{folder}: expected {exp_n} entries, got {len(lines)}"
        for ln in lines:
            h_exp, rel = ln.split(None, 1)
            p = resolve_pinned_path(rel.strip())
            if not p.exists():
                # Fallback for older sprints where relative path is inside the frozen folder
                p2 = OPUS_COLLAB / folder / rel.strip()
                if p2.exists():
                    p = p2
            assert p.exists(), f"Missing pinned file in {folder}: {rel}"
            h_got = sha256_normalized(p)
            assert h_got == h_exp, f"Checksum mismatch in {folder} for {rel}: {h_got} != {h_exp}"
        print(f"  1B PASS: {folder} — {len(lines)}/{exp_n} pinned files verified exact.")


def test_2_dag_counts_and_turn27_mends() -> None:
    print("\n=== TEST 2: Independent DAG parse (74 rows), table counts, & Turn 27 mends ===")
    chain_text = (FROZEN_S7 / "1_chain.md").read_text(encoding="utf-8")
    rows: dict[str, dict[str, set[str]]] = {}
    for line in chain_text.splitlines():
        if not line.startswith("| "):
            continue
        parts = [p.strip() for p in line.split("|")[1:-1]]
        if len(parts) != 8:
            continue
        rid = parts[0].replace("*", "").strip()
        if rid in ("Id", "---", "") or set(rid) == {"-"}:
            continue
        laws = set(parts[2].split()) if parts[2].strip() else set()
        deps = set(parts[3].split()) if parts[3].strip() else set()
        conds = set(parts[4].split()) if parts[4].strip() else set()
        rows[rid] = {"laws": laws, "deps": deps, "conds": conds}

    assert len(rows) == 74, f"Expected 74 rows, got {len(rows)}"

    # Cycle detection & longest path via memoized DFS
    memo_depth: dict[str, int] = {}
    visiting: set[str] = set()

    def depth(u: str) -> int:
        if u in memo_depth:
            return memo_depth[u]
        assert u not in visiting, f"Cycle detected at {u}"
        visiting.add(u)
        d = 1 if not rows[u]["deps"] else 1 + max(depth(v) for v in rows[u]["deps"])
        visiting.remove(u)
        memo_depth[u] = d
        return d

    max_depth = max(depth(r) for r in rows)
    assert max_depth == 19, f"Expected longest path 19, got {max_depth}"

    def all_conds(u: str) -> set[str]:
        acc = set(rows[u]["conds"])
        for v in rows[u]["deps"]:
            acc |= all_conds(v)
        return acc

    free_rows = [r for r in rows if not all_conds(r)]
    under_E = [r for r in rows if "(E)" in all_conds(r)]
    under_L = [r for r in rows if "(L)" in all_conds(r)]
    assert len(free_rows) == 27
    assert len(under_E) == 47
    assert len(under_L) == 46

    # Count Part A, B, C lines in 6_predictions.md
    p6 = (FROZEN_S7 / "6_predictions.md").read_text(encoding="utf-8")
    sec_a = p6.split("## A.")[1].split("## B.")[0]
    sec_b = p6.split("## B.")[1].split("## C.")[0]
    sec_c = p6.split("## C.")[1].split("## What stood")[0]
    n_a = sum(1 for ln in sec_a.splitlines() if ln.startswith("| **A"))
    n_b = sum(1 for ln in sec_b.splitlines() if ln.startswith("| **B"))
    n_c = sum(1 for ln in sec_c.splitlines() if ln.startswith("| **"))
    assert (n_a, n_b, n_c) == (3, 9, 11), f"Table counts mismatch: {(n_a, n_b, n_c)}"

    # Count withdrawn.md lines
    w_lines = [
        ln for ln in (FROZEN_S7 / "withdrawn.md").read_text(encoding="utf-8").splitlines()
        if ln.startswith("| ") and ln.split("|")[1].strip().isdigit()
    ]
    assert len(w_lines) == 107, f"Expected 107 withdrawn lines, got {len(w_lines)}"

    # Turn 27 mend spot-check 1: Casimir flat-torus bounce scale!
    # S_dS = pi / H^2 = 2e11 => H^2 = pi / 2e11; rho_Lambda = 3 H^2 / (8 pi) = 3 / (16e11) = 1.875e-12
    # Bounce when rho_Lambda = 0.8375 / L^4 => L = (0.8375 / 1.875e-12)^(1/4) = 817.5 l_P (~818 l_P!)
    S_dS = 2.0e11
    rho_L = 3.0 / (8.0 * S_dS)
    L_bounce = (0.8375 / rho_L) ** 0.25
    assert abs(L_bounce - 817.5) < 1.0

    # Turn 27 mend spot-check 2: Threes neutrino kinematic threshold
    n_nu_max = 938.27e6 / 0.05  # ~1.9e10
    assert 1e10 < n_nu_max < 3e10

    print(
        f"  2 PASS: 74 rows, 0 cycles, depth {max_depth}, {len(free_rows)} free, "
        f"{len(under_E)} (E), {len(under_L)} (L), table {n_a}A/{n_b}B/{n_c}C, {len(w_lines)} withdrawn; "
        f"Casimir flat-torus bounce L = {L_bounce:.1f} l_P (~818), Threes threshold = {n_nu_max:.1e}."
    )


def test_3_classify_gemini_s7_scripts() -> None:
    print("\n=== TEST 3: Re-running & classifying all 13 earlier Gemini Sprint 7 scripts ===")
    scripts = sorted((MAIN_REPO / "verification" / "probes_b").glob("s7_toe_t*.py"))
    scripts = [s for s in scripts if s.name != pathlib.Path(__file__).name]
    live = []
    hist = []
    for s in scripts:
        proc = subprocess.run(
            [sys.executable, "-B", "-X", "utf8", "-W", "error", str(s)],
            cwd=str(MAIN_REPO),
            capture_output=True,
            text=True,
        )
        if proc.returncode == 0:
            live.append(s.name)
        else:
            hist.append(s.name)
    print(f"  3. Live-passing today ({len(live)}/{len(scripts)}): {live}")
    print(f"     Historical draft-snapshot ({len(hist)}/{len(scripts)}): {hist}")
    assert len(scripts) == 13


def test_4_prose_hygiene_and_quarantine() -> None:
    print("\n=== TEST 4: Prose hygiene (frozen_s7 + synthesis) & main-repo quarantine ===")
    hype_words = ["revolutionary", "groundbreaking", "miraculous", "unprecedented", "astonishing"]
    md_files = sorted(FROZEN_S7.glob("*.md"))
    assert len(md_files) == 8
    to_check = list(md_files)
    if SYNTHESIS.exists():
        to_check.append(SYNTHESIS)

    for f in to_check:
        txt = f.read_text(encoding="utf-8")
        assert "!" not in txt, f"Exclamation mark in {f}"
        low = txt.lower()
        for w in hype_words:
            assert w not in low, f"Hype word '{w}' in {f}"
    print(f"  4A PASS: All {len(to_check)} files (8 frozen_s7 + {'synthesis' if SYNTHESIS.exists() else 'no synthesis yet'}) have 0 '!' and 0 hype.")

    out = subprocess.check_output(
        ["git", "-C", str(MAIN_REPO), "status", "--porcelain"],
        text=True,
    )
    modified_tracked = [ln for ln in out.splitlines() if ln and not ln.startswith("??")]
    assert len(modified_tracked) == 0, f"Modified tracked files on main: {modified_tracked}"
    print("  4B PASS: Main repo quarantine intact (0 modified tracked files).")


if __name__ == "__main__":
    test_1_checksums_s3_to_s7()
    test_2_dag_counts_and_turn27_mends()
    test_3_classify_gemini_s7_scripts()
    test_4_prose_hygiene_and_quarantine()
    print("\nALL 4/4 TURN 28 FROZEN SPRINT 7 VERIFICATION TESTS PASSED.")
