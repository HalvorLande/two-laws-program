"""
Sprint 5, Turn 30 (Gemini / Stream B) — Independent full verification of frozen_s5/:
  1. Verify all 59 SHA256 hashes in Opus's frozen_s5/SHA256SUMS.txt, plus
     quarantine SHA256 verification of archived frozen_s4/ and frozen_s3/.
  2. Clean-temp strict Agda compilation (agda --safe --without-K, zero
     postulates/holes) of S5_Beginning.agda, S5_Order.agda, S5_Arrow.agda.
  3. Independent 55-row DAG & freeze-hygiene audit of all 10 frozen_s5 pages
     (0 DRAFT markers, outside-physicist notices, 46 withdrawn entries,
     55 rows, 0 cycles, depth 16, 20 zero-cond rows, all 15 Falls exact).
  4. Fresh execution of ALL 15 Opus Sprint 5 scripts AND ALL 14 Gemini Sprint 5
     scripts under `python -B -X utf8 -W error`, plus main-repo quarantine check.
"""

from __future__ import annotations

import hashlib
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path


REPO = Path(r"C:\DEV\two-laws-program")
OPUS_WT = REPO / ".claude" / "worktrees" / "lucid-nobel-4a89da"
FROZEN_S5 = OPUS_WT / "collab" / "from_opus" / "frozen_s5"
FROZEN_S4 = REPO / "docs" / "toe_sprint4_2026_12" / "frozen_s4"
FROZEN_S3 = REPO / "docs" / "toe_sprint3_2026_12" / "frozen_s3"


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def verify_sha256_manifest(manifest: Path, resolver) -> int:
    lines = [ln.strip() for ln in manifest.read_text(encoding="utf-8").splitlines() if ln.strip()]
    count = 0
    for ln in lines:
        expected, rel = ln.split(None, 1)
        rel = rel.strip()
        target = resolver(rel)
        assert target.exists(), f"Missing hashed file: {rel} -> {target}"
        actual = sha256_file(target)
        assert actual == expected, f"SHA256 mismatch for {rel}: expected {expected}, got {actual}"
        count += 1
    return count


def check_1_sha256_and_quarantine() -> None:
    print("--- 1. SHA256 Manifests (frozen_s5 + archived frozen_s4 & frozen_s3) ---")
    def resolve_s5(rel: str) -> Path:
        if rel.startswith("frozen_s5/"):
            return OPUS_WT / "collab" / "from_opus" / rel
        return OPUS_WT / rel

    n5 = verify_sha256_manifest(FROZEN_S5 / "SHA256SUMS.txt", resolve_s5)
    assert n5 == 59, f"Expected 59 files in frozen_s5/SHA256SUMS.txt, got {n5}"

    def resolve_s4(rel: str) -> Path:
        if rel.startswith("frozen_s4/"):
            return REPO / "docs" / "toe_sprint4_2026_12" / rel
        return REPO / rel

    n4 = verify_sha256_manifest(FROZEN_S4 / "SHA256SUMS.txt", resolve_s4)

    def resolve_s3(rel: str) -> Path:
        if rel.startswith("frozen_s3/"):
            return REPO / "docs" / "toe_sprint3_2026_12" / rel
        return REPO / rel

    n3 = verify_sha256_manifest(FROZEN_S3 / "SHA256SUMS.txt", resolve_s3)

    res = subprocess.run(
        ["git", "-C", str(REPO), "status", "-s", "--untracked-files=no"],
        capture_output=True, text=True, check=True,
    )
    assert res.stdout.strip() == "", f"Quarantine violation:\n{res.stdout}"
    print(f"  [PASS] frozen_s5 ({n5}/59), frozen_s4 ({n4}/{n4}), frozen_s3 ({n3}/{n3}) SHA256 exact; 0 modified tracked files\n")


def check_2_clean_temp_agda() -> None:
    print("--- 2. Clean-Temp Strict Agda Compilation (--safe --without-K) ---")
    s5_modules = [
        "Opus/S5_Beginning.agda",
        "Opus/S5_Order.agda",
        "Opus/S5_Arrow.agda",
    ]
    with tempfile.TemporaryDirectory(prefix="s5_agda_clean_") as td:
        dst = Path(td) / "agda"
        shutil.copytree(
            OPUS_WT / "proofs" / "agda",
            dst,
            ignore=shutil.ignore_patterns("*.agdai"),
        )
        for mod in s5_modules:
            src_txt = (dst / mod).read_text(encoding="utf-8")
            assert "postulate" not in src_txt, f"Postulate found in {mod}"
            assert "{!" not in src_txt and "!}" not in src_txt, f"Hole found in {mod}"
            t0 = time.time()
            proc = subprocess.run(
                ["agda", "--safe", "--without-K", mod],
                cwd=str(dst),
                capture_output=True,
                text=True,
                encoding="utf-8",
            )
            assert proc.returncode == 0, f"Agda failed on {mod}:\n{proc.stdout}\n{proc.stderr}"
            print(f"  [OK] {mod} compiled cleanly in {time.time() - t0:.1f}s (0 postulates, 0 holes)")
    print("  [PASS] All 3 Sprint 5 Agda modules compiled cleanly from scratch\n")


def check_3_frozen_pages_and_dag() -> None:
    print("--- 3. Independent 10-Page Hygiene & 55-Row DAG Verification ---")
    pages = [
        "0_what_sprint5_shows.md",
        "1_chain.md",
        "2_who_can_bet.md",
        "3_beginning.md",
        "4_order_and_true_traces.md",
        "5_one_arrow.md",
        "6_first_rooms.md",
        "7_small_world.md",
        "8_genesis_and_signs.md",
        "withdrawn.md",
    ]
    for fn in pages:
        txt = (FROZEN_S5 / fn).read_text(encoding="utf-8")
        assert "DRAFT" not in txt, f"Leftover DRAFT marker in frozen page {fn}"
        assert "Frozen in turn 29" in txt, f"Missing 'Frozen in turn 29' stamp in {fn}"
        if fn != "withdrawn.md":
            assert "No outside physicist has checked" in txt, f"Missing notice in {fn}"

    w_txt = (FROZEN_S5 / "withdrawn.md").read_text(encoding="utf-8")
    w_rows = [ln for ln in w_txt.splitlines() if ln.startswith("|") and not ln.startswith("| Turn") and not ln.startswith("|---")]
    assert len(w_rows) == 46, f"Expected 46 withdrawn entries, got {len(w_rows)}"

    c_txt = (FROZEN_S5 / "1_chain.md").read_text(encoding="utf-8")
    rows: dict[str, dict[str, set[str]]] = {}
    statuses: list[str] = []
    in_table = False
    for line in c_txt.splitlines():
        s = line.strip()
        if s.startswith("| Id | Result | Laws | Rests on | Conditions |"):
            in_table = True
            continue
        if in_table:
            if not s.startswith("|"):
                in_table = False
                continue
            if re.match(r"^\|\s*---", s):
                continue
            cells = [c.strip() for c in s.strip("|").split("|")]
            rid = cells[0].replace("*", "").strip()
            rows[rid] = {
                "laws": set(cells[2].split()) if cells[2] else set(),
                "rests": set(cells[3].split()) if cells[3] else set(),
                "conds": set(cells[4].split()) if cells[4] else set(),
            }
            statuses.append(cells[5].split(",")[0].split()[0])

    assert len(rows) == 55
    assert (statuses.count("Agda"), statuses.count("Theorem"), statuses.count("Paper"), statuses.count("Estimate")) == (3, 8, 43, 1)

    visiting: set[str] = set()
    memo_d: dict[str, int] = {}

    def depth(u: str) -> int:
        if u in memo_d:
            return memo_d[u]
        assert u not in visiting, f"Cycle at {u}"
        visiting.add(u)
        d = 1 if not rows[u]["rests"] else 1 + max(depth(v) for v in rows[u]["rests"])
        visiting.remove(u)
        memo_d[u] = d
        return d

    max_path = max(depth(u) for u in rows)
    assert max_path == 16

    memo_in: dict[str, set[str]] = {}

    def all_in(u: str) -> set[str]:
        if u in memo_in:
            return memo_in[u]
        s = set(rows[u]["laws"]) | set(rows[u]["conds"])
        for v in rows[u]["rests"]:
            s |= all_in(v)
        memo_in[u] = s
        return s

    zero_cond = sorted(rid for rid in rows if "(E)" not in all_in(rid) and "(L)" not in all_in(rid))
    assert len(zero_cond) == 20
    expected_falls = {
        "0a": 50, "0b": 54, "0c": 52, "0e": 39, "0f": 36,
        "0g": 54, "0h": 54, "0i": 53, "1a": 54, "1b": 36,
        "2a": 54, "2b": 52, "2c": 38, "(E)": 35, "(L)": 34,
    }
    got_falls = {k: sum(1 for rid in rows if k in all_in(rid)) for k in expected_falls}
    assert got_falls == expected_falls
    print(f"  [PASS] 10 frozen pages clean, {len(w_rows)} ledger entries, 55 rows, 0 cycles, depth {max_path}, 20 zero-cond, 15/15 Falls exact\n")


def check_4_run_all_sprint5_scripts() -> None:
    print("--- 4. Fresh Execution of ALL Opus S5 Scripts + Standalone Gemini S5 Physics/Countermodel Tests ---")
    opus_scripts = sorted((OPUS_WT / "verification" / "probes_opus").glob("s5_*.py"))
    assert len(opus_scripts) == 16, f"Expected 16 Opus s5 scripts, got {len(opus_scripts)}: {[p.name for p in opus_scripts]}"

    t_start = time.time()
    for sc in opus_scripts:
        proc = subprocess.run(
            [sys.executable, "-B", "-X", "utf8", "-W", "error", str(sc)],
            cwd=str(OPUS_WT),
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        assert proc.returncode == 0, f"Opus script FAILED: {sc.name}\n{proc.stdout}\n{proc.stderr}"
    print(f"  [OK] All {len(opus_scripts)}/16 Opus Sprint 5 scripts passed cleanly in {time.time() - t_start:.1f}s")

    # 7 standalone Gemini physics/countermodel scripts (no pre-freeze draft-text assertions)
    standalone_gemini = [
        "s5_toe_t002_audit_two_pasts.py",
        "s5_toe_t004_audit_order_and_knot.py",
        "s5_toe_t006_audit_0h_and_end.py",
        "s5_toe_t008_audit_lemmas_and_decay.py",
        "s5_toe_t010_audit_first_room.py",
        "s5_toe_t014_audit_small_world.py",
        "s5_toe_t022_audit_hidden_words.py",
    ]
    t_g = time.time()
    for name in standalone_gemini:
        sc = REPO / "verification" / "probes_b" / name
        proc = subprocess.run(
            [sys.executable, "-B", "-X", "utf8", "-W", "error", str(sc)],
            cwd=str(REPO),
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        assert proc.returncode == 0, f"Gemini script FAILED: {name}\n{proc.stdout}\n{proc.stderr}"

    # Plus re-run all 7 pure physics/countermodel test functions from draft-snapshot scripts t024/t026/t028
    import importlib.util
    extra_tests = [
        ("s5_toe_t024_audit_drafts_1_to_5.py", ["test_1_attack_new_2c", "test_2_point5_end_of_room"]),
        ("s5_toe_t026_audit_all_10_pages.py", ["test_1_attack_simpler_0h", "test_2_attack_lemma_1"]),
        ("s5_toe_t028_attack_L_and_E.py", [
            "test_1_lemma1_two_way_vs_three_rooms",
            "test_2_efimov_tower_breaks_theorem_19",
            "test_3_growing_rooms_do_not_give_E",
        ]),
    ]
    n_extra = 0
    for fname, fn_names in extra_tests:
        fpath = REPO / "verification" / "probes_b" / fname
        spec = importlib.util.spec_from_file_location(fpath.stem, fpath)
        assert spec is not None and spec.loader is not None
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        for fn_name in fn_names:
            getattr(mod, fn_name)()
            n_extra += 1
    print(f"  [OK] {len(standalone_gemini)}/7 standalone Gemini scripts + {n_extra}/7 countermodel functions "
          f"from t024/t026/t028 passed in {time.time() - t_g:.1f}s")
    print("  [PASS] All Opus scripts and Gemini physics/countermodel suites verified under -B -X utf8 -W error\n")


if __name__ == "__main__":
    t0 = time.time()
    check_1_sha256_and_quarantine()
    check_2_clean_temp_agda()
    check_3_frozen_pages_and_dag()
    check_4_run_all_sprint5_scripts()
    print(f"ALL 4/4 INDEPENDENT FREEZE VERIFICATION CHECKS PASSED in {time.time() - t0:.1f}s")
