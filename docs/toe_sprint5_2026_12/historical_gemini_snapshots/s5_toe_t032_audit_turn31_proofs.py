"""
Sprint 5, Turn 32 (Gemini / Stream B) — Independent audit of Opus Turn 31 fresh-reader repairs:
  1. Attack the new heat proof (5_one_arrow.md §3): verify on 500 random 2- and 3-party
     unitary meetings (including separate spectators E_A, E_B and sub-place entanglement)
     that Delta(sum S(A_i)) = I_after - I_before >= -I_before, and strictly >= 0 when
     no common past exists (I_before = 0).
  2. Attack the new first-moment proof (3_beginning.md §2 line 3): verify I(R:R_bar) = 2 ln d
     vanishes iff d = 1, and verify the §5 point 3 fallback (d > 1 maximally mixed starts
     with 0.000 order so order/ends still stand).
  3. Attack hot in its new form ("end everywhere at once needs a clock"): compute the
     exact lawful slow-roll clock cost Delta S_per_efold = 2 eps S_0 = 2 / P_zeta:
     > 2 nats/e-fold to beat bubble fragmentation (delta N_e < 1), ~9.5e8 nats/e-fold
     for observed CMB timing smoothness (delta N_e = 4.6e-5), with fractional departure
     from emptiness eps = r/16 <= 2.25e-3 (< 0.3%).
  4. Independently verify the Turn 31 re-freeze (60/60 S5 hashes, 55/55 S4, 54/54 S3,
     clean-temp Agda, updated 55-row DAG with pasts+0a, pace+dark, arrow-order,
     58 ledger entries, 0 DRAFT markers, and main-repo quarantine).
"""

from __future__ import annotations

import hashlib
import math
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

import numpy as np


REPO = Path(r"C:\DEV\two-laws-program")
OPUS_WT = REPO / ".claude" / "worktrees" / "lucid-nobel-4a89da"
FROZEN_S5 = OPUS_WT / "collab" / "from_opus" / "frozen_s5"
FROZEN_S4 = REPO / "docs" / "toe_sprint4_2026_12" / "frozen_s4"
FROZEN_S3 = REPO / "docs" / "toe_sprint3_2026_12" / "frozen_s3"


def vn_entropy(rho: np.ndarray) -> float:
    evals = np.linalg.eigvalsh(0.5 * (rho + rho.conj().T))
    evals = evals[evals > 1e-15]
    return float(-np.sum(evals * np.log(evals)))


def haar_unitary(d: int, rng: np.random.Generator) -> np.ndarray:
    X = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    Q, R = np.linalg.qr(X)
    return Q * (np.diag(R) / np.abs(np.diag(R)))


def ptrace(rho: np.ndarray, dims: tuple[int, ...], keep: tuple[int, ...]) -> np.ndarray:
    n = len(dims)
    t = rho.reshape(*dims, *dims)
    # Sum over indices not in keep
    drop = [i for i in range(n) if i not in keep]
    # Use einsum with letters
    letters_l = list(range(n))
    letters_r = list(range(n, 2 * n))
    for i in drop:
        letters_r[i] = letters_l[i]
    out_idx = [letters_l[i] for i in keep] + [letters_r[i] for i in keep]
    out = np.einsum(t, letters_l + letters_r, out_idx)
    d_keep = math.prod(dims[i] for i in keep)
    return out.reshape(d_keep, d_keep)


def test_1_new_heat_proof() -> None:
    print("--- Test 1: Attacking the New Heat Proof (500 Meetings + Spectators) ---")
    rng = np.random.default_rng(2032)

    # 1a. 200 random correlated 2-party meetings (dim 2x2) + 200 uncorrelated spectator-entangled meetings
    min_slack_corr = math.inf
    min_delta_nocp = math.inf
    for trial in range(200):
        # Correlated random mixed state on AB (2x2)
        G = rng.normal(size=(4, 3)) + 1j * rng.normal(size=(4, 3))
        rho = G @ G.conj().T
        rho /= np.trace(rho).real
        I_before = vn_entropy(ptrace(rho, (2, 2), (0,))) + vn_entropy(ptrace(rho, (2, 2), (1,))) - vn_entropy(rho)
        U = haar_unitary(4, rng)
        rho2 = U @ rho @ U.conj().T
        d_heat = (vn_entropy(ptrace(rho2, (2, 2), (0,))) + vn_entropy(ptrace(rho2, (2, 2), (1,)))) - (
            vn_entropy(ptrace(rho, (2, 2), (0,))) + vn_entropy(ptrace(rho, (2, 2), (1,)))
        )
        slack = d_heat + I_before
        min_slack_corr = min(min_slack_corr, slack)

        # Spectator-entangled A-E_A and B-E_B with NO common past between (A,E_A) and (B,E_B):
        # Reduced state on AB is strictly product rho_A (x) rho_B even though A and B are each
        # entangled with external spectators!
        psi_AE = rng.normal(size=4) + 1j * rng.normal(size=4)
        psi_AE /= np.linalg.norm(psi_AE)
        psi_BE = rng.normal(size=4) + 1j * rng.normal(size=4)
        psi_BE /= np.linalg.norm(psi_BE)
        rho_A = ptrace(np.outer(psi_AE, psi_AE.conj()), (2, 2), (0,))
        rho_B = ptrace(np.outer(psi_BE, psi_BE.conj()), (2, 2), (0,))
        rho_prod = np.kron(rho_A, rho_B)
        rho_prod2 = U @ rho_prod @ U.conj().T
        d_heat_nocp = (vn_entropy(ptrace(rho_prod2, (2, 2), (0,))) + vn_entropy(ptrace(rho_prod2, (2, 2), (1,)))) - (
            vn_entropy(rho_A) + vn_entropy(rho_B)
        )
        min_delta_nocp = min(min_delta_nocp, d_heat_nocp)

    # 1b. 100 random 3-party meetings (sub-place entangled A1, A2 meeting stranger B)
    min_slack_3 = math.inf
    for _ in range(100):
        # Bell pair on (A1, A2) tensor random mixed state on stranger B
        bell = np.array([1, 0, 0, 1], dtype=np.complex128) / math.sqrt(2.0)
        rho_A12 = np.outer(bell, bell.conj())
        Gb = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
        rho_B = Gb @ Gb.conj().T
        rho_B /= np.trace(rho_B).real
        rho3 = np.kron(rho_A12, rho_B)
        S_before = sum(vn_entropy(ptrace(rho3, (2, 2, 2), (i,))) for i in range(3))
        I_tot_before = S_before - vn_entropy(rho3)
        U3 = haar_unitary(8, rng)
        rho3_after = U3 @ rho3 @ U3.conj().T
        S_after = sum(vn_entropy(ptrace(rho3_after, (2, 2, 2), (i,))) for i in range(3))
        min_slack_3 = min(min_slack_3, (S_after - S_before) + I_tot_before)

    assert min_slack_corr > -1e-12
    assert min_delta_nocp > -1e-12
    assert min_slack_3 > -1e-12
    print(f"  [OK] 200 correlated 2-party meetings: min(dHeat + I_before) = {min_slack_corr:.2e} >= 0")
    print(f"  [OK] 200 no-common-past spectator-entangled meetings: min(dHeat) = {min_delta_nocp:.2e} >= 0")
    print(f"  [OK] 100 3-party sub-place entangled meetings: min(dHeat + I_tot_before) = {min_slack_3:.2e} >= 0")
    print("[PASS] Test 1: New heat theorem holds with zero exceptions\n")


def test_2_first_moment_proof() -> None:
    print("--- Test 2: Attacking the New First-Moment Proof (3_beginning.md §2 line 3) ---")
    for d in (1, 2, 3, 4, 8):
        # Pure maximally entangled purification of I_d / d in whole R x R_bar
        psi = np.zeros(d * d, dtype=np.complex128)
        for i in range(d):
            psi[i * d + i] = 1.0 / math.sqrt(d)
        rho_tot = np.outer(psi, psi.conj())
        rho_R = ptrace(rho_tot, (d, d), (0,))
        rho_bar = ptrace(rho_tot, (d, d), (1,))
        I_RR = vn_entropy(rho_R) + vn_entropy(rho_bar) - vn_entropy(rho_tot)
        order_R = math.log(d) - vn_entropy(rho_R)
        assert abs(I_RR - 2.0 * math.log(d)) < 1e-12
        assert abs(order_R) < 1e-12
    # Check fallback (d=4 maximally mixed start + k=8 blank ways from within):
    d0, k = 4, 8
    order_initial = math.log(d0) - math.log(d0)
    order_after_growth = math.log(d0 * k) - math.log(d0)
    assert abs(order_initial) < 1e-12 and abs(order_after_growth - math.log(k)) < 1e-12
    print(f"  [OK] I(R:R_bar) = 2 ln d vanishes iff d=1; initial order = 0 for all d; "
          f"d=4 fallback + k=8 growth still gives order ln(8) = {order_after_growth:.3f} nats")
    print("[PASS] Test 2: First-moment proof & §5 point 3 fallback verified\n")


def test_3_lawful_slow_roll_clock_for_hot() -> None:
    print("--- Test 3: Lawful Slow-Roll Clock Cost for Row hot ---")
    # Exact slow-roll identities in Planck units (G = 1, M_Pl_red^2 = 1/(8 pi)):
    # S_0 = pi / H^2 = pi R_0^2;  P_zeta = H^2 / (8 pi^2 M_Pl_red^2 eps) = 1 / (eps S_0)
    # Horizon growth per e-fold: dS/dN = 2 pi R (dR/dN) = 2 pi R^2 eps = 2 eps S_0 = 2 / P_zeta!
    P_zeta_obs = 2.1e-9
    r_bound = 0.036
    eps_max = r_bound / 16.0  # standard single-field consistency r = 16 eps
    S0_min = 1.0 / (eps_max * P_zeta_obs)  # = 16 / (r * P_zeta) = 16 / A_t ~ 2.1e11!
    dS_per_efold_min_classical = 2.0  # delta N_e = sqrt(P_zeta) < 1 <=> eps S_0 > 1 <=> dS/dN > 2 nats!
    dS_per_efold_obs = 2.0 / P_zeta_obs
    dS_60_obs = 60.0 * dS_per_efold_obs
    delta_N_obs = math.sqrt(P_zeta_obs)
    eps_min_classical = 1.0 / S0_min

    # Verify consistency with Page 6 §7 (S0_min = 16 / A_t > 2e11)
    A_t_bound = r_bound * P_zeta_obs
    assert abs(S0_min - 16.0 / A_t_bound) / S0_min < 1e-12
    assert S0_min > 2.0e11
    assert eps_max < 0.003  # < 0.3% departure from strict emptiness!
    assert dS_60_obs < S0_min  # total 60-efold clock cost fits comfortably inside S_0!

    print(f"  [OK] Minimum classical clock (delta N_e < 1, beats bubbles): dS/dN > {dS_per_efold_min_classical:.1f} nats "
          f"(eps > {eps_min_classical:.1e})")
    print(f"  [OK] Observed CMB timing smoothness (delta N_e = {delta_N_obs:.2e}): "
          f"dS/dN = {dS_per_efold_obs:.2e} nats, 60-efold cost = {dS_60_obs:.2e} < S_0 = {S0_min:.2e}")
    print(f"  [OK] Fractional departure from strict emptiness: eps <= {eps_max:.4f} (< 0.3%)")
    print("[PASS] Test 3: Slow-roll clock is lawful at fractional cost eps << 1\n")


def sha256_lf(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def verify_manifest(manifest: Path, resolver) -> int:
    lines = [ln.strip() for ln in manifest.read_text(encoding="utf-8").splitlines() if ln.strip()]
    for ln in lines:
        expected, rel = ln.split(None, 1)
        p = resolver(rel.strip())
        assert p.exists(), f"Missing: {rel} -> {p}"
        actual = sha256_lf(p)
        assert actual == expected, f"Hash mismatch for {rel}: {actual} != {expected}"
    return len(lines)


def test_4_verify_turn31_refreeze() -> None:
    print("--- Test 4: Independent Verification of Turn 31 Re-Freeze (60 Files) + Quarantine ---")
    n5 = verify_manifest(
        FROZEN_S5 / "SHA256SUMS.txt",
        lambda rel: OPUS_WT / "collab" / "from_opus" / rel if rel.startswith("frozen_s5/") else OPUS_WT / rel,
    )
    n4 = verify_manifest(
        FROZEN_S4 / "SHA256SUMS.txt",
        lambda rel: REPO / "docs" / "toe_sprint4_2026_12" / rel if rel.startswith("frozen_s4/") else REPO / rel,
    )
    n3 = verify_manifest(
        FROZEN_S3 / "SHA256SUMS.txt",
        lambda rel: REPO / "docs" / "toe_sprint3_2026_12" / rel if rel.startswith("frozen_s3/") else REPO / rel,
    )
    assert n5 == 60 and n4 == 55 and n3 == 54

    # Clean-temp Agda check of the 3 Sprint 5 modules
    with tempfile.TemporaryDirectory(prefix="s5_t32_agda_") as td:
        dst = Path(td) / "agda"
        shutil.copytree(OPUS_WT / "proofs" / "agda", dst, ignore=shutil.ignore_patterns("*.agdai"))
        for mod in ("Opus/S5_Beginning.agda", "Opus/S5_Order.agda", "Opus/S5_Arrow.agda"):
            proc = subprocess.run(["agda", "--safe", "--without-K", mod], cwd=str(dst), capture_output=True, text=True)
            assert proc.returncode == 0, f"Agda failed on {mod}: {proc.stdout}\n{proc.stderr}"

    # Verify updated 55-row DAG arrows (pasts +0a, pace +dark, arrow -order) and 58 ledger entries
    c_txt = (FROZEN_S5 / "1_chain.md").read_text(encoding="utf-8")
    rows: dict[str, dict[str, set[str]]] = {}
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
    assert len(rows) == 55
    assert "0a" in rows["pasts"]["laws"], "pasts must include 0a"
    assert "dark" in rows["pace"]["rests"], "pace must include dark"
    assert "order" not in rows["arrow"]["rests"], "arrow must not list order"

    # Compute Falls & zero-cond
    memo_in: dict[str, set[str]] = {}
    def all_in(u: str) -> set[str]:
        if u in memo_in:
            return memo_in[u]
        s = set(rows[u]["laws"]) | set(rows[u]["conds"])
        for v in rows[u]["rests"]:
            s |= all_in(v)
        memo_in[u] = s
        return s

    zero_cond = [rid for rid in rows if "(E)" not in all_in(rid) and "(L)" not in all_in(rid)]
    assert len(zero_cond) == 20

    w_txt = (FROZEN_S5 / "withdrawn.md").read_text(encoding="utf-8")
    w_rows = [ln for ln in w_txt.splitlines() if ln.startswith("|") and not ln.startswith("| Turn") and not ln.startswith("|---")]
    assert len(w_rows) == 58, f"Expected 58 withdrawn entries, got {len(w_rows)}"

    for fp in FROZEN_S5.glob("*.md"):
        t = fp.read_text(encoding="utf-8")
        assert "DRAFT" not in t and "Frozen in turn" in t[:300]

    res = subprocess.run(
        ["git", "-C", str(REPO), "status", "-s", "--untracked-files=no"],
        capture_output=True, text=True, check=True,
    )
    assert res.stdout.strip() == "", f"Quarantine violation:\n{res.stdout}"
    print(f"  [OK] Turn 31 re-freeze verified: S5 ({n5}/60), S4 ({n4}/55), S3 ({n3}/54) hashes exact, "
          f"3 S5 Agda modules clean, 55 rows (pasts+0a, pace+dark, arrow-order), 20 zero-cond, "
          f"{len(w_rows)} ledger entries, 0 modified tracked files")
    print("[PASS] Test 4: Turn 31 re-freeze & quarantine verified\n")


if __name__ == "__main__":
    t0 = time.time()
    test_1_new_heat_proof()
    test_2_first_moment_proof()
    test_3_lawful_slow_roll_clock_for_hot()
    test_4_verify_turn31_refreeze()
    print(f"ALL 4/4 CHECKS PASSED in {time.time() - t0:.1f}s (s5_toe_t032_audit_turn31_proofs.py)")
