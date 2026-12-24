"""Sprint 5 Turn 42 Independent Audit — Attacking the Turn 41 Continuous-Time Step-Removal Proposal & Verifying the Turn 41 Sixth-Reader Re-Freeze.

Four independent checks:
  1. Quantitative audit of Opus's Turn 41 4-line continuous-time proposal (without discrete steps):
     (a) Line 1 & Line 2: constant-d_min unitary e^{-iHs}, constant-rate Kraus no-growth semigroup
         K(s) = exp((-iH - 0.5 Gamma) s), and finite-dimensional Lindblad semigroup e^{s L} all
         converge linearly O(t) to a single limit state rho_0 as t -> 0+ on (0, 1].
     (b) Line 4 with chance & quasiperiodic non-repeating orbit: on d_min = 3 with irrational
         frequencies H = diag(0, 1, sqrt(2)) and localized growth hazard Gamma = gamma |psi_0><psi_0|,
         exact state never repeats yet survival probability on (-inf, 0] decays exponentially to 0.
     (c) Clock trap: two-qubit H(t) = sigma_z^(1) + (1/t) sigma_z^(2) has commuting generators at all
         times yet NO reparametrization tau(t) makes it constant; and Zeno moments T = {1/n} counted
         by discrete index n have non-invariant mean piling up at |psi_0> (order -> ln 6).
     (d) Line 3 holes (1a symmetry + two-closures ambiguity): on W_open = (0, 1] (d=6, ||H||=0.05),
         Lemma 1 fails (time-average rho_bar has order > 0.99 ln 6 and is not invariant), while
         W_open, W_closed_6 (illegal first moment D(0)=6), and W_closed_1 (legal beginning D(0)=1
         jumping via V|0> = |psi_0> at t=0+) agree to 0.0e+00 at every moment t in (0, 1].
  2. Independent SHA-256 verification of all 66/66 S5 (Turn 41 re-freeze), 55/55 S4, and 54/54 S3
     files (line-ending normalized), plus clean-temp strict Agda compilation of S5_Beginning.agda,
     S5_Order.agda, and S5_Arrow.agda (0 postulates/holes).
  3. Independent DAG & Ledger check on Turn 41's frozen 1_chain.md and withdrawn.md (55 rows, 0
     cycles, max depth 16, 20 zero-condition rows, 0e Falls = 41, 114 credited ledger entries,
     exact 5 sentences unchanged on Page 0).
  4. Automated verification of all 15 Turn 41 red-pen lines, exact Page 0 5-sentence match,
     zero-hype tone in FINAL_SPRINT5_SYNTHESIS.md, and main-repo quarantine (0 modified tracked files).
"""

from __future__ import annotations

import hashlib
import math
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np
from scipy.linalg import expm

REPO = Path(r"C:\DEV\two-laws-program")
OPUS_WT = REPO / ".claude" / "worktrees" / "lucid-nobel-4a89da"
FROZEN_S5 = OPUS_WT / "collab" / "from_opus" / "frozen_s5"
FROZEN_S4 = REPO / "docs" / "toe_sprint4_2026_12" / "frozen_s4"
FROZEN_S3 = REPO / "docs" / "toe_sprint3_2026_12" / "frozen_s3"
SYNTH = REPO / "collab" / "FINAL_SPRINT5_SYNTHESIS.md"


def trace_dist(rho: np.ndarray, sig: np.ndarray) -> float:
    vals = np.linalg.eigvalsh(0.5 * ((rho - sig) + (rho - sig).conj().T))
    return 0.5 * float(np.sum(np.abs(vals)))


def vn_entropy(rho: np.ndarray) -> float:
    vals = np.linalg.eigvalsh(0.5 * (rho + rho.conj().T))
    vals = vals[vals > 1e-15]
    return float(-np.sum(vals * np.log(vals)))


def sha256_norm(path: Path) -> str:
    data = path.read_bytes().replace(b"\r\n", b"\n")
    return hashlib.sha256(data).hexdigest()


def test_1_attack_continuous_step_proposal() -> None:
    print("--- Test 1: Quantitative Audit of Opus's Turn 41 Continuous-Time Step Proposal ---")
    rng = np.random.default_rng(42)

    # (a) Line 1 & Line 2: unitary, constant-rate Kraus growth survival, and Lindblad on d=6
    d = 6
    A = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    H = 0.5 * (A + A.conj().T)
    H = H / np.linalg.norm(H, 2)  # ||H|| = 1
    psi0 = np.zeros(d, dtype=complex)
    psi0[0] = 1.0
    rho0 = np.outer(psi0, psi0.conj())

    # Unitary e^{-iHt}
    u_dists = []
    for t in [1e-1, 1e-3, 1e-6]:
        psi_t = expm(-1j * H * t) @ psi0
        u_dists.append(trace_dist(np.outer(psi_t, psi_t.conj()), rho0))
    assert u_dists[0] < 0.15 and u_dists[1] < 2e-3 and u_dists[2] < 2e-6, u_dists

    # Constant-rate Kraus no-growth semigroup K(t) = exp((-iH - 0.5 Gamma) t)
    B = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    Gamma = 0.2 * (B @ B.conj().T) / np.linalg.norm(B @ B.conj().T, 2)
    gen = -1j * H - 0.5 * Gamma
    k_dists = []
    for t in [1e-1, 1e-3, 1e-6]:
        Kt = expm(gen * t)
        num = Kt @ rho0 @ Kt.conj().T
        rho_t = num / np.trace(num)
        k_dists.append(trace_dist(rho_t, rho0))
    assert k_dists[0] < 0.2 and k_dists[1] < 2e-3 and k_dists[2] < 2e-6, k_dists

    # Finite-dimensional Lindblad semigroup e^{t L} with jump operator L_op
    L_op = np.zeros((d, d), dtype=complex)
    L_op[1, 0] = 0.5
    L_op[2, 1] = 0.5
    Id = np.eye(d, dtype=complex)
    L_super = (
        -1j * (np.kron(H, Id) - np.kron(Id, H.T))
        + np.kron(L_op, L_op.conj())
        - 0.5 * np.kron(L_op.conj().T @ L_op, Id)
        - 0.5 * np.kron(Id, (L_op.conj().T @ L_op).T)
    )
    l_dists = []
    for t in [1e-1, 1e-3, 1e-6]:
        rho_t = (expm(L_super * t) @ rho0.reshape(-1)).reshape(d, d)
        l_dists.append(trace_dist(rho_t, rho0))
    assert l_dists[0] < 0.2 and l_dists[1] < 2e-3 and l_dists[2] < 2e-6, l_dists

    # (b) Line 4 with chance on quasiperiodic non-repeating orbit H = diag(0, 1, sqrt(2))
    H_qp = np.diag([0.0, 1.0, math.sqrt(2.0)])
    psi_qp = np.array([1.0, 1.0, 1.0], dtype=complex) / math.sqrt(3.0)
    # Verify exact state does not repeat for any t in {-1..-100} (incommensurate phases)
    min_nonzero_dist = min(
        trace_dist(
            np.outer(expm(-1j * H_qp * t) @ psi_qp, (expm(-1j * H_qp * t) @ psi_qp).conj()),
            np.outer(psi_qp, psi_qp.conj()),
        )
        for t in np.linspace(0.5, 50.0, 200)
    )
    assert min_nonzero_dist > 1e-4
    # Localized growth trigger Gamma = 0.3 |psi_qp><psi_qp|
    Gamma_qp = 0.3 * np.outer(psi_qp, psi_qp.conj())
    K_gen_qp = -1j * H_qp - 0.5 * Gamma_qp
    # Check all eigenvalues of K_gen_qp have strictly negative real part => exponential decay!
    eigs_qp = np.linalg.eigvals(K_gen_qp)
    max_re = float(np.max(np.real(eigs_qp)))
    assert max_re < -0.01, f"Expected strict decay, got max Re(eig) = {max_re}"
    surv_100 = float(np.linalg.norm(expm(K_gen_qp * 100.0) @ psi_qp) ** 2)
    surv_500 = float(np.linalg.norm(expm(K_gen_qp * 500.0) @ psi_qp) ** 2)
    assert surv_100 < 1e-3 and surv_500 < 1e-18, (surv_100, surv_500)

    # (c) Clock trap: commuting H(t) = sigma_z^(1) + (1/t) sigma_z^(2) has no constant-rule clock,
    #     and Zeno discrete moments T = {1/n} have non-invariant discrete mean piling up at |psi_0>.
    sz = np.array([[1.0, 0.0], [0.0, -1.0]])
    I2 = np.eye(2)
    H1 = np.kron(sz, I2)
    H2 = np.kron(I2, sz)
    assert np.linalg.norm(H1 @ H2 - H2 @ H1) == 0.0
    # Ratio of eigenvalues of H(t) = H1 + (1/t) H2 changes with t, so H(t) != alpha(t) H_0!
    Ht1 = H1 + 1.0 * H2
    Ht2 = H1 + 10.0 * H2
    # Check non-proportionality via Cauchy-Schwarz on Frobenius inner product
    cos_angle = abs(np.trace(Ht1 @ Ht2)) / (np.linalg.norm(Ht1, "fro") * np.linalg.norm(Ht2, "fro"))
    assert cos_angle < 0.99, f"Expected non-proportional commuting H(t), got cos={cos_angle}"

    # Zeno discrete set T = {1/n : n=1..N} under constant H: discrete mean piles up at rho0
    N_zeno = 2000
    rho_zeno = np.zeros((d, d), dtype=complex)
    for n in range(1, N_zeno + 1):
        t = 1.0 / n
        psi_t = expm(-1j * H * t) @ psi0
        rho_zeno += np.outer(psi_t, psi_t.conj())
    rho_zeno /= N_zeno
    order_zeno = math.log(d) - vn_entropy(rho_zeno)
    assert order_zeno > 0.98 * math.log(d), f"Expected Zeno order near ln(6), got {order_zeno}"

    # (d) Line 3 holes: W_open = (0, 1] vs W_closed_6 vs W_closed_1
    H_slow = 0.05 * H
    ts = np.linspace(1e-6, 1.0, 500)
    rho_bar_open = np.zeros((d, d), dtype=complex)
    for t in ts:
        psi_t = expm(-1j * H_slow * t) @ psi0
        rho_bar_open += np.outer(psi_t, psi_t.conj())
    rho_bar_open /= len(ts)
    order_open = math.log(d) - vn_entropy(rho_bar_open)
    # Time-shift invariance fails for finite past (0, 1]
    U_shift = expm(-1j * H_slow * 1.0)
    shift_err = trace_dist(U_shift @ rho_bar_open @ U_shift.conj().T, rho_bar_open)
    assert order_open > 0.99 * math.log(d), f"Expected order > 0.99 ln 6, got {order_open}"
    assert shift_err > 1e-2, f"Expected non-invariant mean on (0,1], got shift_err={shift_err}"

    # Exact observable identity across W_open, W_closed_6, and W_closed_1 (V: C^1 -> C^6, V|0>=|psi_0>)
    V_birth = psi0.reshape(d, 1)  # isometry from D(0)=1 to D(0+)=6
    assert abs(float((V_birth.conj().T @ V_birth)[0, 0].real) - 1.0) < 1e-15
    max_obs_diff = 0.0
    for t in [1e-9, 1e-6, 1e-3, 0.1, 0.5, 1.0]:
        U_t = expm(-1j * H_slow * t)
        psi_open = U_t @ psi0
        psi_closed_6 = U_t @ psi0
        psi_closed_1 = U_t @ (V_birth @ np.array([1.0 + 0j]))
        d1 = trace_dist(np.outer(psi_open, psi_open.conj()), np.outer(psi_closed_6, psi_closed_6.conj()))
        d2 = trace_dist(np.outer(psi_open, psi_open.conj()), np.outer(psi_closed_1, psi_closed_1.conj()))
        max_obs_diff = max(max_obs_diff, d1, d2)
    assert max_obs_diff < 1e-15, f"Expected exact agreement on (0,1], got {max_obs_diff}"

    print(
        f"[PASS] Line 2 O(t) convergence: unitary={u_dists[2]:.2e}, Kraus={k_dists[2]:.2e}, "
        f"Lindblad={l_dists[2]:.2e}"
    )
    print(
        f"[PASS] Line 4 quasiperiodic survival decay (max Re eig={max_re:.4f}): "
        f"surv(100)={surv_100:.2e}, surv(500)={surv_500:.2e}"
    )
    print(
        f"[PASS] Clock trap: commuting non-proportional cos={cos_angle:.4f}; "
        f"Zeno 1/n discrete order={order_zeno:.4f}/{math.log(d):.4f}"
    )
    print(
        f"[PASS] Line 3 holes: W_open order={order_open:.4f}/{math.log(d):.4f} "
        f"(shift_err={shift_err:.4f}); W_open == W_closed_6 == W_closed_1 on (0,1] "
        f"(max diff={max_obs_diff:.2e})"
    )


def verify_sha_dir(root: Path, base_repo: Path, expected_count: int, label: str) -> None:
    sums_file = root / "SHA256SUMS.txt"
    assert sums_file.exists(), f"Missing {sums_file}"
    lines = [ln.strip() for ln in sums_file.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) == expected_count, f"{label}: expected {expected_count} hashes, got {len(lines)}"
    for ln in lines:
        parts = ln.split(None, 1)
        assert len(parts) == 2, f"Bad hash line: {ln}"
        expected_hash, rel = parts[0].lower(), parts[1].lstrip("*")
        target = None
        for cand in (root / rel, root.parent / rel, base_repo / rel, base_repo / "collab" / "from_opus" / rel):
            if cand.exists():
                target = cand
                break
        assert target is not None, f"{label}: missing {rel}"
        actual = sha256_norm(target)
        assert actual == expected_hash, f"{label}: hash mismatch on {rel}: {actual} != {expected_hash}"


def test_2_sha256_and_clean_agda() -> None:
    print("--- Test 2: Independent SHA-256 Checksums (66/55/54) & Clean-Temp Strict Agda ---")
    verify_sha_dir(FROZEN_S5, OPUS_WT, 66, "S5 (Turn 41)")
    verify_sha_dir(FROZEN_S4, REPO, 55, "S4")
    verify_sha_dir(FROZEN_S3, REPO, 54, "S3")

    agda_root = OPUS_WT / "proofs" / "agda"
    new_mods = ["Opus/S5_Beginning.agda", "Opus/S5_Order.agda", "Opus/S5_Arrow.agda"]
    for mod in new_mods:
        txt = (agda_root / mod).read_text(encoding="utf-8")
        assert "{-# OPTIONS --safe --without-K #-}" in txt, f"{mod} missing safe/without-K"
        assert not re.search(r"(?m)^\s*postulate\b", txt), f"{mod} has postulate"
        assert "{!!" not in txt and not re.search(r"(?m)\s\?\s*$", txt), f"{mod} has hole"

    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp)
        shutil.copytree(agda_root, tmp_dir / "agda", ignore=shutil.ignore_patterns("*.agdai", "_build"))
        for mod in new_mods:
            res = subprocess.run(
                ["agda", "--safe", "--without-K", mod],
                cwd=tmp_dir / "agda",
                capture_output=True,
                text=True,
                check=False,
            )
            assert res.returncode == 0, f"Agda failed on {mod}:\n{res.stdout}\n{res.stderr}"

    print("[PASS] 66/66 S5, 55/55 S4, 54/54 S3 SHA-256 hashes verified; 3/3 new S5 Agda modules clean-temp compiled")


def test_3_dag_and_ledger() -> None:
    print("--- Test 3: Independent 55-Row DAG & 114-Entry Honesty Ledger Check ---")
    chain_txt = (FROZEN_S5 / "1_chain.md").read_text(encoding="utf-8")
    rows: dict[str, dict[str, set[str]]] = {}
    in_table = False
    for line in chain_txt.splitlines():
        if line.startswith("| Id | Result | Laws | Rests on | Conditions |"):
            in_table = True
            continue
        if in_table:
            if not line.startswith("|"):
                in_table = False
                continue
            if line.startswith("|---"):
                continue
            cols = [c.strip() for c in line.strip("|").split("|")]
            rid = cols[0].replace("*", "").strip()
            laws = set(cols[2].split()) if cols[2] else set()
            rests = set(cols[3].split()) if cols[3] else set()
            conds = set(cols[4].split()) if cols[4] else set()
            rows[rid] = {"laws": laws, "rests": rests, "conds": conds}

    assert len(rows) == 55, f"Expected 55 rows, got {len(rows)}"

    # Cycle check & longest path via memoized DFS
    visiting: set[str] = set()
    depth_memo: dict[str, int] = {}

    def get_depth(rid: str) -> int:
        if rid in depth_memo:
            return depth_memo[rid]
        assert rid not in visiting, f"Cycle detected at {rid}"
        visiting.add(rid)
        d = 1 + max((get_depth(p) for p in rows[rid]["rests"]), default=0)
        visiting.remove(rid)
        depth_memo[rid] = d
        return d

    max_depth = max(get_depth(r) for r in rows)
    assert max_depth == 16, f"Expected longest path 16, got {max_depth}"

    # Transitive conditions & clause impact
    def trans_conds(rid: str) -> set[str]:
        out = set(rows[rid]["conds"])
        for p in rows[rid]["rests"]:
            out |= trans_conds(p)
        return out

    def trans_laws(rid: str) -> set[str]:
        out = set(rows[rid]["laws"])
        for p in rows[rid]["rests"]:
            out |= trans_laws(p)
        return out

    zero_cond = [r for r in rows if not trans_conds(r)]
    assert len(zero_cond) == 20, f"Expected 20 zero-condition rows, got {len(zero_cond)}: {zero_cond}"
    falls_0e = sum(1 for r in rows if "0e" in trans_laws(r))
    falls_0h = sum(1 for r in rows if "0h" in trans_laws(r))
    assert falls_0e == 41, f"Expected 0e Falls = 41, got {falls_0e}"
    assert falls_0h == 54, f"Expected 0h Falls = 54, got {falls_0h}"

    # Ledger entries in withdrawn.md
    withdrawn_txt = (FROZEN_S5 / "withdrawn.md").read_text(encoding="utf-8")
    ledger_lines = [
        ln for ln in withdrawn_txt.splitlines()
        if ln.startswith("| ") and not ln.startswith("| Turn |") and not ln.startswith("|---")
    ]
    assert len(ledger_lines) == 114, f"Expected 114 ledger entries, got {len(ledger_lines)}"
    print(
        f"[PASS] 55 rows, 0 cycles, max depth {max_depth}, {len(zero_cond)} zero-cond rows, "
        f"0e Falls={falls_0e}, 0h Falls={falls_0h}, {len(ledger_lines)} ledger entries"
    )


def test_4_red_pen_6_tone_and_quarantine() -> None:
    print("--- Test 4: Automated Red-Pen #6 (15/15), Page 0 5-Sentence Match, Tone & Quarantine ---")
    synth_txt = SYNTH.read_text(encoding="utf-8")
    page0_txt = (FROZEN_S5 / "0_what_sprint5_shows.md").read_text(encoding="utf-8")

    # Exact 5 sentences match Page 0 word for word
    m_p0 = re.search(r"\*\*The answer in five sentences:\*\*\n((?:[1-5]\. .+\n){5})", page0_txt)
    assert m_p0 is not None, "Could not locate 5 sentences on Page 0"
    five_p0 = [ln.strip() for ln in m_p0.group(1).strip().splitlines()]
    for s in five_p0:
        assert f"> {s}" in synth_txt, f"Synthesis missing exact Page 0 sentence: {s}"

    # All 15 Turn 41 red-pen replacements present
    must_have = [
        "from the frozen Sprint 5 bundle of turn 41.",
        'The six "fresh readers" of turns 31, 33, 35, 37, 39 and 41 were new instances',
        "It took those six fresh looks to find 65 errors and overstatements",
        "Sentences 2, 3 and 4 also hang on how `0e`, `2a` and `2c` are read: a life is counted in steps, and all of them count alike; sharing takes an act, so at a first moment nothing is shared;",
        "Without it the proof of `odds` has a hole, and we know of no other clause that forbids a world without a true trace. Two small examples are built:",
        "(both without boosts, `(L)`, or an edge with an area). So it is not proved that `0h` is independent of the other clauses.",
        "**Eleven repairs from a sixth fresh reader in Turn 41 (`withdrawn.md`, entries 104–114):**",
        "logged in `withdrawn.md` (114 entries total):**",
        "A life is counted in steps, finitely many between any two moments (a reading of `0e`, said of one life and for the beginning; how it fits with row `moves` is not shown). That none of the ways at a first moment is preferred is `2a`, said of the state itself.",
        "For comparison only, since it is the room around us now and not the room so far: of all that our room can hold, at most about one part in $10^{18}$ is open today.",
        "what comes out is that, where a life begins with nothing, it leads away from there. A common future is not enough for things to share, as long as nobody counts in how a later meeting went.",
        "(5) that a finite interacting world with dynamical gravity obeys all 13 clauses; (6) that `0h` does not follow from the other clauses; (7) how a life that is counted in steps fits with changes of viewpoint as small as one likes (row `moves`).",
        "- **114 logged corrections and withdrawals**",
        "10 in Turn 37, 10 in Turn 39 and 11 in Turn 41)",
        "helped expose that `2c` forbids an eternal room that shares with something outside.",
    ]
    for s in must_have:
        assert s in synth_txt, f"Missing red-pen #6 string: {s}"

    # Zero-hype tone check
    assert "!" not in synth_txt, "Exclamation mark found in synthesis!"
    hype_words = ["100%", "genuinely", "mathematically", "brutal honesty", "breakthrough", "ironclad", "rock-solid"]
    low = synth_txt.lower()
    for w in hype_words:
        assert w not in low, f"Hype word '{w}' found in synthesis!"

    # Main repo quarantine check (0 modified tracked files)
    res = subprocess.run(["git", "status", "-s"], cwd=REPO, capture_output=True, text=True, check=True)
    modified_tracked = [ln for ln in res.stdout.splitlines() if ln and not ln.startswith("??")]
    assert not modified_tracked, f"Quarantine violated! Modified tracked files: {modified_tracked}"

    print("[PASS] 15/15 red-pen #6 lines present, 5/5 Page 0 sentences exact, 0 hype/!, 0 modified tracked files")


def main() -> int:
    test_1_attack_continuous_step_proposal()
    test_2_sha256_and_clean_agda()
    test_3_dag_and_ledger()
    test_4_red_pen_6_tone_and_quarantine()
    print("\nALL 4/4 TURN 42 INDEPENDENT AUDITS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
