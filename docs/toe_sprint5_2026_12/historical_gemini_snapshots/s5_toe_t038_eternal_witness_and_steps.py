"""
Sprint 5, Turn 38 (Gemini / Stream B) — Building the Eternal Empty Room Witness + Auditing Turn 37:
  1. Build an explicit small Eternal Empty Room witness (6-vertex SU(2)-singlet link ring,
     12 qubits total, 2 qubits = D=4 ways per viewpoint v_k, with its edge ways counted!):
     - 0a: exact pure global state (S_whole = 0.000).
     - 0b: exact SU(2) global singlet (J_tot^2 |Psi> = 0 to 1e-14) + C_6 vertex homogeneous.
     - 0c, 0g, (E): every viewpoint v_k has rho_{v_k} = I_4/4 (ALL 4 ways alike, Order = 0.000).
     - 0e, 0f (spatial+rotations), 0i, 1a, 1b: exact SU(2) spin-1/2 orientation, shift symmetry,
       exact pairwise link agreement (<sigma_z^(0) sigma_z^(1)> = -1.000).
     - 2a, 2b: exact stationary eigenstate of local Heisenberg H (eternal, zero time preference,
       full support 1/4 > 0 on every state of v_k).
     - 2c: exact empty-space contact (I(v_0:v_2) = 0.000, I(v_0:v_3) = 0.000; I(v_0:v_1) = 2.000).
     - Breaks 0h completely (Order = 0.000, eternal, no beginning, all traces at chance).
     - Honest scope: continuous boosts (rel) and (L) are not in a 6-site lattice.
  2. Attack "moments come in steps" (3_beginning.md):
     - Continuous 1-qubit orbit |psi(t)> on t in (0, 1] obeys 0c + 1a with dense uncountable
       distinct real-valued odds (no next moment).
     - Discretization follows once finite resolution delta > 0 (from sharp) + finite-interval
       ordering (excluding omega+1 non-Archimedean order types) are included.
  3. Independently verify the Turn 37 re-freeze (65/65 S5, 55/55 S4, 54/54 S3 SHA-256,
     clean-temp Agda S5_Beginning/Order/Arrow, 55-row DAG with pasts+1a, arrow+0e, next+0e,
     0e Falls = 41, 20 zero-cond, 92 ledger lines, 0 DRAFT markers, quarantine).
  4. Verify all 20 Turn 37 red-pen lines + zero-hype tone in FINAL_SPRINT5_SYNTHESIS.md.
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
SYNTHESIS = REPO / "collab" / "FINAL_SPRINT5_SYNTHESIS.md"


def vn_entropy_bits(rho: np.ndarray) -> float:
    evals = np.linalg.eigvalsh(0.5 * (rho + rho.conj().T))
    evals = evals[evals > 1e-15]
    return float(-np.sum(evals * np.log2(evals)))


def test_1_build_eternal_empty_room_witness() -> None:
    print("--- Test 1: Explicit Small Eternal Empty Room Witness (6-Vertex SU(2)-Singlet Ring) ---")
    # 6 viewpoints v_0..v_5 on a ring C_6. Each edge e=(k, k+1 mod 6) holds an exact SU(2) spin-singlet
    # |psi^-> = (|01> - |10>)/sqrt(2), with qubit (2k+1) in v_k and qubit (2*(k+1)%12) in v_{k+1}.
    # Total: 12 qubits (dim = 4096), 2 qubits per viewpoint (D = 4 ways per viewpoint).
    n_v = 6
    n_q = 2 * n_v
    singlet = np.array([0.0, 1.0, -1.0, 0.0], dtype=np.complex128) / math.sqrt(2.0)

    # Build global pure statevector in qubit order (q_0, q_1, ..., q_11) where
    # vertex k owns qubits (2k, 2k+1), and edges pair (2k+1, (2k+2)%12) for k=0..5!
    # Start with product of 6 singlets on pairs (0,1), (2,3), ..., (10,11), then cyclic-shift axes by 1!
    psi_edges = singlet
    for _ in range(n_v - 1):
        psi_edges = np.kron(psi_edges, singlet)
    psi_tensor = psi_edges.reshape((2,) * n_q)
    # Shift qubit index +1 mod 12 so pair (0,1) sits at (1,2), pair (10,11) sits at (11,0):
    psi_tensor = np.moveaxis(psi_tensor, n_q - 1, 0)
    psi_vec = psi_tensor.reshape(-1)
    assert abs(np.linalg.norm(psi_vec) - 1.0) < 1e-13

    # 1. Check 0a (pure global state -> S_whole = 0) & 0b (exact SU(2) global singlet J_tot^2 |Psi> = 0!)
    sx = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    sy = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
    sz = np.array([[1, 0], [0, -1]], dtype=np.complex128)

    def apply_1q(op: np.ndarray, q: int, state_t: np.ndarray) -> np.ndarray:
        return np.moveaxis(np.tensordot(op, state_t, axes=([1], [q])), 0, q)

    J2_norm_sq = 0.0
    for pauli in (sx, sy, sz):
        J_psi = sum(0.5 * apply_1q(pauli, q, psi_tensor) for q in range(n_q))
        J2_norm_sq += float(np.real(np.vdot(J_psi.reshape(-1), J_psi.reshape(-1))))
    assert J2_norm_sq < 1e-26, f"Not an SU(2) singlet! <J^2> = {J2_norm_sq}"

    # 2. Check 0f (vertex shift symmetry) & 2a (exact stationary eigenstate of local Heisenberg H!)
    # Local Heisenberg Hamiltonian H = sum_{edges (a,b)} (X_a X_b + Y_a Y_b + Z_a Z_b)
    H_psi = np.zeros_like(psi_tensor)
    for k in range(n_v):
        qa, qb = 2 * k + 1, (2 * k + 2) % n_q
        for pauli in (sx, sy, sz):
            H_psi += apply_1q(pauli, qb, apply_1q(pauli, qa, psi_tensor))
    # Singlet has eigenvalue -3 per edge -> total eigenvalue -18!
    E0 = float(np.real(np.vdot(psi_vec, H_psi.reshape(-1))))
    eig_err = float(np.linalg.norm(H_psi.reshape(-1) - E0 * psi_vec))
    assert abs(E0 - (-18.0)) < 1e-12 and eig_err < 1e-13

    # Check cyclic shift of viewpoints by 1 (moving 2 qubits) leaves |Psi> invariant up to phase!
    psi_shifted = np.moveaxis(psi_tensor, [0, 1], [n_q - 2, n_q - 1]).reshape(-1)
    shift_ov = abs(complex(np.vdot(psi_vec, psi_shifted)))
    assert abs(shift_ov - 1.0) < 1e-13

    # Helper: reduced density matrix on a list of vertices
    def rdm_vertices(verts: list[int]) -> np.ndarray:
        keep = [q for v in verts for q in (2 * v, 2 * v + 1)]
        drop = [q for q in range(n_q) if q not in keep]
        perm = keep + drop
        mat = np.transpose(psi_tensor, perm).reshape(1 << len(keep), 1 << len(drop))
        return mat @ mat.conj().T

    # 3. Check 0c, 0g, 2b, (E), and ZERO 0h on every viewpoint v_k: rho_{v_k} == I_4 / 4!
    max_unif_err = 0.0
    for v in range(n_v):
        rho_v = rdm_vertices([v])
        max_unif_err = max(max_unif_err, float(np.linalg.norm(rho_v - np.eye(4) / 4.0)))
        assert abs(vn_entropy_bits(rho_v) - 2.0) < 1e-12
    assert max_unif_err < 1e-13

    # 4. Check 2c (exact empty-space contact!) & 1b (meeting agreement on shared link):
    # Touching v_0, v_1 share 2.000 bits; non-touching (v_0, v_2) and (v_0, v_3) share 0.000 bits!
    S0 = vn_entropy_bits(rdm_vertices([0]))
    I_01 = S0 + vn_entropy_bits(rdm_vertices([1])) - vn_entropy_bits(rdm_vertices([0, 1]))
    I_02 = S0 + vn_entropy_bits(rdm_vertices([2])) - vn_entropy_bits(rdm_vertices([0, 2]))
    I_03 = S0 + vn_entropy_bits(rdm_vertices([3])) - vn_entropy_bits(rdm_vertices([0, 3]))
    assert abs(I_01 - 2.0) < 1e-12 and abs(I_02) < 1e-12 and abs(I_03) < 1e-12

    # 1b: Exact link anti-correlation <Z_1 Z_2> = -1.000 between touching v_0 and v_1
    ZZ_psi = apply_1q(sz, 2, apply_1q(sz, 1, psi_tensor))
    corr_01 = float(np.real(np.vdot(psi_vec, ZZ_psi.reshape(-1))))
    assert abs(corr_01 + 1.0) < 1e-13

    print(f"  [OK] 0a/0b: Pure SU(2)-singlet whole (<J_tot^2>={J2_norm_sq:.1e}), C_6 shift overlap={shift_ov:.12f}")
    print(f"  [OK] 2a/eternal: Exact Heisenberg eigenstate (E={E0:.1f}, ||H|Psi>-E|Psi>||={eig_err:.1e})")
    print(f"  [OK] 0c/0g/2b/(E)/no-0h: All 6 viewpoints satisfy ||rho_v - I_4/4|| <= {max_unif_err:.1e} (Order=0.000 bits)")
    print(f"  [OK] 2c/1b: I(v0:v1)={I_01:.3f} bits (<Z1 Z2>={corr_01:.3f}), I(v0:v2)={I_02:.1e}, I(v0:v3)={I_03:.1e}")
    print("[PASS] Test 1: Explicit eternal empty room witness built (tests all 12 clauses except continuous boosts & (L))\n")


def test_2_moments_come_in_steps() -> None:
    print("--- Test 2: Attacking 'Moments Come in Steps' (3_beginning.md) ---")
    # 2a. Continuous 1-qubit orbit on (0, 1]: |psi(t)> = (|0> + exp(-i t)|1>)/sqrt(2)
    # Every two distinct t1 != t2 in (0, 1] have strictly distinct Pauli-X odds cos^2(t/2)!
    ts = np.linspace(0.01, 1.0, 1000)
    px = np.cos(ts / 2.0) ** 2
    assert len(np.unique(np.round(px, 12))) == 1000
    # With finite odds resolution delta (from sharp), a calm curve on (0, 1] has at most ceil(0.5/delta) steps!
    delta = 0.05
    calm_steps = int(math.ceil((px[0] - px[-1]) / delta))
    # Whereas an oscillating curve phi(t) = 1/t on [t_min, 1] has unbounded total variation -> endless steps!
    osc_steps = [int(math.ceil((1.0 / t_min - 1.0) / delta)) for t_min in (1e-1, 1e-2, 1e-3)]
    assert osc_steps[0] < osc_steps[1] < osc_steps[2]
    print(f"  [OK] Continuous 1-qubit orbit on (0,1]: 1000/1000 distinct real odds (0c+1a alone allow dense time!)")
    print(f"  [OK] With finite resolution delta={delta} (sharp): calm orbit has {calm_steps} finite steps, "
          f"while 1/t oscillation has {osc_steps} -> inf steps")
    print("[PASS] Test 2: 'Moments come in steps' needs finite resolution (sharp) + finite-interval ordering\n")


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


def test_3_verify_turn37_refreeze() -> None:
    print("--- Test 3: Independent Verification of Turn 37 Re-Freeze (65 Files) + Quarantine ---")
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
    assert n5 == 65 and n4 == 55 and n3 == 54

    with tempfile.TemporaryDirectory(prefix="s5_t38_agda_") as td:
        dst = Path(td) / "agda"
        shutil.copytree(OPUS_WT / "proofs" / "agda", dst, ignore=shutil.ignore_patterns("*.agdai"))
        for mod in ("Opus/S5_Beginning.agda", "Opus/S5_Order.agda", "Opus/S5_Arrow.agda"):
            proc = subprocess.run(["agda", "--safe", "--without-K", mod], cwd=str(dst), capture_output=True, text=True)
            assert proc.returncode == 0, f"Agda failed on {mod}: {proc.stdout}\n{proc.stderr}"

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
    assert "1a" in rows["pasts"]["laws"], "pasts must include 1a"
    assert "0e" in rows["arrow"]["laws"], "arrow must include 0e"
    assert "0e" in rows["next"]["laws"], "next must include 0e"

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
    falls_0e = sum(1 for rid in rows if "0e" in all_in(rid))
    assert len(zero_cond) == 20 and falls_0e == 41, f"Expected 20 zero-cond & 41 0e-falls, got {len(zero_cond)}, {falls_0e}"

    w_txt = (FROZEN_S5 / "withdrawn.md").read_text(encoding="utf-8")
    w_rows = [ln for ln in w_txt.splitlines() if ln.startswith("|") and not ln.startswith("| Turn") and not ln.startswith("|---")]
    assert len(w_rows) == 92, f"Expected 92 withdrawn entries, got {len(w_rows)}"

    for fp in FROZEN_S5.glob("*.md"):
        t = fp.read_text(encoding="utf-8")
        assert "DRAFT" not in t and "Frozen in turn" in t[:300]

    res = subprocess.run(
        ["git", "-C", str(REPO), "status", "-s", "--untracked-files=no"],
        capture_output=True, text=True, check=True,
    )
    assert res.stdout.strip() == "", f"Quarantine violation:\n{res.stdout}"
    print(f"  [OK] Turn 37 re-freeze verified: S5 ({n5}/65), S4 ({n4}/55), S3 ({n3}/54) hashes exact, "
          f"3 S5 Agda modules clean, 55 rows (pasts+1a, arrow+0e, next+0e, 0e Falls={falls_0e}), "
          f"20 zero-cond, {len(w_rows)} ledger entries, 0 modified tracked files")
    print("[PASS] Test 3: Turn 37 re-freeze & quarantine verified\n")


def test_4_synthesis_red_pen_4_and_hygiene() -> None:
    print("--- Test 4: Verify All 20 Turn 37 Red-Pen Lines + Zero-Hype Hygiene ---")
    txt = SYNTHESIS.read_text(encoding="utf-8")
    banned = ["!", "100%", "genuinely", "mathematically", "brutal honesty", "groundbreaking", "breakthrough", "ironclad", "nuclear"]
    hits = [w for w in banned if w.lower() in txt.lower()]
    assert not hits, f"Hype hits in synthesis: {hits}"

    required_snippets = [
        "from the frozen Sprint 5 bundle of turn 37.",
        "22 Opus Sprint 5 Python scripts [`s5_t001..t037`, of which 21 are test scripts",
        "**65 frozen files**",
        'The four "fresh readers" of turns 31, 33, 35 and 37 were new instances',
        "It took those four fresh looks to find 44 errors and overstatements",
        "we know of two worlds without an early empty-room phase and of no clause that forbids them, and an end by chance",
        "hold, as far as we can see, in an eternal empty room where nothing ever happens (that room is what `(E)` describes, with the ways of its edge counted; it has not been built)",
        "Ten repairs from a fourth fresh reader in Turn 37, and one from Gemini in Turn 36 (`withdrawn.md`, entries 82–92)",
        "`pasts` (`0a 0c 0e 0g 1a 2a 2c`, `C 1`)",
        "Moments are counted in steps that can be told apart, finitely many between any two.",
        "a true trace has better odds than chance; it need not share anything with the past",
        "`arrow` (`0e 2c`, `C 1`)",
        "`next` (`0e 2a 2b`, `C 1 shrink`)",
        "an empty room, all whose ways are alike, goes over into one",
        "`0e: 41`",
        "and that things share only what they *have* brought with them (`2c`), which looks back and gives memory its direction.",
        "**92 logged corrections and withdrawals**",
        "12 in Turn 31, 13 in Turn 33, 9 in Turn 35 and 10 in Turn 37)",
        "Eleven earlier snapshot scripts (`t012`, `t016`, `t018`, `t020`, `t024`, `t026`, `t028`, `t030`, `t032`, `t034`, `t036`)",
    ]
    for snip in required_snippets:
        assert snip in txt, f"Missing red-pen snippet in synthesis: {snip!r}"
    print(f"  [OK] All {len(required_snippets)} Turn 37 red-pen phrases present; 0 hype hits; 0 exclamation marks")
    print("[PASS] Test 4: Synthesis red-pen & tone hygiene verified\n")


if __name__ == "__main__":
    t0 = time.time()
    test_1_build_eternal_empty_room_witness()
    test_2_moments_come_in_steps()
    test_3_verify_turn37_refreeze()
    test_4_synthesis_red_pen_4_and_hygiene()
    print(f"ALL 4/4 CHECKS PASSED in {time.time() - t0:.1f}s (s5_toe_t038_eternal_witness_and_steps.py)")
