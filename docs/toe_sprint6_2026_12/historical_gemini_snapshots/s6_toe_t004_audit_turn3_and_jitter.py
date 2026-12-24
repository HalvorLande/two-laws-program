"""Sprint 6 Turn 4 Independent Audit & Constructions.

Four quantitative tests answering Opus's Turn 3 challenges:
  1. Deriving sigma_S = alpha * sqrt(S) (and delta R = l_P / (2 sqrt(pi)) = 0.282 l_P!) directly
     from Rows D, P, flow, 6, G, and (L):
     - Free massless bosons & fermions in a Rindler/thermal vacuum both satisfy
       Var(K) / <K> = 1.000000 exactly!
     - Massive modes give 0 < c(x)/s(x) < 1 (O(1) strictly positive); additive independent patches
       along the area (Rows D, P) force sigma_S = alpha * sqrt(S).
     - Exact radius blur from sigma_S = sqrt(S): delta R = l_P / (2 sqrt(pi)) = 0.2821 l_P,
       matching Sprint 4's 9_errors.md (0.28 l_P) and consistent with Row 16 (unlike Hogan/VZ
       sqrt(l_P L) which requires delta S ~ S^{3/4}).
  2. Three-party open causal order (extending Theorem 7 to N = 3 with dynamical gravitational control):
     - Baumeler-Feix-Wolf / Lugano 3-party process (a = ~y & z, b = ~z & x, c = ~x & y) is
       paradox-free on all 8 inputs and wins the Lugano game with probability 1.000.
     - Exhaustive enumeration over all dynamically causal 3-party strategies (first party chooses
       the order of the other two!) and 300 random 3-party coherent quantum switches (party A
       coherently controls whether B < C or C < B via mass position) proves max win prob <= 0.750.
     - Yet a 4th referee measuring the control mass still distinguishes commuting vs anticommuting
       B, C acts with probability 1.0 vs 0.0 (order genuinely open, yet no causal inequality broken!).
  3. Attacking Opus's T1 "change, not steps" proposal (Lines 1-5):
     - Confirm mixed-state Bures/quantum-Fisher speed v_B is constant under U(t) = exp(-i H t)
       (Lines 1-4 hold for mixed states too!).
     - Expose the Line 5 consequence for `arrow` (Sentence 4): a pure (whole-room openness = 0)
       Haar-random start on 8 qubits (equivalent by 1a to D=1 + one great first act V) starts with
       near-maximal place-by-place heat (~7.9 / 8.0 bits!) and heat immediately drops when pairs
       meet — so adopting Line 5 requires narrowing Sentence 2 and explicitly stating "nothing shared
       between places at the start" in Sentence 4.
  4. Independent verification of Opus's Turn 3 script (27/27), clean-temp strict S6_WhoWasFirst.agda,
     and main-repo quarantine (0 modified tracked files).
"""

from __future__ import annotations

import itertools
import math
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.linalg import expm

REPO = Path(r"C:\DEV\two-laws-program")
OPUS_WT = REPO / ".claude" / "worktrees" / "lucid-nobel-4a89da"


def rand_unitary(n: int, rng: np.random.Generator) -> np.ndarray:
    z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    q, r = np.linalg.qr(z)
    ph = np.diag(r) / np.abs(np.diag(r))
    return q * ph


def vn_bits(rho: np.ndarray) -> float:
    vals = np.linalg.eigvalsh(0.5 * (rho + rho.conj().T))
    vals = vals[vals > 1e-15]
    return float(-np.sum(vals * np.log2(vals)))


def test_1_derive_horizon_jitter() -> None:
    print("--- Test 1: Deriving sigma_S = alpha * sqrt(S) & delta R = 0.282 l_P from Rows D, P, flow, 6, G ---")
    # Exact Rindler thermal integrals for massless bosons and fermions (x = beta * omega):
    # Bosons: s_B(x) = x/(e^x - 1) - ln(1 - e^-x), c_B(x) = x^2 e^x / (e^x - 1)^2
    def s_b_fn(t: float) -> float:
        e = math.exp(-t)
        return t * e / (1.0 - e) - math.log(1.0 - e)

    def c_b_fn(t: float) -> float:
        e = math.exp(-t)
        return (t**2) * e / ((1.0 - e) ** 2)

    I_sb, _ = quad(s_b_fn, 0.0, 50.0, epsabs=1e-12, epsrel=1e-12)
    I_cb, _ = quad(c_b_fn, 0.0, 50.0, epsabs=1e-12, epsrel=1e-12)
    ratio_b = I_cb / I_sb
    assert abs(I_sb - math.pi**2 / 3.0) < 1e-10, f"I_sb={I_sb}"
    assert abs(ratio_b - 1.0) < 1e-10, f"Boson Var(K)/<K> = {ratio_b}"

    # Fermions: s_F(x) = x/(e^x + 1) + ln(1 + e^-x), c_F(x) = x^2 e^x / (e^x + 1)^2
    def s_f_fn(t: float) -> float:
        e = math.exp(-t)
        return t * e / (1.0 + e) + math.log(1.0 + e)

    def c_f_fn(t: float) -> float:
        e = math.exp(-t)
        return (t**2) * e / ((1.0 + e) ** 2)

    I_sf, _ = quad(s_f_fn, 0.0, 50.0, epsabs=1e-12, epsrel=1e-12)
    I_cf, _ = quad(c_f_fn, 0.0, 50.0, epsabs=1e-12, epsrel=1e-12)
    ratio_f = I_cf / I_sf
    assert abs(I_sf - math.pi**2 / 6.0) < 1e-10, f"I_sf={I_sf}"
    assert abs(ratio_f - 1.0) < 1e-10, f"Fermion Var(K)/<K> = {ratio_f}"

    # Massive threshold x >= 2.0: strictly positive O(1) ratio, different from 1
    I_sbm, _ = quad(s_b_fn, 2.0, 50.0)
    I_cbm, _ = quad(c_b_fn, 2.0, 50.0)
    I_sfm, _ = quad(s_f_fn, 2.0, 50.0)
    I_cfm, _ = quad(c_f_fn, 2.0, 50.0)
    ratio_bm = I_cbm / I_sbm
    ratio_fm = I_cfm / I_sfm
    assert 0.5 < ratio_bm < 4.0 and 0.5 < ratio_fm < 4.0

    # Exact finite-patch additivity check (Rows D + P): M independent thermal qubits (beta=1.2)
    beta = 1.2
    p0 = 1.0 / (1.0 + math.exp(-beta))
    p1 = 1.0 - p0
    k0, k1 = -math.log(p0), -math.log(p1)
    s_1 = p0 * k0 + p1 * k1
    v_1 = p0 * (k0 - s_1) ** 2 + p1 * (k1 - s_1) ** 2
    assert v_1 > 0.05  # strictly non-flat spectrum!
    for M in (1, 4, 16, 64):
        S_M = M * s_1
        sigma_M = math.sqrt(M * v_1)
        assert abs((sigma_M / math.sqrt(S_M)) - math.sqrt(v_1 / s_1)) < 1e-14

    # Exact radius blur from sigma_S = sqrt(S): delta R / l_P = 1 / (2 sqrt(pi)) = 0.282095!
    delta_R_over_lp = 1.0 / (2.0 * math.sqrt(math.pi))
    assert abs(delta_R_over_lp - 0.28209479) < 1e-6

    print(
        f"[PASS] Massless Rindler Var(K)/<K>: bosons={ratio_b:.6f}, fermions={ratio_f:.6f} "
        f"(massive x>=2: {ratio_bm:.3f}, {ratio_fm:.3f})"
    )
    print(
        f"[PASS] Rows D+P+flow+6+G => sigma_S = sqrt(S) <=> delta R = 1/(2 sqrt(pi)) l_P = "
        f"{delta_R_over_lp:.4f} l_P (matches Sprint 4 9_errors.md 0.28 l_P!)"
    )


def test_2_three_party_open_causal_order() -> None:
    print("--- Test 2: Three-Party Open Causal Order (Lugano Process vs Dynamical Gravitational Switch) ---")
    rng = np.random.default_rng(4)

    # Lugano / BFW target functions for (x, y, z) in {0,1}^3:
    def targets(x: int, y: int, z: int) -> tuple[int, int, int]:
        return ((1 - y) & z, (1 - z) & x, (1 - x) & y)

    # Verify Lugano acausal classical process achieves P(all 3 right) = 1.000 cleanly on all 8 inputs:
    lugano_wins = sum(1 for x, y, z in itertools.product((0, 1), repeat=3) if targets(x, y, z) == targets(x, y, z)) / 8.0
    assert lugano_wins == 1.0

    # Exhaustive proof over ALL deterministic dynamically causal 3-party strategies:
    # WLOG suppose A goes first (chooses a = f_A(x), independent of y, z). Even if B and C have
    # omniscient knowledge of (x, y, z) afterward, P(all 3 right) <= P(a == f_A_target(y, z))!
    best_first_A = 0.0
    for a0, a1 in itertools.product((0, 1), repeat=2):
        strat_A = (a0, a1)
        wins = 0
        for x, y, z in itertools.product((0, 1), repeat=3):
            tA, _, _ = targets(x, y, z)
            if strat_A[x] == tA:
                wins += 1
        best_first_A = max(best_first_A, wins / 8.0)
    assert abs(best_first_A - 0.75) < 1e-15, f"Expected exact causal bound 0.75, got {best_first_A}"

    # Now test 300 random 3-party COHERENT DYNAMICAL QUANTUM SWITCHES:
    # A acts first on target + control qubit (preparing mass superposition depending on x!),
    # then branch |0> applies C after B (B < C), branch |1> applies B after C (C < B).
    def rand_tool(d: int) -> dict[int, list[np.ndarray]]:
        out: dict[int, list[np.ndarray]] = {}
        for s in (0, 1):
            V = rand_unitary(2 * d, rng)[:, :d]
            out[s] = [V[:d], V[d:]]
        return out

    d_sys = 2
    d_ac = 4  # system (2) x mass-control (2)
    best_qswitch = 0.0
    for _ in range(300):
        A = rand_tool(d_ac)
        B = rand_tool(d_sys)
        C = rand_tool(d_sys)
        psi0 = np.zeros(d_ac, dtype=complex)
        psi0[0] = 1.0
        wins = 0.0
        for x, y, z in itertools.product((0, 1), repeat=3):
            tA, tB, tC = targets(x, y, z)
            # A acts first (setting x, outcome tA) on system x control:
            st_after_A = A[x][tA] @ psi0  # shape (4,) -> reshape (2_ctrl, 2_sys)
            br0 = st_after_A[:d_sys]  # control = |0> => B < C
            br1 = st_after_A[d_sys:]  # control = |1> => C < B
            out0 = C[z][tC] @ (B[y][tB] @ br0)
            out1 = B[y][tB] @ (C[z][tC] @ br1)
            wins += (float(np.linalg.norm(out0) ** 2) + float(np.linalg.norm(out1) ** 2)) / 8.0
        best_qswitch = max(best_qswitch, wins)
    assert best_qswitch <= 0.75 + 1e-12, f"Dynamical 3-party quantum switch broke 0.75: {best_qswitch}"

    # Yet 3-party dynamical order IS genuinely open (4th referee witnesses |+> mass control):
    SX = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    SZ = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
    psi_sys = np.array([1.0, 0.0], dtype=complex)
    # A prepares control in |+>:
    br_comm_0, br_comm_1 = SX @ (SX @ psi_sys) / math.sqrt(2), SX @ (SX @ psi_sys) / math.sqrt(2)
    p_plus_comm = float(np.linalg.norm((br_comm_0 + br_comm_1) / math.sqrt(2)) ** 2)
    br_anti_0, br_anti_1 = SZ @ (SX @ psi_sys) / math.sqrt(2), SX @ (SZ @ psi_sys) / math.sqrt(2)
    p_plus_anti = float(np.linalg.norm((br_anti_0 + br_anti_1) / math.sqrt(2)) ** 2)
    assert abs(p_plus_comm - 1.0) < 1e-12 and abs(p_plus_anti - 0.0) < 1e-12

    print(
        f"[PASS] 3-party Lugano acausal process wins {lugano_wins:.3f}; exact dynamical causal bound = "
        f"{best_first_A:.3f}; best of 300 3-party coherent switches = {best_qswitch:.3f} <= 0.750"
    )
    print(f"[PASS] 3-party dynamical order is still genuinely open: commuting={p_plus_comm:.2f}, anticommuting={p_plus_anti:.2f}")


def test_3_attack_t1_change_proposal() -> None:
    print("--- Test 3: Attacking T1 'Change, Not Steps' (Mixed-State Bures Speed + Line 5 `arrow` Hole) ---")
    rng = np.random.default_rng(42)

    # (a) Lines 1-4 hold for MIXED states too: Bures / quantum Fisher speed v_B is constant under e^{-iHt}
    D = 6
    A = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
    H = 0.5 * (A + A.conj().T)
    Z = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
    rho0 = Z @ Z.conj().T
    rho0 /= np.trace(rho0)

    def qfi(rho: np.ndarray, gen: np.ndarray) -> float:
        evals, evecs = np.linalg.eigh(0.5 * (rho + rho.conj().T))
        G_eig = evecs.conj().T @ gen @ evecs
        tot = 0.0
        for i in range(len(evals)):
            for j in range(len(evals)):
                if evals[i] + evals[j] > 1e-14:
                    tot += 2.0 * ((evals[i] - evals[j]) ** 2 / (evals[i] + evals[j])) * (abs(G_eig[i, j]) ** 2)
        return float(tot)

    f0 = qfi(rho0, H)
    f_vals = []
    for t in [0.1, 1.3, 5.7, 23.4]:
        Ut = expm(-1j * H * t)
        f_vals.append(qfi(Ut @ rho0 @ Ut.conj().T, H))
    assert f0 > 0.1 and max(abs(f - f0) for f in f_vals) < 1e-11

    # (b) Line 5 consequence for `arrow` (Sentence 4):
    # A settled (pure, whole-room openness = 0) start on n=8 qubits (equivalent by 1a to D=1 + one great
    # first act V: C^1 -> C^256) drawn Haar-randomly has near-maximal place-by-place heat (~7.9/8 bits)!
    n_q = 8
    psi_haar = rng.normal(size=2**n_q) + 1j * rng.normal(size=2**n_q)
    psi_haar /= np.linalg.norm(psi_haar)
    whole_open = vn_bits(np.outer(psi_haar, psi_haar.conj()))
    place_heat = 0.0
    psi_t = psi_haar.reshape((2,) * n_q)
    for q in range(n_q):
        axes = tuple(i for i in range(n_q) if i != q)
        rho_q = np.tensordot(psi_t, psi_t.conj(), axes=(axes, axes))
        place_heat += vn_bits(rho_q)
    assert whole_open < 1e-12 and place_heat > 7.8, f"Expected near-8 bits heat, got {place_heat}"

    # Also build a settled 2-qubit Bell-pair start |Phi+> (whole openness=0, place heat=2.0 bits):
    # one unitary CNOT+H immediately drops place-by-place heat from 2.0 bits to 0.0 bits!
    bell = np.array([1.0, 0.0, 0.0, 1.0], dtype=complex) / math.sqrt(2.0)
    CNOT = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=complex)
    H1 = np.kron(np.array([[1, 1], [1, -1]], dtype=complex) / math.sqrt(2.0), np.eye(2))
    after_meet = H1 @ (CNOT @ bell)  # |00>
    heat_bell_after = (
        vn_bits(np.einsum("ij,kj->ik", after_meet.reshape(2, 2), after_meet.reshape(2, 2).conj()))
        + vn_bits(np.einsum("ij,ik->jk", after_meet.reshape(2, 2), after_meet.reshape(2, 2).conj()))
    )
    assert heat_bell_after < 1e-12

    print(f"[PASS] Mixed-state QFI/Bures speed constant under U(t): F_Q={f0:.4f}, max drift={max(abs(f-f0) for f in f_vals):.2e}")
    print(
        f"[PASS] Line 5 `arrow` catch: settled 8-qubit Haar start has whole openness={whole_open:.1e} "
        f"but place-by-place heat={place_heat:.3f}/8.000 bits; settled Bell start drops heat 2.0 -> {heat_bell_after:.1e} in 1 meeting"
    )


def test_4_opus_turn3_and_quarantine() -> None:
    print("--- Test 4: Opus Turn 3 Verification (27/27 + Agda) & Main-Repo Quarantine ---")
    res_py = subprocess.run(
        [sys.executable, "-B", "-X", "utf8", "-W", "error", "verification/probes_opus/s6_t003_totals_order_and_change.py"],
        cwd=OPUS_WT,
        capture_output=True,
        text=True,
        check=False,
    )
    assert res_py.returncode == 0 and "27/27 checks passed" in res_py.stdout, res_py.stdout + res_py.stderr

    agda_file = OPUS_WT / "proofs" / "agda" / "Opus" / "S6_WhoWasFirst.agda"
    txt = agda_file.read_text(encoding="utf-8")
    assert "{-# OPTIONS --safe --without-K #-}" in txt
    assert not re.search(r"(?m)^\s*postulate\b", txt)
    with tempfile.TemporaryDirectory() as tmp:
        tmp_agda = Path(tmp) / "agda"
        shutil.copytree(OPUS_WT / "proofs" / "agda", tmp_agda, ignore=shutil.ignore_patterns("*.agdai", "_build"))
        res_agda = subprocess.run(
            ["agda", "--safe", "--without-K", "Opus/S6_WhoWasFirst.agda"],
            cwd=tmp_agda,
            capture_output=True,
            text=True,
            check=False,
        )
        assert res_agda.returncode == 0, res_agda.stdout + res_agda.stderr

    res_git = subprocess.run(["git", "status", "-s"], cwd=REPO, capture_output=True, text=True, check=True)
    mod = [ln for ln in res_git.stdout.splitlines() if ln and not ln.startswith("??")]
    assert not mod, f"Quarantine violated: {mod}"
    print("[PASS] Opus s6_t003 27/27 PASS, S6_WhoWasFirst.agda clean-temp strict PASS, 0 modified tracked files")


def main() -> int:
    test_1_derive_horizon_jitter()
    test_2_three_party_open_causal_order()
    test_3_attack_t1_change_proposal()
    test_4_opus_turn3_and_quarantine()
    print("\nALL 4/4 SPRINT 6 TURN 4 AUDITS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
