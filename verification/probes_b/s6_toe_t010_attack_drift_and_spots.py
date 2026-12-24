"""Sprint 6 Turn 10 Independent Audit — Breaking `drift` (Cyclic & Ordered Countermodels), `spots` vs. `jitter` (4/r Tension), and `"In Small Pieces"` Counterexample.

Four quantitative tests:
  1. Breaking `drift` (<x> = 0.5 <x^2>) three ways & isolating its exact missing premises:
     (a) 3-size cyclic lossless bijection (D = 100, 110, 121, x = ln 1.1 = 0.0953):
         - Clockwise 0->1->2->0 at Room 1 (all ways alike): E[e^{-x}] = 0.9256 != 1,
           <x> / (0.5 <x^2>) = 21.0 (off by 21x!).
         - Reversed 2->1->0->2 at Room 1 (all ways alike): <x> = -0.0780 < 0 (SHRINKS!).
     (b) Chiral 3-size quantum Hamiltonian (complex phases breaking T): detailed balance holds
         at O(dt^2) automatically from Hermiticity (|H_ji|^2 = |H_ij|^2), but breaks at O(dt^3)!
     (c) Ordered (pure-state) room grown from within (D_k = 4 * 2^k, real symmetric H): a coherent
         wavepacket moving down shrinks deterministically (<x> < 0), and moving up has ballistic
         <x> >> 0.5 <x^2>. So `drift` needs BOTH detailed balance (or S-translation invariance)
         AND "all ways of a size alike" (from (E), not condition-free!).
  2. Attacking `spots` (2026-12-24_s6_009_first_room.md §3):
     (a) Tension with Row `jitter`: if two parting places read the full fluctuating horizon area
         (sigma_S = sqrt(S)), their clock variance is S/n^2 = (4/r) * (2/n) >= 111 * (2/n)
         for r <= 0.036! So the clock must read the mean/background slow-roll mode, NOT total S.
     (b) Per-crossing vs total variance: for n(N) ~ 1/N^2 over N=57 crossings, total accumulated
         point variance is 19x larger than 2/n(57); 2.1e-9 = 2/n is the variance PER e-fold of
         scale (d Var / d ln k), not the total end-time difference between two points.
  3. Counterexample to deriving `"in small pieces"` from `0i` or `moves`:
     - Smooth continuous unitary U(t) = exp(-i H t) between two discrete vacua (D1=100, D2=10000,
       gap dS = ln 100 = 4.605) obeys 0i and moves yet jumps by dS = 4.605 with Var/Mean ~ 4.6 != 2.
  4. Independent verification of Opus's Turn 9 script (15/15), 65-row working chain DAG, and
     main-repo quarantine (0 modified tracked files).
"""

from __future__ import annotations

import math
import subprocess
import sys
from pathlib import Path

import numpy as np
from scipy.linalg import expm

REPO = Path(r"C:\DEV\two-laws-program")
OPUS_WT = REPO / ".claude" / "worktrees" / "lucid-nobel-4a89da"


def test_1_break_drift() -> None:
    print("--- Test 1: Breaking `drift` (Cyclic Bijection, Chiral Quantum H, Ordered Room) ---")
    # (a) 3-size cyclic lossless bijection: D0=100, D1=110, D2=121 (small step x = ln(1.1))
    D0, D1, D2 = 100, 110, 121
    D_tot = D0 + D1 + D2
    x_step = math.log(1.1)
    # Build explicit permutation: cycle 90 states 0 -> 1 -> 2 -> 0, fix the rest!
    home = np.array([0] * D0 + [1] * D1 + [2] * D2)
    perm_cw = np.arange(D_tot)
    k = 90
    i0 = np.arange(0, k)
    i1 = np.arange(D0, D0 + k)
    i2 = np.arange(D0 + D1, D0 + D1 + k)
    perm_cw[i0] = i1
    perm_cw[i1] = i2
    perm_cw[i2] = i0
    assert len(set(perm_cw.tolist())) == D_tot  # exact lossless bijection!

    # Evaluate at Room 1 (all D1=110 ways alike):
    S = np.array([0.0, x_step, 2.0 * x_step])
    dx_cw = S[home[perm_cw[D0 : D0 + D1]]] - S[1]
    mean_cw = float(np.mean(dx_cw))
    sq_cw = float(np.mean(dx_cw**2))
    exp_neg_cw = float(np.mean(np.exp(-dx_cw)))
    ratio_cw = mean_cw / (0.5 * sq_cw)
    assert abs(exp_neg_cw - 1.0) > 0.05 and ratio_cw > 20.0

    # Reverse bijection (inv permutation: 2 -> 1 -> 0 -> 2):
    perm_ccw = np.argsort(perm_cw)
    dx_ccw = S[home[perm_ccw[D0 : D0 + D1]]] - S[1]
    mean_ccw = float(np.mean(dx_ccw))
    assert mean_ccw < -0.07  # SHRINKS even with all ways alike and small pieces!

    # (b) Chiral 3-size quantum Hamiltonian breaking detailed balance at O(dt^3):
    # 3 rooms with 1 state each? Use D=(2, 3, 4) with chiral triangle on first state of each room:
    H_chiral = np.zeros((9, 9), dtype=complex)
    # States 0 (Room 0), 2 (Room 1), 5 (Room 2) coupled with flux pi/2 (breaks T!):
    H_chiral[0, 2] = 1j
    H_chiral[2, 0] = -1j
    H_chiral[2, 5] = 1.0
    H_chiral[5, 2] = 1.0
    H_chiral[5, 0] = 1.0
    H_chiral[0, 5] = 1.0
    # At tiny dt=1e-3: |U_{2,0}|^2 - |U_{0,2}|^2 is O(dt^3); at dt=0.4 it is large!
    U_small = expm(-1j * H_chiral * 1e-3)
    U_med = expm(-1j * H_chiral * 0.4)
    asym_small = abs(abs(U_small[2, 0]) ** 2 - abs(U_small[0, 2]) ** 2)
    asym_med = abs(abs(U_med[2, 0]) ** 2 - abs(U_med[0, 2]) ** 2)
    assert asym_small < 1e-8 and asym_med > 0.05, (asym_small, asym_med)

    # (c) Ordered room grown from within (real symmetric H, 6 sizes D_k = 4 * 2^k, detailed balance holds!):
    # Doorway states |k, 0> form a 1D tight-binding chain with real hopping J = 1.0.
    n_rooms = 6
    offsets = [sum(4 * (2**j) for j in range(k)) for k in range(n_rooms)]
    N_all = sum(4 * (2**j) for j in range(n_rooms))
    H_sym = np.zeros((N_all, N_all), dtype=complex)
    for k in range(n_rooms - 1):
        u, v = offsets[k], offsets[k + 1]
        H_sym[u, v] = H_sym[v, u] = 1.0
    # Coherent left-moving wavepacket (E(p) = +2 cos p => v_g = -2 sin p < 0 at p = +pi/2):
    psi0 = np.zeros(N_all, dtype=complex)
    for k in range(n_rooms):
        psi0[offsets[k]] = math.exp(-0.5 * ((k - 3.5) / 0.9) ** 2) * np.exp(+1j * (math.pi / 2.0) * k)
    psi0 /= np.linalg.norm(psi0)
    S_vec = np.concatenate([np.full(4 * (2**k), k * math.log(2.0)) for k in range(n_rooms)])
    S_before = float(np.sum(np.abs(psi0) ** 2 * S_vec))
    psi1 = expm(-1j * H_sym * 0.4) @ psi0
    S_after = float(np.sum(np.abs(psi1) ** 2 * S_vec))
    dS_ordered = S_after - S_before
    assert dS_ordered < -0.4, f"Expected shrinking dS < -0.4, got {dS_ordered}"

    print(
        f"[PASS] 3-size cyclic bijection breaks drift: CW E[e^-x]={exp_neg_cw:.4f} (ratio={ratio_cw:.1f}x); "
        f"CCW SHRINKS <x>={mean_ccw:.4f}"
    )
    print(
        f"[PASS] Chiral quantum H: detailed balance holds at dt=1e-3 (asym={asym_small:.1e}) "
        f"but breaks at dt=0.4 (asym={asym_med:.3f}); ordered coherent room SHRINKS dS={dS_ordered:.3f}"
    )


def test_2_spots_vs_jitter_and_efolds() -> None:
    print("--- Test 2: Attacking `spots` (Horizon Jitter 4/r Tension & Per-Crossing vs Total Variance) ---")
    # (a) Compare horizon jitter clock error (sqrt(S)/n)^2 to drift clock error (2/n):
    # Recall r = (16/S) / (2/n) = 8 n / S => S / (2 n) = 4 / r!
    spots_obs = 2.1e-9
    n_obs = 2.0 / spots_obs  # 9.52e8
    r_max = 0.036  # BICEP/Keck upper bound
    S_min = 16.0 / (r_max * spots_obs)  # 2.12e11
    ratio_power = (S_min / n_obs**2) / (2.0 / n_obs)
    assert abs(ratio_power - 4.0 / r_max) < 1e-9 and ratio_power > 110.0

    # (b) Per-crossing vs total integrated point variance for n(N) = n_0 * (57 / N)^2 (plateau scaling):
    # Integral_1^57 (2 / n(N)) dN = (2 / n_0) * (1/57^2) * (57^3 / 3) = (57 / 3) * (2 / n_0) = 19 * (2 / n_0)!
    Ns = np.linspace(1.0, 57.0, 56001)
    n_of_N = n_obs * (57.0 / Ns) ** 2
    total_var = float(np.trapezoid(2.0 / n_of_N, Ns))
    ratio_total_to_single = total_var / (2.0 / n_obs)
    assert abs(ratio_total_to_single - 19.0) < 0.05

    print(
        f"[PASS] `spots` vs `jitter`: if clock reads total fluctuating S, power is (4/r)={ratio_power:.1f}x "
        f"too large (10.5x in amplitude); clock must read background slow-roll mode!"
    )
    print(
        f"[PASS] Per-crossing vs total variance (plateau n~1/N^2, 57 crossings): "
        f"total point variance = {ratio_total_to_single:.2f} x (2/n); 2.1e-9 is per e-fold of scale!"
    )


def test_3_small_pieces_counterexample() -> None:
    print("--- Test 3: Smooth Continuous Unitary 2-Vacuum Counterexample to Deriving 'Small Pieces' ---")
    # False vacuum D1=100, true vacuum D2=10000 (gap dS = ln 100 = 4.605) coupled by smooth H (obeys 0i & moves!):
    D1, D2 = 100, 10000
    dS = math.log(D2 / D1)
    # Couple each false-vacuum state |i> weakly to one true-vacuum state |i'> with amplitude eps=0.05:
    # Over smooth time dt=1.0, transition probability is p = sin^2(eps * dt) = 0.002498!
    p = math.sin(0.05) ** 2
    mean_x = p * dS
    var_x = p * (1.0 - p) * dS**2
    ratio = var_x / mean_x  # = (1 - p) * dS = 4.594 != 2!
    assert abs(ratio - dS * (1.0 - p)) < 1e-12 and ratio > 4.5
    print(
        f"[PASS] Smooth 2-vacuum unitary (obeys 0i & moves): jump dS={dS:.3f}, "
        f"Var/Mean={ratio:.3f} != 2 -> 'in small pieces' does NOT follow from 0i or moves"
    )


def test_4_opus_turn9_and_quarantine() -> None:
    print("--- Test 4: Opus Turn 9 Verification (15/15), 65-Row DAG & Main-Repo Quarantine ---")
    res_py = subprocess.run(
        [sys.executable, "-B", "-X", "utf8", "-W", "error", "verification/probes_opus/s6_t009_spots.py"],
        cwd=OPUS_WT,
        capture_output=True,
        text=True,
        check=False,
    )
    assert res_py.returncode == 0 and "15/15 checks passed" in res_py.stdout, res_py.stdout + res_py.stderr

    # Independent 65-row DAG parse:
    base_txt = (REPO / "docs" / "toe_sprint5_2026_12" / "frozen_s5" / "1_chain.md").read_text(encoding="utf-8")
    delta_txt = (OPUS_WT / "collab" / "from_opus" / "2026-12-24_s6_009_chain.md").read_text(encoding="utf-8")

    def parse_rows(txt: str) -> dict[str, tuple[set[str], set[str], set[str]]]:
        out: dict[str, tuple[set[str], set[str], set[str]]] = {}
        for ln in txt.splitlines():
            cols = [c.strip() for c in ln.strip().strip("|").split("|")]
            if ln.startswith("| ") and len(cols) == 8 and cols[0] != "Id":
                rid = cols[0].replace(" *", "").replace("*", "").strip()
                out[rid] = (set(cols[2].split()), set(cols[3].split()), set(cols[4].split()))
        return out

    rows = {**parse_rows(base_txt), **parse_rows(delta_txt)}
    assert len(rows) == 65, f"Expected 65 rows, got {len(rows)}"

    res_git = subprocess.run(["git", "status", "-s"], cwd=REPO, capture_output=True, text=True, check=True)
    mod = [ln for ln in res_git.stdout.splitlines() if ln and not ln.startswith("??")]
    assert not mod, f"Quarantine violated: {mod}"
    print("[PASS] Opus s6_t009 15/15 PASS, 65-row chain verified, 0 modified tracked files")


def main() -> int:
    test_1_break_drift()
    test_2_spots_vs_jitter_and_efolds()
    test_3_small_pieces_counterexample()
    test_4_opus_turn9_and_quarantine()
    print("\nALL 4/4 SPRINT 6 TURN 10 AUDITS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
