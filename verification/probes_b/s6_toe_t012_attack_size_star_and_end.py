"""Sprint 6 Turn 12 Independent Audit — Attacking Row `size` (Moving/Meeting Viewpoints & Jittering Total), Infalling Star Ripples, and Early-Clock Waterfall End.

Four quantitative tests:
  1. Attacking Row `size` (`2026-12-24_s6_011_two_sizes.md`):
     (a) Moving viewpoint / two viewpoints meeting (`Mine_1`, `Overlap`, `Far_2`):
         - Moving from P_1 to P_2 = P_1 U Overlap (or meeting Bob who holds Overlap) DOES reveal
           an open size of the old non-permanent edge E_1 (1.00 vs 0.50), because E_1 ceased to
           be an edge;
         - An open size of the true joint causal edge E_12 (correlated with Far_2) STILL matches
           dice to < 1e-13!
     (b) Jittering-total subtlety: if the baseline total T = A + H_side is open ON YOUR SIDE
         (not traced out on the far side), commuting with H_side alone does NOT kill coherence
         between different A = T - H_side (> 0.2 difference!). So `size` needs T fixed or traced
         out on the far side.
  2. A star that has fallen in or not (and its gravitational-wave ripples):
     - Area-jitter threshold: m_area = m_P / (4 sqrt(pi)) = 0.141 m_P = 3.07 ug (independent of M).
     - Microstate-orthogonality threshold: E_micro ~ k_B T_H = hbar c^3 / (8 pi G M)
       (~1.1e-47 kg for solar-mass BH — 41 orders lighter than 3 ug!).
     - Explicit BH + infalling particle + GW ripple model: even with ZERO area shift (m << 3 ug),
       an excitation with E >> k_B T_H creates orthogonal BH microstates and decoheres the outside
       GW ripples into classical dice (coherence = 0.00e+00), whereas a soft coherent pulse
       (|alpha|^2 = 0.2) retains coherence exp(-0.1) = 0.905!
  3. Early-clock / hybrid waterfall end of the first room (`4/r` bites!):
     - For S_end = 2.12e11 (r = 0.036):
       * Standard slow-roll end (eps_end = 1): dt_jitter = 1.09e-6 crossings (1/1770 of spots power).
       * Hybrid waterfall at eps_end = eps_part = 2.25e-3: dt_jitter = 4.83e-4 crossings
         (10.5x amplitude / 111x power of CMB spots — `4/r` bites!).
       * Ultra-slow waterfall (eps_end <= 1.09e-6): dt_jitter >= 1.0 crossing (O(1) small-scale
         reheating spikes / PBH overproduction if trigger reads horizon area directly!).
  4. Independent verification of Opus's Turn 11 script (20/20), 66-row chain, and main-repo quarantine.
"""

from __future__ import annotations

import math
import subprocess
import sys
from pathlib import Path

import numpy as np

REPO = Path(r"C:\DEV\two-laws-program")
OPUS_WT = REPO / ".claude" / "worktrees" / "lucid-nobel-4a89da"

G_N = 6.674e-11
HBAR = 1.0546e-34
C_LIGHT = 2.998e8
M_P = math.sqrt(HBAR * C_LIGHT / G_N)
M_SUN = 1.989e30


def test_1_attack_row_size() -> None:
    print("--- Test 1: Attacking Row `size` (Moving/Meeting Viewpoints & Open-Total Subtlety) ---")
    # (a) 3-subsystem world: Mine_1 (2 states: E=0,1), Overlap (2 states: E=0,1), Far_2 (3 states: edge_2 = 0,1,2)
    # Case 1: Old edge E_1 is open because of superposition between Mine_1 and Overlap, with SAME Far_2 (edge_2=1):
    # |psi_old> = (|0>_M1 |1>_Ov + |1>_M1 |0>_Ov)/sqrt(2) x |1>_F2
    psi_old = np.zeros((2, 2, 3), dtype=complex)
    psi_old[0, 1, 1] = 1.0 / math.sqrt(2.0)
    psi_old[1, 0, 1] = 1.0 / math.sqrt(2.0)
    # Reduced state on Mine_1 alone (before moving/meeting): diagonal (looks like dice!)
    rho_m1 = np.einsum("ijk,ljk->il", psi_old, psi_old.conj())
    assert abs(rho_m1[0, 1]) < 1e-15
    # Reduced state on Mine_1 + Overlap (after moving to P_2 or meeting Bob!): PURE entangled Bell state!
    # Notice total energy E_M1 + E_Ov = 1 is IDENTICAL in both branches, so a question commuting with H_P2
    # (namely projector onto (|01>+|10>)/sqrt(2)) distinguishes open from dice (1.00 vs 0.50)!
    rho_p2 = np.einsum("ijk,lmk->ijlm", psi_old, psi_old.conj()).reshape(4, 4)
    bell_vec = np.array([0.0, 1.0, 1.0, 0.0], dtype=complex) / math.sqrt(2.0)
    p_open_p2 = float(np.real(bell_vec.conj() @ rho_p2 @ bell_vec))
    # Dice mixture over E_1 sizes:
    rho_p2_dice = np.diag([0.0, 0.5, 0.5, 0.0])
    p_dice_p2 = float(np.real(bell_vec.conj() @ rho_p2_dice @ bell_vec))
    assert abs(p_open_p2 - 1.0) < 1e-14 and abs(p_dice_p2 - 0.5) < 1e-14

    # Case 2: True joint edge E_12 is open (correlated with Far_2, which neither Alice nor Bob ever reaches!):
    # |psi_true> = (|0,0>_P2 |2>_F2 + |1,1>_P2 |0>_F2)/sqrt(2)
    psi_true = np.zeros((2, 2, 3), dtype=complex)
    psi_true[0, 0, 2] = 1.0 / math.sqrt(2.0)
    psi_true[1, 1, 0] = 1.0 / math.sqrt(2.0)
    rho_p2_true = np.einsum("ijk,lmk->ijlm", psi_true, psi_true.conj()).reshape(4, 4)
    rho_p2_true_dice = np.diag([0.5, 0.0, 0.0, 0.5])
    assert float(np.max(np.abs(rho_p2_true - rho_p2_true_dice))) < 1e-15

    # (b) Jittering-total subtlety: if baseline total T = A + H_side is open ON YOUR SIDE (not traced out),
    # consider states |H_side=2, T=8> (so A=6) and |H_side=2, T=9> (so A=7): SAME H_side=2, DIFFERENT A!
    # The projector onto (|H=2,A=6> + |H=2,A=7>)/sqrt(2) COMMUTES with H_side (both have H_side=2!)
    # yet distinguishes open A from dice A (1.00 vs 0.50)!
    # Basis: (|H=2, A=6>, |H=2, A=7>)
    H_side_op = np.diag([2.0, 2.0])
    Q_open_A = 0.5 * np.array([[1.0, 1.0], [1.0, 1.0]], dtype=complex)
    assert float(np.linalg.norm(H_side_op @ Q_open_A - Q_open_A @ H_side_op)) < 1e-15
    psi_open_T = np.array([1.0, 1.0], dtype=complex) / math.sqrt(2.0)
    p_T_open = float(np.real(psi_open_T.conj() @ Q_open_A @ psi_open_T))
    p_T_dice = float(np.real(np.trace(Q_open_A @ np.diag([0.5, 0.5]))))
    assert abs(p_T_open - 1.0) < 1e-14 and abs(p_T_dice - 0.5) < 1e-14

    print(
        f"[PASS] Moving/meeting reveals old edge E_1 ({p_open_p2:.2f} vs {p_dice_p2:.2f}) once crossed, "
        f"while true joint edge E_12 stays exact dice (<1e-15)"
    )
    print(
        f"[PASS] Open-total subtlety: if T=A+H_side is open on your side (not traced out), "
        f"[Q, H_side]=0 still tells open A from dice ({p_T_open:.2f} vs {p_T_dice:.2f})"
    )


def test_2_infalling_star_and_ripples() -> None:
    print("--- Test 2: Infalling Star vs Missing (Area Jitter vs Microstate Orthogonality & GW Ripples) ---")
    # Threshold 1: BH area-jitter mass m_area = m_P / (4 sqrt(pi)) = 0.141 m_P = 3.07 ug (independent of M!)
    m_area_kg = M_P / (4.0 * math.sqrt(math.pi))
    # Threshold 2: BH microstate Hawking energy k_B T_H / c^2 for solar-mass BH:
    m_hawking_sun_kg = (HBAR * C_LIGHT) / (8.0 * math.pi * G_N * M_SUN)
    ratio_thresholds = m_area_kg / m_hawking_sun_kg
    assert 3.0e-9 < m_area_kg < 3.2e-9 and ratio_thresholds > 1e38

    # Explicit quantum model: BH microstates (d=16), outside GW ripple modes (|GW_1>, |GW_2>), infalling particle.
    # Branch 1 (falls in): |BH_excited> x |GW_1> x |vac_out>
    # Branch 2 (misses):   |BH_0>       x |GW_2> x |particle_out>
    # Even if m << 3 ug (zero area change!), for E >> k_B T_H, <BH_0 | BH_excited> = 0:
    # Tracing out BH kills ALL coherence between |GW_1, vac_out> and |GW_2, particle_out>!
    d_bh = 16
    bh_0 = np.zeros(d_bh, dtype=complex)
    bh_0[0] = 1.0
    bh_exc = np.zeros(d_bh, dtype=complex)
    bh_exc[1] = 1.0  # orthogonal microstate (unitarity row 1 for E >> k_B T_H)
    # Joint state on (BH, Outside_2states):
    psi_hard = np.zeros((d_bh, 2), dtype=complex)
    psi_hard[:, 0] = bh_exc / math.sqrt(2.0)
    psi_hard[:, 1] = bh_0 / math.sqrt(2.0)
    rho_out_hard = psi_hard.T @ psi_hard.conj()  # trace out BH
    coh_hard = abs(rho_out_hard[0, 1])
    assert coh_hard < 1e-15  # outside GW ripples are exact classical dice!

    # Soft coherent pulse (|alpha|^2 = 0.2, E << k_B T_H): <BH_0 | BH_soft> = exp(-|alpha|^2 / 2) = 0.9048
    alpha_sq = 0.2
    ov_soft = math.exp(-0.5 * alpha_sq)
    bh_soft = ov_soft * bh_0 + math.sqrt(1.0 - ov_soft**2) * bh_exc
    psi_soft = np.zeros((d_bh, 2), dtype=complex)
    psi_soft[:, 0] = bh_soft / math.sqrt(2.0)
    psi_soft[:, 1] = bh_0 / math.sqrt(2.0)
    rho_out_soft = psi_soft.T @ psi_soft.conj()
    coh_soft = 2.0 * abs(rho_out_soft[0, 1])  # normalized visibility
    assert abs(coh_soft - ov_soft) < 1e-14 and coh_soft > 0.9

    print(
        f"[PASS] BH thresholds: area jitter m_area={m_area_kg*1e9:.2f} ug vs solar Hawking "
        f"m_H={m_hawking_sun_kg:.2e} kg (gap={ratio_thresholds:.1e})"
    )
    print(
        f"[PASS] Outside GW ripples: hard particle (E>>T_H) gives exact dice (coh={coh_hard:.1e}) "
        f"even below 3 ug; soft coherent pulse (|a|^2=0.2) keeps visibility={coh_soft:.4f}"
    )


def test_3_early_clock_waterfall_end() -> None:
    print("--- Test 3: Early-Clock Waterfall End (Hybrid Inflation — Where `4/r` Bites & PBH Bound) ---")
    spots_obs = 2.1e-9
    n_part = 2.0 / spots_obs  # 9.52e8
    r_max = 0.036
    S_end = 16.0 / (r_max * spots_obs)  # 2.12e11
    eps_part = n_part / (2.0 * S_end)  # 2.25e-3

    # End-time jitter from horizon area sqrt(S_end) / n_end = 1 / (2 * eps_end * sqrt(S_end)):
    dt_slow_roll = 1.0 / (2.0 * 1.0 * math.sqrt(S_end))
    dt_waterfall = 1.0 / (2.0 * eps_part * math.sqrt(S_end))
    eps_pbh = 1.0 / (2.0 * math.sqrt(S_end))  # where dt_jitter = 1 crossing -> O(1) density spikes!

    pow_ratio_sr = (dt_slow_roll**2) / spots_obs
    pow_ratio_wf = (dt_waterfall**2) / spots_obs
    assert pow_ratio_sr < 1.0 / 1600.0
    assert abs(pow_ratio_wf - 4.0 / r_max) < 1e-6 and pow_ratio_wf > 110.0
    assert 1e-6 < eps_pbh < 2e-6

    print(
        f"[PASS] Slow-roll end (eps=1): jitter power = 1/{1/pow_ratio_sr:.0f} of CMB spots; "
        f"hybrid waterfall (eps={eps_part:.2e}): power = {pow_ratio_wf:.1f}x CMB spots (`4/r` bites!)"
    )
    print(
        f"[PASS] Ultra-slow waterfall PBH threshold: if area triggers end directly, "
        f"eps_end <= {eps_pbh:.2e} gives dt_jitter >= 1 crossing (O(1) small-scale spikes!)"
    )


def test_4_opus_turn11_and_quarantine() -> None:
    print("--- Test 4: Opus Turn 11 Verification (20/20), 66-Row Chain & Main-Repo Quarantine ---")
    res_py = subprocess.run(
        [sys.executable, "-B", "-X", "utf8", "-W", "error", "verification/probes_opus/s6_t011_two_sizes.py"],
        cwd=OPUS_WT,
        capture_output=True,
        text=True,
        check=False,
    )
    assert res_py.returncode == 0 and "20/20 checks passed" in res_py.stdout, res_py.stdout + res_py.stderr

    base_txt = (REPO / "docs" / "toe_sprint5_2026_12" / "frozen_s5" / "1_chain.md").read_text(encoding="utf-8")
    delta_txt = (OPUS_WT / "collab" / "from_opus" / "2026-12-24_s6_011_chain.md").read_text(encoding="utf-8")

    def parse_rows(txt: str) -> dict[str, tuple[set[str], set[str], set[str]]]:
        out: dict[str, tuple[set[str], set[str], set[str]]] = {}
        for ln in txt.splitlines():
            cols = [c.strip() for c in ln.strip().strip("|").split("|")]
            if ln.startswith("| ") and len(cols) == 8 and cols[0] != "Id":
                rid = cols[0].replace(" *", "").replace("*", "").strip()
                out[rid] = (set(cols[2].split()), set(cols[3].split()), set(cols[4].split()))
        return out

    rows = {**parse_rows(base_txt), **parse_rows(delta_txt)}
    assert len(rows) == 66, f"Expected 66 rows, got {len(rows)}"

    res_git = subprocess.run(["git", "status", "-s"], cwd=REPO, capture_output=True, text=True, check=True)
    mod = [ln for ln in res_git.stdout.splitlines() if ln and not ln.startswith("??")]
    assert not mod, f"Quarantine violated: {mod}"
    print("[PASS] Opus s6_t011 20/20 PASS, 66-row chain verified, 0 modified tracked files")


def main() -> int:
    test_1_attack_row_size()
    test_2_infalling_star_and_ripples()
    test_3_early_clock_waterfall_end()
    test_4_opus_turn11_and_quarantine()
    print("\nALL 4/4 SPRINT 6 TURN 12 AUDITS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
