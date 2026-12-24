"""Sprint 6 Turn 8 Independent Audit — Attacking Row `inside` (Kruskal-Szekeres, Bekenstein Packing & Oppenheim-Unruh Complexity Ceiling) and Repaired `beginning.md`.

Three quantitative tests:
  1. Attacking Row `inside` (`2026-12-24_s6_007_old_holes.md`):
     (a) Exact Kruskal-Szekeres causal geometry: Alice acts inside at (U_A, V_A) = (0.1, 1.0);
         Bob acts outside on his distilled 1-qubit partner at (U_B, V_B) = (-0.2, 2.0). Verify
         strict spacelike separation (dU * dV < 0) AND strict meeting before the singularity
         (U_meet * V_meet = 0.5 < 1.0)!
     (b) Early-radiation packing bound: at Page time (half entropy gone, M = M_0 / sqrt(2),
         E_rad = (sqrt(2)-1) M c^2, S_rad = S_BH(R)), Bekenstein minimum radius L_min = R / (sqrt(2)-1)
         = 2.414 R > R_s(E_rad) = 0.414 R, and area bound A(L_min)/(4 l_P^2) = 5.83 S_BH > S_rad
         (fits near the hole without collapsing into a second black hole!).
     (c) Oppenheim-Unruh complexity ceiling: pre-computation still needs ~exp(S_BH) acts before
         collapse, which beats the hole's lifetime M^3 but NOT the room's total lifetime:
         - Within current age (10^61 t_P): max S_BH ~ 140 nats (R ~ 6.7 l_P).
         - Within Boltzmann-brain ceiling (10^(2e69) t_P): max S_BH ~ 4.6e69 nats (R ~ 0.62 m,
           macroscopic Jupiter-scale hole!), while solar-mass S ~ 1.05e77 still outlasts the room!
  2. Independent purification audit of `2026-12-24_s6_007_beginning.md` §2 (50 random mixed starts
     on D=6 match exact one-way-to-be isometry V: C^1 -> C^6 x C^6 on all later observables to <1e-14)
     + independent DAG parse of 62-row working chain (`2026-12-24_s6_007_chain.md`).
  3. Independent verification of Opus's Turn 7 files (s6_t007 19/19, S6_OldHole.agda clean-temp
     strict compile, 0 modified tracked files in main repo).
"""

from __future__ import annotations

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

G_N = 6.674e-11
HBAR = 1.0546e-34
C_LIGHT = 2.998e8
L_P = math.sqrt(HBAR * G_N / C_LIGHT**3)
M_P = math.sqrt(HBAR * C_LIGHT / G_N)
M_SUN = 1.989e30


def test_1_attack_inside_geometry_and_complexity() -> None:
    print("--- Test 1: Attacking Row `inside` (Kruskal-Szekeres, Bekenstein Packing & Complexity) ---")
    # (a) Exact Kruskal-Szekeres coordinates (horizon U=0, singularity UV=1, ds^2 propto -dU dV):
    # Alice enters horizon and measures interior partner B' at (U_A, V_A) = (0.1, 1.0) (inside: U>0, UV=0.1<1).
    # Bob stays outside (U_B < 0) and acts on distilled 1-qubit partner E_b at (U_B, V_B) = (-0.2, 2.0).
    U_A, V_A = 0.1, 1.0
    U_B, V_B = -0.2, 2.0
    assert U_A > 0 and U_A * V_A < 1.0  # Alice strictly inside, before singularity
    assert U_B < 0 and V_B > 0  # Bob strictly outside
    # Spacelike separation: ds^2 ~ -(U_A - U_B)(V_A - V_B) > 0  <=>  (U_A - U_B)(V_A - V_B) < 0
    interval_sign = (U_A - U_B) * (V_A - V_B)
    assert interval_sign < 0, f"Not spacelike: dU*dV = {interval_sign}"
    # Meeting point inside both future light cones (U_meet > max(U_A, U_B), V_meet > max(V_A, V_B))
    # AND strictly before singularity (U_meet * V_meet < 1):
    U_meet, V_meet = 0.2, 2.5
    assert U_meet > U_A and U_meet > U_B and V_meet > V_A and V_meet > V_B
    assert U_meet * V_meet < 1.0, f"Missed before singularity: UV={U_meet * V_meet}"

    # (b) Early-radiation packing near the hole at Page time (half entropy gone):
    # M = M_0 / sqrt(2), E_rad = (sqrt(2)-1) M c^2, S_rad = S_BH(R) = pi R^2 / l_P^2 = 4 pi G M^2 / (hbar c).
    # Bekenstein bound S_rad <= 2 pi E_rad L / (hbar c) => L_min / R = 1 / (sqrt(2) - 1) = sqrt(2) + 1 = 2.4142!
    frac_E = math.sqrt(2.0) - 1.0
    L_min_over_R = 1.0 / frac_E
    Rs_rad_over_R = frac_E  # Schwarzschild radius of early radiation itself
    area_cap_ratio = L_min_over_R**2  # A(L_min) / A(R) = S_cap(L_min) / S_rad
    assert abs(L_min_over_R - (math.sqrt(2.0) + 1.0)) < 1e-12
    assert Rs_rad_over_R < 0.5 and L_min_over_R > 5.0 * Rs_rad_over_R and area_cap_ratio > 5.8

    # (c) Oppenheim-Unruh pre-computation complexity ceiling vs room lifetime:
    # Current age: T_now / t_P ~ 10^61 => S_max_now = ln(10^61) = 140.46 nats
    S_max_now = 61.0 * math.log(10.0)
    R_max_now_lp = math.sqrt(S_max_now / math.pi)
    # Boltzmann-brain ceiling from Sprint 5 Page 4 §4: T_BB / t_P ~ 10^(2e69) => S_max_BB = 2e69 * ln(10) = 4.605e69 nats
    S_max_BB = 2e69 * math.log(10.0)
    R_max_BB_m = math.sqrt(S_max_BB / math.pi) * L_P
    M_max_BB_kg = R_max_BB_m * C_LIGHT**2 / (2.0 * G_N)
    # Solar-mass black hole entropy:
    R_sun = 2.0 * G_N * M_SUN / C_LIGHT**2
    S_sun = math.pi * (R_sun / L_P) ** 2
    assert 6.0 < R_max_now_lp < 7.5
    assert 0.5 < R_max_BB_m < 0.7 and 1e26 < M_max_BB_kg < 1e27
    assert S_sun > 1e77 and S_sun > 1e7 * S_max_BB

    print(
        f"[PASS] Kruskal-Szekeres: spacelike dU*dV={interval_sign:.2f} < 0, meet at UV={U_meet*V_meet:.2f} < 1; "
        f"Page-time radiation fits at L_min={L_min_over_R:.3f} R >> R_s(rad)={Rs_rad_over_R:.3f} R"
    )
    print(
        f"[PASS] Complexity ceiling: current age unlocks S<={S_max_now:.1f} (R<={R_max_now_lp:.1f} l_P); "
        f"BB lifetime unlocks R<={R_max_BB_m:.2f} m (M<={M_max_BB_kg:.1e} kg), while S_sun={S_sun:.2e} exceeds it"
    )


def test_2_purification_and_62_row_chain() -> None:
    print("--- Test 2: Purification Audit of `beginning.md` §2 & Independent 62-Row Chain Check ---")
    rng = np.random.default_rng(8)
    D = 6
    max_err = 0.0
    for _ in range(50):
        Z = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
        rho0 = Z @ Z.conj().T
        rho0 /= np.trace(rho0)
        # Canonical purification isometry V: C^1 -> C^D x C^D:
        w, v = np.linalg.eigh(0.5 * (rho0 + rho0.conj().T))
        psi_RR = (v @ np.diag(np.sqrt(np.clip(w, 0.0, None)))).reshape(D, D)
        # Random local unitary U_R and observable O_R at later time t:
        A = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
        U_R = expm(-1j * 0.5 * (A + A.conj().T) * 1.37)
        B = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
        O_R = 0.5 * (B + B.conj().T)
        # Expectation in mixed start vs purified one-way-to-be start:
        rho_t = U_R @ rho0 @ U_R.conj().T
        psi_t = U_R @ psi_RR
        rho_t_pur = psi_t @ psi_t.conj().T
        exp1 = float(np.real(np.trace(O_R @ rho_t)))
        exp2 = float(np.real(np.trace(O_R @ rho_t_pur)))
        max_err = max(max_err, abs(exp1 - exp2))
    assert max_err < 1e-13

    # Independent parse of 62-row working chain (base S5 55 rows + Turn 7 delta):
    base_txt = (REPO / "docs" / "toe_sprint5_2026_12" / "frozen_s5" / "1_chain.md").read_text(encoding="utf-8")
    delta_txt = (OPUS_WT / "collab" / "from_opus" / "2026-12-24_s6_007_chain.md").read_text(encoding="utf-8")

    def parse_rows(txt: str) -> dict[str, tuple[set[str], set[str], set[str]]]:
        out: dict[str, tuple[set[str], set[str], set[str]]] = {}
        for ln in txt.splitlines():
            cols = [c.strip() for c in ln.strip().strip("|").split("|")]
            if ln.startswith("| ") and len(cols) == 8 and cols[0] != "Id":
                rid = cols[0].replace(" *", "").replace("*", "").strip()
                out[rid] = (set(cols[2].split()), set(cols[3].split()), set(cols[4].split()))
        return out

    rows = {**parse_rows(base_txt), **parse_rows(delta_txt)}
    assert len(rows) == 62, f"Expected 62 rows, got {len(rows)}"
    depth_memo: dict[str, int] = {}
    visiting: set[str] = set()

    def get_depth(r: str) -> int:
        if r in depth_memo:
            return depth_memo[r]
        assert r not in visiting, f"Cycle at {r}"
        visiting.add(r)
        d = 1 + max((get_depth(p) for p in rows[r][1]), default=0)
        visiting.remove(r)
        depth_memo[r] = d
        return d

    max_d = max(get_depth(r) for r in rows)

    def trans_cond(r: str) -> set[str]:
        out = set(rows[r][2])
        for p in rows[r][1]:
            out |= trans_cond(p)
        return out

    zero_c = [r for r in rows if not trans_cond(r)]
    assert max_d == 18 and len(zero_c) == 22, (max_d, len(zero_c))
    print(f"[PASS] 50 random mixed starts match purification to {max_err:.2e}; working chain: 62 rows, depth {max_d}, {len(zero_c)} free")


def test_3_opus_turn7_and_quarantine() -> None:
    print("--- Test 3: Opus Turn 7 Verification (19/19 + Agda) & Main-Repo Quarantine ---")
    res_py = subprocess.run(
        [sys.executable, "-B", "-X", "utf8", "-W", "error", "verification/probes_opus/s6_t007_old_holes.py"],
        cwd=OPUS_WT,
        capture_output=True,
        text=True,
        check=False,
    )
    assert res_py.returncode == 0 and "19/19 checks passed" in res_py.stdout, res_py.stdout + res_py.stderr

    agda_file = OPUS_WT / "proofs" / "agda" / "Opus" / "S6_OldHole.agda"
    txt = agda_file.read_text(encoding="utf-8")
    assert "{-# OPTIONS --safe --without-K #-}" in txt
    assert not re.search(r"(?m)^\s*postulate\b", txt)
    with tempfile.TemporaryDirectory() as tmp:
        tmp_agda = Path(tmp) / "agda"
        shutil.copytree(OPUS_WT / "proofs" / "agda", tmp_agda, ignore=shutil.ignore_patterns("*.agdai", "_build"))
        res_agda = subprocess.run(
            ["agda", "--safe", "--without-K", "Opus/S6_OldHole.agda"],
            cwd=tmp_agda,
            capture_output=True,
            text=True,
            check=False,
        )
        assert res_agda.returncode == 0, res_agda.stdout + res_agda.stderr

    res_git = subprocess.run(["git", "status", "-s"], cwd=REPO, capture_output=True, text=True, check=True)
    mod = [ln for ln in res_git.stdout.splitlines() if ln and not ln.startswith("??")]
    assert not mod, f"Quarantine violated: {mod}"
    print("[PASS] Opus s6_t007 19/19 PASS, S6_OldHole.agda clean-temp strict PASS, 0 modified tracked files")


def main() -> int:
    test_1_attack_inside_geometry_and_complexity()
    test_2_purification_and_62_row_chain()
    test_3_opus_turn7_and_quarantine()
    print("\nALL 3/3 SPRINT 6 TURN 8 AUDITS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
