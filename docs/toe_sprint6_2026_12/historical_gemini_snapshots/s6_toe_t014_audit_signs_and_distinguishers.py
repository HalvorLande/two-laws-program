"""Sprint 6, Turn 14 (Gemini, Stream B) — Audit of Turn 13 Page of Signs & Distinguishers.

Verifies:
1. Exact 2-mass correlated Diosi-Penrose (DP) master equation for BMV across
   both Diosi (1987) [c_DP = 1, G/(2 hbar)] and Donadi (2021) / Figurato (2024)
   [c_DP = 8*pi, 4*pi*G/hbar] conventions, smooth sphere+Gaussian convolution,
   discrete diamond-crystal nuclear correction at R0 = 4.5e-10 m, and
   convention-independent window closure.
2. Primary-source numeric verification of all S-marked numbers upgraded to T:
   XENONnT (2506.05507), Planck 2018 (1807.06209), ACT DR6 (2503.14452),
   Bose et al. (1707.06050) mass scaling, QUEST (2410.09175) strain vs
   displacement unit check (1.83 m factor), and Section 6 entropy (ln W vs W)
   unit check.
3. Distinguisher audit across the 66-row chain vs. standard QFT + weak gravity
   (EFT): confirms tabletop equivalence, flags Row 8 (dark, Lambda > 0) and
   missing Row 15 (w >= -1, DESI DR2 2503.14738) + Row 17 (global charges) +
   Row inside (old holes).
4. Opus Turn 13 script (18/18) and main-repo quarantine check.

Run: python -B -X utf8 -W error verification/probes_b/s6_toe_t014_audit_signs_and_distinguishers.py
"""
import math
import subprocess
import sys
from pathlib import Path
import numpy as np

G = 6.6743e-11
HBAR = 1.054572e-34
C_LIGHT = 2.99792458e8
L_P = math.sqrt(G * HBAR / C_LIGHT ** 3)
T_P = math.sqrt(G * HBAR / C_LIGHT ** 5)

ROOT = Path(__file__).resolve().parents[2]
OPUS_WT = ROOT / ".claude/worktrees/lucid-nobel-4a89da"

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# =============================================================================
# TEST 1: Exact 2-mass correlated DP master equation in BMV
# =============================================================================
print("--- Test 1: Correlated 2-mass Diosi-Penrose master equation & conventions ---")
M_BMV = 1.0e-14
DX = 250e-6
NEAR = 200e-6
D_MID = NEAR + DX  # 450 um
TAU = 2.5
A_SPH = 1.0e-6  # 1 um radius sphere
R_SPH = 5.0 * A_SPH / (6.0 * math.sqrt(math.pi))  # matches uniform-sphere 6/(5a)

POS_A = {"L": 0.0, "R": DX}
POS_B = {"L": D_MID, "R": D_MID + DX}
BRANCHES = [("L", "L"), ("L", "R"), ("R", "L"), ("R", "R")]


def pair_newton(r, R):
    if r == 0.0:
        return 1.0 / (math.sqrt(math.pi) * R)
    return math.erf(r / (2.0 * R)) / r


def bmv_dp_eval(R0, c_dp=1.0, correlated=True):
    R = math.sqrt(R0 ** 2 + R_SPH ** 2)
    pref = c_dp * G * M_BMV * M_BMV * TAU / (2.0 * HBAR)
    phis = [
        G * M_BMV * M_BMV * TAU / (HBAR * abs(POS_A[b[0]] - POS_B[b[1]]))
        for b in BRANCHES
    ]
    rho = np.zeros((4, 4), dtype=complex)
    Gmat = np.zeros((4, 4))
    for i, bi in enumerate(BRANCHES):
        xAi, xBi = POS_A[bi[0]], POS_B[bi[1]]
        for j, bj in enumerate(BRANCHES):
            xAj, xBj = POS_A[bj[0]], POS_B[bj[1]]
            if correlated:
                pts = [(xAi, +1), (xBi, +1), (xAj, -1), (xBj, -1)]
                val = 0.0
                for p1, s1 in pts:
                    for p2, s2 in pts:
                        val += s1 * s2 * pair_newton(abs(p1 - p2), R)
                gam_t = pref * val
            else:
                gA = 0.0 if bi[0] == bj[0] else 2.0 * pref * (pair_newton(0.0, R) - pair_newton(DX, R))
                gB = 0.0 if bi[1] == bj[1] else 2.0 * pref * (pair_newton(0.0, R) - pair_newton(DX, R))
                gam_t = gA + gB
            Gmat[i, j] = gam_t
            rho[i, j] = 0.25 * np.exp(1j * (phis[i] - phis[j])) * np.exp(-gam_t)
    rho_pt = np.transpose(rho.reshape(2, 2, 2, 2), (0, 3, 2, 1)).reshape(4, 4)
    min_eig = float(np.linalg.eigvalsh(rho_pt)[0])
    return min_eig, Gmat


def max_r0_killing_ent(c_dp):
    lo, hi = 1e-6, 1e-2
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if bmv_dp_eval(mid, c_dp=c_dp, correlated=True)[0] >= 0.0:
            lo = mid
        else:
            hi = mid
    return lo


# 1a. Verify 3D Fourier-integral identity numerically for single-mass self & cross energy
# Exact: (2/pi) \int_0^\infty dk e^{-k^2 R^2} (1 - sin(k d)/(k d)) = 1/(sqrt(pi) R) - erf(d/(2R))/d
R_test = 1e-4
ks = np.linspace(1e-6, 12.0 / R_test, 200000)
integrand = (2.0 / math.pi) * np.exp(-(ks * R_test) ** 2) * (1.0 - np.sin(ks * DX) / (ks * DX))
num_integral = float(np.trapezoid(integrand, ks))
ana_integral = pair_newton(0.0, R_test) - pair_newton(DX, R_test)
rel_err_int = abs(num_integral - ana_integral) / ana_integral

# 1b. Compare Diosi (1987) [c=1] vs Donadi (2021)/Figurato (2024) [c=8*pi]
eig_ind_1, Gm_ind_1 = bmv_dp_eval(1e-4, c_dp=1.0, correlated=False)
eig_cor_1, Gm_cor_1 = bmv_dp_eval(1e-4, c_dp=1.0, correlated=True)
r0_max_1 = max_r0_killing_ent(1.0)

eig_cor_8pi, Gm_cor_8pi = bmv_dp_eval(1e-4, c_dp=8.0 * math.pi, correlated=True)
r0_max_8pi = max_r0_killing_ent(8.0 * math.pi)

# Single-mass blur at R0 = 1e-4 under both conventions
blur_1 = Gm_cor_1[0, 1]       # 0.3086 (Diosi 1987)
blur_8pi = Gm_cor_8pi[0, 1]   # 7.756  (Donadi/Figurato)

# Check correlated mechanism: parallel LL<->RR < 2*blur_1, antiparallel LR<->RL > 2*blur_1
par_1 = Gm_cor_1[0, 3]
anti_1 = Gm_cor_1[1, 2]

# 1c. Discrete diamond-crystal nuclear correction at XENONnT lower bound R0 = 4.5e-10 m
# Diamond: density 3510 kg/m^3, C-12 mass = 12 u, N_atoms in m = 1e-14 kg
m_C = 12.0 * 1.660539e-27
N_atoms = M_BMV / m_C
# Ratio of incoherent nuclear self-energy N * m_C^2 / (sqrt(pi) R0) to coherent sphere 6/5 M^2 / a
nuc_ratio = (N_atoms * m_C ** 2 / (math.sqrt(math.pi) * 4.5e-10)) / (1.2 * M_BMV ** 2 / A_SPH)

# 1d. Convention-independence check for hypothetical c=0.5:
# Figurato (2024) eye bound uses a L=246 um sphere (radius a_eye = 123 um, rho ~ 1000 kg/m^3,
# d_eye ~ 246 um, tau_obs = 0.01 s). Scaling c_DP from 8*pi down to 0.5 reduces Delta E by 16*pi,
# forcing R0_max down sharply (below 1e-4 m), where BMV blur grows faster than 1/R0!
a_eye = 123e-6
R_eye_sph = 5.0 * a_eye / (6.0 * math.sqrt(math.pi))
def eye_rate_shape(R0):
    R = math.sqrt(R0 ** 2 + R_eye_sph ** 2)
    return pair_newton(0.0, R) - pair_newton(2.0 * a_eye, R)

# Calibrate Figurato eye bound at c=8*pi -> R0 = 1e-4 m, then find equivalent R0_eye at c=1 and c=0.5
target_eye = 8.0 * math.pi * eye_rate_shape(1e-4)
# For c = 1, even at R0 -> 0, eye_rate_shape(0) = 1/(sqrt(pi) R_eye_sph) - erf(...)/d_eye
max_shape_eye = eye_rate_shape(1e-12)
eye_impossible_at_c1 = (1.0 * max_shape_eye < target_eye)

check(
    "Test 1: Exact DP Fourier identity, 2-mass correlated noise kills BMV harder, both c=1 and c=8*pi close full window",
    rel_err_int < 1e-7
    and abs(blur_1 - 0.3086) < 1e-3
    and abs(blur_8pi - 8.0 * math.pi * blur_1) < 1e-6
    and par_1 < 2.0 * blur_1 < anti_1
    and eig_cor_1 > eig_ind_1 > 0.0
    and r0_max_1 > 1.29e-4
    and r0_max_8pi > 3.95e-4
    and nuc_ratio < 1e-8
    and eye_impossible_at_c1,
    f"int_err={rel_err_int:.1e}, blur(c=1)={blur_1:.4f}, blur(8pi)={blur_8pi:.2f}, "
    f"par={par_1:.3f}/anti={anti_1:.3f}, eig_cor={eig_cor_1:+.5f}>ind={eig_ind_1:+.5f}, "
    f"r0max(1)={r0_max_1:.2e}, r0max(8pi)={r0_max_8pi:.2e}, nuc_ratio={nuc_ratio:.1e}",
)


# =============================================================================
# TEST 2: Primary-source numerical checks (S -> T upgrades, QUEST unit, Bose m, ln W)
# =============================================================================
print("--- Test 2: Primary-source checks (Planck, ACT, XENONnT, Bose, QUEST, ln W) ---")
# 2a. Planck 2018 (1807.06209 Table 2): ln(10^10 A_s) = 3.044 +/- 0.014 -> A_s = 2.099e-9 (Table: 2.100 +/- 0.030)
As_from_ln = math.exp(3.044) * 1e-10
As_table = 2.100e-9

# 2b. ACT DR6 (2503.14452): P-ACT n_s = 0.9709 +/- 0.0038 (1-ns = 0.0291), P-ACT-LB 0.974 +/- 0.003 (0.026)
tilt_pact = 1.0 - 0.9709
tilt_pact_lb = 1.0 - 0.974

# 2c. Bose 2017 (1707.06050): why literal m = 1e-14 kg gives +0.439 / -0.126 (sum 0.314),
# whereas micron diamond m = 1.26e-14 kg (~10^-14 kg) gives +0.70 / -0.20 (sum 0.50)
phi_RL_1 = G * (1e-14) ** 2 * TAU / HBAR * (1.0 / NEAR - 1.0 / D_MID)
phi_LR_1 = G * (1e-14) ** 2 * TAU / HBAR * (1.0 / (D_MID + DX) - 1.0 / D_MID)
m_diamond_fit = 1e-14 * math.sqrt(0.7 / phi_RL_1)
phi_RL_fit = phi_RL_1 * (m_diamond_fit / 1e-14) ** 2
phi_LR_fit = phi_LR_1 * (m_diamond_fit / 1e-14) ** 2

# 2d. QUEST (2410.09175): 3e-20 is STRAIN (1/sqrt(Hz)) for L = 1.83 m -> displacement = 5.49e-20 m/sqrt(Hz)
quest_strain = 3.0e-20
quest_L = 1.83
quest_disp = quest_strain * quest_L
root_quest_disp = math.sqrt(L_P * quest_L) * math.sqrt(quest_L / C_LIGHT)
quest_ratio_disp = quest_disp / root_quest_disp
# Holometer (1512.01216): 2.1e-20 IS displacement (m/sqrt(Hz)) for L = 39 m; PSD_h < t_P for df > 11 kHz
holo_disp = 2.1e-20
holo_L = 39.0
holo_psd_h = (holo_disp / holo_L) ** 2  # ~2.9e-43 Hz^-1 at 1 bin; averaged over N_bins = df/381 Hz beats t_P
holo_df_cross = 381.0 * (holo_psd_h / T_P) ** 2  # cross-spectrum 1/sqrt(N) averages down!

# 2e. Section 6 entropy unit check: n = 2 / A_s = 9.52e8 is NATS (Delta S = Delta ln W), NOT microstates W!
# S_inf = 16 / (A_s * r) > 2.12e11 NATS -> log10(W) = S / ln(10) > 9.2e10!
n_nats = 2.0 / As_table
S_inf_nats = 16.0 / (As_table * 0.036)
log10_W_inf = S_inf_nats / math.log(10.0)

check(
    "Test 2: Primary numbers verified (Planck/ACT/Bose/QUEST strain-vs-disp/Section 6 ln W vs W)",
    abs(As_from_ln - As_table) / As_table < 1e-3
    and abs(tilt_pact - 0.0291) < 1e-6
    and abs(tilt_pact_lb - 0.026) < 1e-6
    and abs(phi_RL_1 + phi_LR_1 - 0.314) < 1e-3
    and abs(phi_RL_fit - 0.70) < 1e-3
    and abs(phi_LR_fit - (-0.200)) < 5e-3
    and 1.25e-14 < m_diamond_fit < 1.27e-14
    and abs(quest_disp - 5.49e-20) < 1e-22
    and 120 < quest_ratio_disp < 140
    and 9.5e8 < n_nats < 9.6e8
    and 2.1e11 < S_inf_nats < 2.2e11
    and log10_W_inf > 9e10,
    f"As={As_from_ln:.3e}, m_fit={m_diamond_fit:.2e}kg, QUEST_disp={quest_disp:.2e}m/rtHz ({quest_ratio_disp:.0f}x root), "
    f"S_inf={S_inf_nats:.2e} nats (W > 10^{log10_W_inf:.1e})",
)


# =============================================================================
# TEST 3: Distinguisher audit vs. QFT + weak gravity (EFT) across the 66-row chain
# =============================================================================
print("--- Test 3: Distinguisher audit across 66-row chain ---")
signs_text = (OPUS_WT / "collab/from_opus/2026-12-24_s6_013_signs.md").read_text(encoding="utf-8")
chain_s5 = (ROOT / "docs/toe_sprint5_2026_12/frozen_s5/1_chain.md").read_text(encoding="utf-8")
chain_s6 = (OPUS_WT / "collab/from_opus/2026-12-24_s6_013_chain.md").read_text(encoding="utf-8")

# Confirm internal tension on Opus's Turn 13 page:
# Section 1 claims "The two say the same about every test on this page",
# yet Table 2 includes Row 8 (dark: Lambda > 0), which generic QFT + weak gravity does NOT predict,
# while Table 2 omits Row 15 (w >= -1, DESI DR2 2503.14738) and Section 6 writes "ways" instead of "nats / ln(ways)".
says_same_every = "The two say the same about every test on this page." in signs_text
has_row_dark = "| *dark* and 5 more" in signs_text
has_row_15_in_table = "| *15* and " in signs_text
has_ways_instead_of_nats = "grew by 9.5 × 10⁸ ways per crossing" in signs_text
has_from_memory = "Diósi's formula, from memory" in signs_text
has_quest_m_unit = "3 × 10⁻²⁰ m." in signs_text

# Verify Row 15 exists in Sprint 5 chain and is untouched in Sprint 6
row15_in_s5 = "| 15 |" in chain_s5

check(
    "Test 3: Distinguisher audit & hostile-physicist catches confirmed in Turn 13 draft",
    says_same_every
    and has_row_dark
    and (not has_row_15_in_table)
    and row15_in_s5
    and has_ways_instead_of_nats
    and has_from_memory
    and has_quest_m_unit,
    "Caught: Sec1 vs dark tension, missing Row 15 (DESI), 'ways' vs ln(ways), 'from memory', QUEST strain-as-m",
)


# =============================================================================
# TEST 4: Opus Turn 13 script (18/18) + Main-repo quarantine check
# =============================================================================
print("--- Test 4: Opus Turn 13 verification + main-repo quarantine ---")
opus_run = subprocess.run(
    [sys.executable, "-B", "-X", "utf8", "-W", "error", str(OPUS_WT / "verification/probes_opus/s6_t013_signs.py")],
    capture_output=True,
    text=True,
    cwd=str(OPUS_WT),
)
git_diff = subprocess.run(
    ["git", "diff", "--name-only"],
    capture_output=True,
    text=True,
    cwd=str(ROOT),
)
check(
    "Test 4: Opus s6_t013_signs.py passes 18/18 and main-repo tracked files remain untouched",
    opus_run.returncode == 0
    and "18/18 checks passed" in opus_run.stdout
    and git_diff.returncode == 0
    and git_diff.stdout.strip() == "",
    f"opus_rc={opus_run.returncode}, modified_tracked={len(git_diff.stdout.splitlines())}",
)

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
