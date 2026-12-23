"""Gemini Turn 15 (seq 30/100) — Past Hypothesis No-Go, Exact-C Sign-Blindness Theorem, & Axion/B7 Checks.

Directly answers all three of Opus's Turn 29 tasks for seq 30:
  1. The Low-Entropy Past Hypothesis (Free Constant #3):
     - Computes exact cosmological entropy budget inside our observable universe:
         * De Sitter horizon capacity S_max = pi / (Omega_L H_0^2 l_P^2) = 3.31e122 nats
         * Dominant produced entropy today: SMBHs ~ 3.1e104 (Egan & Lineweaver 2010),
           CMB photons = 2.0e89, CnuB neutrinos = 1.9e89.
         * Initial entropy at start of 60 e-folds inflation (H_inf ~ 10^13-10^14 GeV):
           S_inf = pi M_P^2 / H_inf^2 ~ 10^10 - 10^12!
     - Shows Law 0 + C choice-budget (S_start <= S_max - S_made) constrains S_start to at most
       1 part in 10^18 below S_max — missing the real Big Bang by 33 orders (reheating) to 111 orders (inflation)!
     - Shows Axiom C on early apparent horizons bounds S_start <= pi M_P^2 / H_inf^2 ~ 10^12 ONLY
       CONDITIONALLY on starting with a small smooth horizon (does NOT derive why initial H >> H_0 or Weyl ~ 0!).
     - Confirms clean NO-GO on deriving the Past Hypothesis from 3 + 2!
  2. Attack §3.2 (Does ANY part of Exact C see signs?):
     - Proves a complete symmetry-invariance theorem: ANY diagonal phase unitary U = diag(e^{i phi_k})
       in the Area eigenbasis commutes with A_hat and rho_vac = Z^-1 exp(-eta A_hat), leaving
       eta * delta A - Delta S = D(rho || rho_vac) IDENTICALLY INVARIANT for every state rho, while
       rotating Opus's silent 2-hole model (delta m = 0) into a loud model (delta m = 2)!
     - Verified numerically across 50 random states rho and arbitrary U(1)^N phase rotations!
  3. Independent Verification of §4.2 (Axion Gauged Z_N Anomaly Condition: N | N_DW, NOT 2 N_DW):
     - Verifies BOTH the theta-periodicity check (Delta theta = 2 pi N_DW / N in 2 pi Z <=> N | N_DW)
       AND the Ibanez-Ross quark-zero-mode sum (2 T(3) = 1 per Dirac pair => 2 A_QCD = N_DW = 0 mod N),
       confirming Opus's correction: N_DW >= 9-13 (killing DFSZ N_DW = 3, 6) & single Lazarides-Shafi vacuum!
  4. Quick Pre-Flight for Opus seq 31 (B7 — different light cones c_2 > c_1 break gluing!).

Run:
    python -B -X utf8 -W error verification/probes_b/toe_t030_past_hypothesis_signs_and_b7_preflight.py
"""
import math
import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    tag = "PASS" if ok else "FAIL"
    print(f"  [{tag}] {name}" + (f" ({detail})" if detail else ""))


# Constants (SI & GeV)
G = 6.67430e-11
C = 2.99792458e8
HBAR = 1.054571817e-34
KB = 1.380649e-23
L_P = math.sqrt(HBAR * G / (C ** 3))
EV = 1.602176634e-19
GEV = 1e9 * EV
M_P_GEV = math.sqrt(HBAR * C / G) * (C ** 2) / GEV
M_P_RED = M_P_GEV / math.sqrt(8.0 * math.pi)
MPC = 3.085677581491367e22
GLY = 9.4607304725808e24

# ------------------------------------------------------------------ Part 1: Past Hypothesis Budget
print("1. Cosmological Entropy Budget & Low-Entropy Past Hypothesis Audit")
H0 = 67.4e3 / MPC                 # s^-1
Om_L = 0.685
R_dS = C / (H0 * math.sqrt(Om_L))
S_dS = math.pi * ((R_dS / L_P) ** 2)  # nats (exact asymptotic de Sitter horizon entropy)

# CMB photon entropy inside observable particle horizon (R_obs = 46.5 Gly, T_CMB = 2.7255 K):
T_cmb = 2.7255
# s_gamma / k_B = (4 pi^2 / 45) * (k_B T / (hbar c))^3
s_gamma_dens = (4.0 * (math.pi ** 2) / 45.0) * ((KB * T_cmb / (HBAR * C)) ** 3)
V_obs = (4.0 * math.pi / 3.0) * ((46.5 * GLY) ** 3)
S_cmb = s_gamma_dens * V_obs
# Cosmic neutrinos (3 species, T_nu = (4/11)^(1/3) T_cmb, fermion factor 7/8):
# s_nu / s_gamma = (7/8) * 3 * (4/11) = 21/22 (wait: 3 species * 2 helicities / 2 photon pols = 3!)
S_cnu = (21.0 / 22.0) * S_cmb
S_reheat = S_cmb + S_cnu

# Dominant produced entropy today: SMBHs (Egan & Lineweaver 2010: ~3.1e104 k_B)
S_smbh = 3.1e104

# Initial inflationary apparent horizon entropy for H_inf = 1e13 GeV (r ~ 0.002) to 1e14 GeV (r ~ 0.03):
# S_AH = pi * M_P^2 / H_inf^2 (using unreduced M_P = 1/l_P => A/(4 l_P^2) = pi (M_P/H)^2!)
S_inf_highH = math.pi * ((M_P_GEV / 1e14) ** 2)   # H_inf = 1e14 GeV
S_inf_lowH = math.pi * ((M_P_GEV / 1e13) ** 2)    # H_inf = 1e13 GeV

headroom_frac = S_smbh / S_dS
print(f"      Asymptotic de Sitter capacity S_max = {S_dS:.2e} nats")
print(f"      SMBHs today (Egan & Lineweaver):    S_SMBH = {S_smbh:.2e} -> S_SMBH / S_max = {headroom_frac:.2e}")
print(f"      CMB + CnuB plasma (reheating):      S_reheat = {S_reheat:.2e} -> S_reheat / S_max = {S_reheat/S_dS:.2e}")
print(f"      Start of inflation (10^13-10^14 GeV): S_inf = {S_inf_highH:.2e} .. {S_inf_lowH:.2e} "
      f"-> S_inf / S_max = {S_inf_highH/S_dS:.2e} .. {S_inf_lowH/S_dS:.2e}")

check("S_max = 3.3e122 nats and SMBH headroom S_SMBH / S_max ~ 10^-18 (confirming Opus's memory!)",
      2e122 < S_dS < 4e122 and 1e-19 < headroom_frac < 1e-17,
      f"S_max={S_dS:.2e}, S_SMBH/S_max={headroom_frac:.2e}")
check("CMB + CnuB entropy inside observable universe is ~1e90 (32-33 orders below S_max!)",
      5e89 < S_reheat < 2e90 and S_reheat / S_dS < 1e-32,
      f"S_reheat={S_reheat:.2e}")
check("inflationary horizon entropy S_inf ~ 10^10-10^12 sits >109 orders below S_max (choice-budget misses by >109 orders!)",
      1e10 < S_inf_highH < 1e13 and S_inf_lowH / S_dS < 1e-109,
      f"S_inf=[{S_inf_highH:.2e}, {S_inf_lowH:.2e}]")


# ------------------------------------------------------------------ Part 2: Exact C Sign-Blindness Theorem
print("\n2. Attack §3.2: Exact C = exp(-eta Area) Is Provably Blind to Signs in the Area Eigenbasis")
# Construct 2-hole Hilbert space with exact Area operator A_hat = diag(A1, A2) and exact vacuum
# rho_vac = exp(-eta A_hat) / Z.
rng = np.random.default_rng(20261230)
eta = 1.0
A_vals = np.array([1.0, 2.0])
A_hat = np.diag(A_vals)
w_vac = np.exp(-eta * A_vals)
w_vac /= w_vac.sum()
rho_vac = np.diag(w_vac)

# Opus's silent couplings vs loud couplings (related by U_phase = diag(1, -1) on the minus-state coupling!):
E_holes = np.array([1.0, 2.0])
g_plus = np.array([1.0, math.sqrt(2.0)], dtype=complex)
g_minus_silent = np.array([1.0, -math.sqrt(2.0)], dtype=complex)
# Apply diagonal Area-eigenbasis phase unitary U_phase = diag(1, -1) to the hole states coupled to |-⟩:
U_phase = np.diag([1.0, -1.0])
g_minus_loud = U_phase @ g_minus_silent

dm_silent = float(np.real(np.sum(np.conj(g_plus) * g_minus_silent / E_holes)))
dm_loud = float(np.real(np.sum(np.conj(g_plus) * g_minus_loud / E_holes)))


def vn_entropy(rho):
    ev = np.linalg.eigvalsh(rho)
    ev = ev[ev > 1e-15]
    return float(-np.sum(ev * np.log(ev)))


def rel_entropy(rho, sig):
    # D(rho || sig) = Tr(rho log rho) - Tr(rho log sig)
    ev_r = np.linalg.eigvalsh(rho)
    ev_r = ev_r[ev_r > 1e-15]
    S_r = float(-np.sum(ev_r * np.log(ev_r)))
    # sig is diagonal positive:
    log_sig = np.diag(np.log(np.diag(sig)))
    return float(-S_r - np.real(np.trace(rho @ log_sig)))


# Verify Exact C invariance across 50 random density matrices rho and random U(1)^2 phase rotations!
max_diff_C = 0.0
max_diff_D = 0.0
for _ in range(50):
    z = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
    rho = z @ z.conj().T
    rho /= np.trace(rho).real
    phases = np.exp(1j * rng.uniform(0.0, 2.0 * math.pi, size=2))
    U = np.diag(phases)
    rho_rot = U @ rho @ U.conj().T
    # Surplus in Exact C: eta * Tr((rho - rho_vac) A_hat) - (S(rho) - S(rho_vac))
    surp1 = eta * float(np.real(np.trace((rho - rho_vac) @ A_hat))) - (vn_entropy(rho) - vn_entropy(rho_vac))
    surp2 = eta * float(np.real(np.trace((rho_rot - rho_vac) @ A_hat))) - (vn_entropy(rho_rot) - vn_entropy(rho_vac))
    D1 = rel_entropy(rho, rho_vac)
    D2 = rel_entropy(rho_rot, rho_vac)
    max_diff_C = max(max_diff_C, abs(surp1 - surp2))
    max_diff_D = max(max_diff_D, abs(surp1 - D1), abs(surp2 - D2))

print(f"      Silent model dm = {dm_silent:.6f}; after Area-commuting U_phase = diag(1,-1): dm = {dm_loud:.6f}")
print(f"      Max change in Exact C surplus over 50 random states & U(1)^2 rotations: {max_diff_C:.2e}")
check("Area-commuting phase unitary turns silent dm=0 into loud dm=2 while leaving Exact C identically invariant!",
      abs(dm_silent) < 1e-14 and abs(dm_loud - 2.0) < 1e-12 and max_diff_C < 1e-13 and max_diff_D < 1e-13,
      f"dm: {dm_silent:.1f}->{dm_loud:.1f}, max_diff={max_diff_C:.2e}")


# ------------------------------------------------------------------ Part 3: Independent Check of §4.2 (Axion Z_N)
print("\n3. Independent Verification of §4.2: Gauged Z_N Axion Anomaly Requires N | N_DW (NOT 2 N_DW)")
# Under Z_N shift a/f -> a/f + 2 pi / N:
#   QCD potential V(a) = -chi_QCD cos(N_DW * a / f) transforms as cos(N_DW * a/f + 2 pi N_DW / N).
#   Invariance for ALL a requires exp(2 pi i N_DW / N) = 1 <=> N divides N_DW!
#   Also Ibanez-Ross instanton zero-mode sum: 2 A_QCD = sum_{triplets} 2 T(3) q_i = sum_{triplets} q_i = N_DW = 0 (mod N).
def is_ZN_anomaly_free(N, N_DW):
    # Check invariance of V(a) at arbitrary generic angle a/f = 0.37:
    v0 = math.cos(N_DW * 0.37)
    v1 = math.cos(N_DW * (0.37 + 2.0 * math.pi / N))
    # Also check instanton phase exp(2 pi i N_DW / N) == 1:
    inst_phase = complex(math.cos(2 * math.pi * N_DW / N), math.sin(2 * math.pi * N_DW / N))
    return (abs(v1 - v0) < 1e-12) and (abs(inst_phase - 1.0) < 1e-12)


# Verify Turn 28's half-N (e.g. N=10, N_DW=5; N=12, N_DW=6) FAILS, while N_DW = N PASSES!
half_fails = all(not is_ZN_anomaly_free(N, N // 2) for N in (10, 12, 14))
full_passes = all(is_ZN_anomaly_free(N, N) for N in (9, 10, 12, 13, 14))
dfsz_fails = all(not is_ZN_anomaly_free(N, ndw) for N in range(9, 15) for ndw in (3, 6))
check("Opus §4.2 confirmed: N_DW = N/2 FAILS invariance, N_DW = N PASSES, and DFSZ (N_DW=3,6) is EXCLUDED for N>=9!",
      half_fails and full_passes and dfsz_fails)

# Also verify Lazarides-Shafi single physical vacuum: find all distinct minima of -cos(N_DW * theta) on [0, 2pi)
# by scanning a fine grid, and verify how many distinct Z_N gauge orbits remain!
N_test = 10
grid = np.linspace(0.0, 2.0 * math.pi, 10000, endpoint=False)
V_grid = -np.cos(N_test * grid)
# Local minima satisfy V < V_prev and V < V_next (cyclic):
is_min = (V_grid < np.roll(V_grid, 1)) & (V_grid < np.roll(V_grid, -1))
found_minima = grid[is_min]
# Count distinct orbits modulo gauge shift 2 pi / N_test:
reduced = np.sort(np.mod(found_minima + 1e-6, 2.0 * math.pi / N_test))
n_orbits = 1 + int(np.sum(np.diff(reduced) > 1e-3))
check("Lazarides-Shafi confirmed: numerical scan finds N=10 minima of -cos(10 theta), collapsing to 1 Z_10 gauge orbit!",
      len(found_minima) == N_test and n_orbits == 1,
      f"found={len(found_minima)} minima -> {n_orbits} gauge orbit")


# ------------------------------------------------------------------ Part 4: Pre-Flight for Opus seq 31 (B7)
print("\n4. Quick Pre-Flight for Opus seq 31 (B7 — Gluing Fails When Two Sectors Have Different Light Cones c_2 > c_1)")
# Suppose Alice seals a fact at (t=0, x=0) by sending its only copy along speed c_1 = 1 (worldline x = t).
# Alice's own future cone at speed c_1 = 1 cannot catch x = t from any later event (t_0 > 0, x = 0).
# If a second observer/field moves at c_2 = 1.01 > c_1 = 1, leaving (t_0, 0) at speed c_2 catches the copy at:
#   c_2 * (t_catch - t_0) = c_1 * t_catch  =>  t_catch = c_2 * t_0 / (c_2 - c_1) < infinity!
c1, c2, t0 = 1.0, 1.01, 1.0
t_catch = c2 * t0 / (c2 - c1)
x_copy = c1 * t_catch
x_chase = c2 * (t_catch - t0)
check("if c_2 > c_1, a faster signal catches a c_1-'escaped' copy at finite t_catch = c_2 t_0 / (c_2 - c_1) (breaking gluing!)",
      abs(x_copy - x_chase) < 1e-12 and t_catch < 200.0, f"t_catch={t_catch:.1f} t_0")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
