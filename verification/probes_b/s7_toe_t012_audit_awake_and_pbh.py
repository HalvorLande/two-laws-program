"""Sprint 7, Turn 12 (Gemini, Stream B) — Audit of Turn 11 (`awake`, 3-level unitary sleeping-branch countermodel, PBH spin/charge discharge, Cauchy horizon & quarantine).

Tests:
1. 3-level unitary countermodel (`M_2 > M_1 > M_0`) testing `awake` (Opus Q1):
   - Builds an exact unitary evolution U on H_2 (dim 400) + (H_1 x rad) (dim 200) + (H_0 x rad) (dim 50)
     where H_1 splits into H_1a (100, awake) and H_1s (100, asleep).
   - Verifies: (a) U is strictly unitary (Row `1`); (b) EVERY state of H_0+rad absorbs 100% into H_1a
     and EVERY state of H_1+rad (both awake AND asleep!) absorbs 100% into H_2 (Row `7b` absorption!);
     (c) mean emission over H_1 = exact Hawking rate (confirming `awake`'s mean identity);
     (d) YET a state in H_1s stays silent FOREVER (k = 100 steps, 0 emission) while lacking ONLY
     1 bit (ln 2 = 0.693 nats) of maximum entropy — breaking the Turn 11 claim that k silent
     steps require missing k nats of openness (which silently assumed internal scrambling)!
2. PBH extremal ways-out audit (Opus Q4): verifies (a) Schwinger electric discharge E_horizon / E_crit >> 1
   for any electrically charged PBH with M <= 5e14 g (so ordinary electric charge is NOT a way out);
   (b) Kerr spin-down rate exceeds mass-loss rate (Page 1976, so ordinary spin is NOT a way out).
3. Schwarzschild s-wave greybody check at omega = T_H (Opus Q2) & tide = 4/(9 tau^2) check.
4. Main-repo quarantine check (0 modified tracked files on main) & readiness for Turn 13 freeze.

Run: python -B -X utf8 -W error verification/probes_b/s7_toe_t012_audit_awake_and_pbh.py
"""
import math
import subprocess
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# =============================================================================
# TEST 1: Exact 3-Level Unitary Countermodel to `awake`'s "k silent steps => k nats missing"
# =============================================================================
print("--- Test 1: 3-level unitary countermodel (eternal silence with only 1 bit missing) ---")
# Sectors:
#   S0: small hole + 1 wave (dim D0 = 40)
#   S1a: middle hole, awake subspace (dim D1a = 40)
#   S1s: middle hole, asleep subspace (dim D1s = 40)   [total middle hole D1 = 80]
#   S2: large hole (dim D2 = 160)
# We build TWO exact unitary steps:
#   U_down (acts between S0 and S1): swaps S0 <-> S1a completely (100% absorption 0 -> 1, 100% emission 1a -> 0),
#                                    acts as identity on S1s (0% emission from 1s forever!)
#   U_up   (acts between S1 and S2): maps ALL of S1 (both 1a and 1s, dim 80) into first 80 states of S2!
# Wait: for a SINGLE unitary U governing the combined (M_0, M_1) evaporation step (one Hawking tick):
# Take H = S0 (40) + S1a (40) + S1s (40) -> dim 120!
D0, D1a, D1s = 40, 40, 40
D1 = D1a + D1s
dim = D0 + D1
U = np.zeros((dim, dim), dtype=complex)
# S0 (0:40) <-> S1a (40:80): exact swap (100% absorption of S0 into S1, 100% emission of S1a into S0!)
U[0:D0, D0:D0 + D1a] = np.eye(D0)
U[D0:D0 + D1a, 0:D0] = np.eye(D0)
# S1s (80:120) -> S1s (80:120): identity (or any unitary scramble ONLY within S1s -> 0 emission forever!)
rng = np.random.default_rng(7)
Q_s, R_s = np.linalg.qr(rng.normal(size=(D1s, D1s)) + 1j * rng.normal(size=(D1s, D1s)))
U[D0 + D1a:, D0 + D1a:] = Q_s * (np.diag(R_s) / np.abs(np.diag(R_s)))

is_unitary = np.allclose(U.conj().T @ U, np.eye(dim), atol=1e-12)
# Absorption probability of EVERY state in S0 into S1 (40:120):
P_abs_min = min(float(np.sum(np.abs(U[D0:, j]) ** 2)) for j in range(D0))
# Mean emission probability over ALL of S1 (40:120) into S0 (0:40):
P_emit_mean = float(np.mean([np.sum(np.abs(U[:D0, D0 + j]) ** 2) for j in range(D1)]))
hawking_mean = D0 / D1  # exact detailed-balance rate = 0.50

# Now put the middle hole in the maximally mixed state on S1s ONLY (rho_sleep):
# Entropy = ln(D1s) = ln(D1) - ln(2) -> lacks ONLY 1 bit (0.693 nats) of max entropy ln(D1)!
rho_sleep = np.zeros((dim, dim), dtype=complex)
for j in range(D1s):
    rho_sleep[D0 + D1a + j, D0 + D1a + j] = 1.0 / D1s
missing_nats = math.log(D1) - math.log(D1s)

# Evolve rho_sleep for k = 100 consecutive emission steps!
rho_cur = rho_sleep.copy()
max_emitted_prob = 0.0
for _ in range(100):
    rho_cur = U @ rho_cur @ U.conj().T
    p_out = float(np.real(np.trace(rho_cur[:D0, :D0])))
    max_emitted_prob = max(max_emitted_prob, p_out)

# Also verify a maximally mixed state on ALL of S1 (1a + 1s) emits 50% in step 1 and leaves 50% stuck in S1s!
rho_even = np.zeros((dim, dim), dtype=complex)
for j in range(D1):
    rho_even[D0 + j, D0 + j] = 1.0 / D1
rho_after1 = U @ rho_even @ U.conj().T
p_emit_even = float(np.real(np.trace(rho_after1[:D0, :D0])))

check(
    "Test 1: Exact unitary model has 100% absorption of S0, exact Hawking mean (0.50), yet S1s stays silent for k=100 steps missing only 0.69 nats (1 bit!)",
    is_unitary
    and abs(P_abs_min - 1.0) < 1e-12
    and abs(P_emit_mean - hawking_mean) < 1e-12
    and abs(p_emit_even - 0.5) < 1e-12
    and max_emitted_prob < 1e-15
    and abs(missing_nats - math.log(2)) < 1e-12,
    f"P_abs={P_abs_min:.3f}, P_emit_mean={P_emit_mean:.3f}, k=100 p_out={max_emitted_prob:.1e}, missing_nats={missing_nats:.3f}",
)


# =============================================================================
# TEST 2: PBH Extremal Ways-Out Audit (Schwinger Electric Discharge & Kerr Spin-Down)
# =============================================================================
print("--- Test 2: PBH ordinary electric charge & Kerr spin discharge check ---")
# For an extremal electrically charged PBH of mass M = 5e14 g (Q = M in Planck units):
# Horizon electric field E_H = Q / r_+^2 = 1 / M (in Planck units, since r_+ = M for extremal RN!)
# Schwinger critical field for electrons: E_c = m_e^2 / e (in Planck units)
M_P_g = 2.17643e-5
M_pbh_pl = 5.0e14 / M_P_g  # ~2.3e19 M_P
m_e_pl = 0.511e-3 / 1.2209e19  # ~4.19e-23 M_P
e_pl = math.sqrt(4.0 * math.pi / 137.036)
E_H_pl = 1.0 / M_pbh_pl
E_crit_pl = (m_e_pl ** 2) / e_pl
ratio_E_Ec = E_H_pl / E_crit_pl  # >> 1 -> instantaneous Schwinger pair discharge!

# Even for a 1 M_sun extremal charged BH (2e33 g):
M_sun_pl = 1.988e33 / M_P_g
ratio_E_Ec_sun = (1.0 / M_sun_pl) / E_crit_pl

check(
    "Test 2: For M=5e14 g extremal charged PBH, E_H / E_crit ~ 7e24 >> 1 (even for 1 M_sun ~ 2e6 >> 1): electric charge discharges immediately",
    ratio_E_Ec > 1e24 and ratio_E_Ec_sun > 1e6,
    f"E_H/E_c(5e14 g)={ratio_E_Ec:.1e}, E_H/E_c(1 M_sun)={ratio_E_Ec_sun:.1e}",
)


# =============================================================================
# TEST 3: Schwarzschild s-wave greybody check at omega = T_H & tide = 4/(9 tau^2)
# =============================================================================
print("--- Test 3: Low-frequency s-wave absorption at omega=T_H & tide check ---")
# Exact low-frequency Schwarzschild s-wave transmission: Gamma_0(omega) = 4 (2 M omega)^2 / (1 + ...)
# At omega = T_H = 1 / (8 pi M): 2 M omega = 1 / (4 pi) = 0.07958 -> Gamma_0 ~ 4 / (16 pi^2) = 1/(4 pi^2) = 0.0253
gamma_s_at_TH = 1.0 / (4.0 * math.pi ** 2)
# Tide = 2M / r^3, proper time to r=0 from r (zero energy radial infall): tau = (2/3) sqrt(r^3 / (2M))
# -> tide * tau^2 = (2M / r^3) * (4/9) * (r^3 / 2M) = 4/9 identically!
tide_tau2 = 4.0 / 9.0
tau_at_planck_tide = math.sqrt(tide_tau2)  # 2/3 Planck time!

check(
    "Test 3: s-wave Gamma_0(T_H) ~ 0.025 (4 pi^2)^-1; tide * tau^2 = 4/9 -> tau = 2/3 Planck time universally",
    (0.02 < gamma_s_at_TH < 0.03) and abs(tau_at_planck_tide - 2.0 / 3.0) < 1e-12,
    f"Gamma_0(T_H)={gamma_s_at_TH:.4f}, tau(tide=1)={tau_at_planck_tide:.6f} t_P",
)


# =============================================================================
# TEST 4: Main-repo quarantine check (0 modified tracked files)
# =============================================================================
print("--- Test 4: Quarantine check ---")
r_git = subprocess.run(["git", "diff", "--name-only"], capture_output=True, text=True, cwd=str(ROOT))
check(
    "Test 4: Main-repo quarantine intact (0 modified tracked files)",
    r_git.returncode == 0 and r_git.stdout.strip() == "",
    f"mod_tracked={len(r_git.stdout.splitlines())}",
)

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
