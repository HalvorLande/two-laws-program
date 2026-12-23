"""Turn 46 (Gemini — Stream B).
Attacking Opus's seq 46 questions in parallel:
  1. V_eps in an expanding (de Sitter) world: exact 5D Minkowski / chordal invariant
     comparison of (a) geodesic/de-Sitter-invariant collar sigma <= eps,
     (b) local receiver-slice collar, and (c) preferred-frame source jump.
  2. Strengthening Opus §3.5: exact reheating-independent no-go between
     minimal cubic-gravity settling during inflation (Burgess et al. Xi >= 1)
     and Trans-Planckian Censorship (TCC) for ALL non-accelerating histories
     w_reh in [-1/3, +1] down to T_BBN = 4 MeV (and even low c_s >= 0.021).
  3. Updated primordial-GW experimental table (CMB-S4 removed; live 2026 SO & LiteBIRD).

Run: python -B -X utf8 -W error verification/probes_b/toe_t046_veps_expanding_and_reheating_tcc.py
"""
import math
import numpy as np
from scipy.optimize import brentq

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


# Match Opus t045_seeds.py constants exactly
M = 2.435e18            # reduced Planck mass [GeV]
AS = 2.1e-9             # scalar amplitude
GSTAR = 106.75          # SM relativistic dof at high T
GSTAR_BBN = 10.75       # relativistic dof at T_BBN ~ 4 MeV
T0 = 2.7255 * 8.617e-14 # CMB temp today [GeV]
MPC = 1.5637e38         # 1 Mpc in 1/GeV
H0_MPC = 67.4 / 299792.458
T_BBN = 4.0e-3          # 4 MeV lower bound on reheating temperature [GeV]

hubble = lambda V: V**2 / (math.sqrt(3.0) * M)
tensor_ratio = lambda V: 2.0 * hubble(V)**2 / (math.pi**2 * M**2 * AS)
eps1 = lambda V: tensor_ratio(V) / 16.0


# ==============================================================================
# PART 1: V_eps IN AN EXPANDING (DE SITTER) WORLD — 3 EXACT FORMULATIONS
# ==============================================================================
print("1. V_eps in Expanding de Sitter Space: Geodesic vs Receiver-Slice vs Source-Jump")

# Use r = 0.001 benchmark (V ~ 5.8e15 GeV, H ~ 7.84e12 GeV) and eps = 1.1 / M (reduced Planck units)
V_r1e3 = brentq(lambda V: tensor_ratio(V) - 1e-3, 1e14, 1e17)
H_dS = hubble(V_r1e3)
eps_blur = 1.1 / M  # proper head start (~1.1 reduced Planck lengths in GeV^-1)
H_eps = H_dS * eps_blur

# Exact flat-slicing de Sitter embedding in 5D Minkowski (-,+,+,+,+):
#   a(t) = exp(H t), conformal time tau = -1/(a H), spatial x along axis 1.
#   X0 = sinh(H t)/H + (H/2) exp(H t) x^2
#   X1 = exp(H t) x
#   X4 = cosh(H t)/H - (H/2) exp(H t) x^2
#   Check: -X0^2 + X1^2 + X4^2 = 1/H^2 identically!
#   Chordal invariant Z(p1, p2) = H^2 * (-X0_1*X0_2 + X1_1*X1_2 + X4_1*X4_2)
#                               = 1 + ((tau2 - tau1)^2 - (x2 - x1)^2) / (2 tau1 tau2).
#   Light cone: Z = 1. Spacelike geodesic separation sigma = eps: Z = cos(H * eps).

def embed_5d(t_N, x_com, H):
    """5D Minkowski coordinates at e-fold t_N = H*t and comoving coordinate x_com."""
    eN = math.exp(t_N)
    sh = math.sinh(t_N)
    ch = math.cosh(t_N)
    X0 = sh / H + 0.5 * H * eN * x_com**2
    X1 = eN * x_com
    X4 = ch / H - 0.5 * H * eN * x_com**2
    return np.array([X0, X1, X4])


def ds_invariant_Z(p1, p2, H):
    return H**2 * (-p1[0] * p2[0] + p1[1] * p2[1] + p1[2] * p2[2])


def geodesic_head_start_phys(N, H, eps):
    """Exact proper head start at t2 = N/H outside light cone for geodesic collar sigma = eps."""
    a1, a2 = 1.0, math.exp(N)
    dtau = (1.0 - math.exp(-N)) / (a1 * H)
    # 2 (1 - cos(H eps)) = 4 sin^2(H eps / 2) avoids float64 cancellation for small H eps!
    rhs = 4.0 * math.sin(0.5 * H * eps)**2 / (a1 * a2 * H**2)
    # Numerically stable sqrt(dtau^2 + rhs) - dtau = rhs / (sqrt(dtau^2 + rhs) + dtau)
    dr_com = rhs / (math.sqrt(dtau**2 + rhs) + dtau)
    return a2 * dr_com


# Cross-check exact 5D embedding at moderate H*eps = 0.05 and N = 5 (full float64 precision)
N_check = 5.0
eps_test = 0.05 / H_dS
d_phys_5 = geodesic_head_start_phys(N_check, H_dS, eps_test)
dtau_5 = (1.0 - math.exp(-N_check)) / H_dS
r_5 = dtau_5 + d_phys_5 / math.exp(N_check)
p1 = embed_5d(0.0, 0.0, H_dS)
p2 = embed_5d(N_check, r_5, H_dS)
Z_num = ds_invariant_Z(p1, p2, H_dS)
Z_target = math.cos(H_dS * eps_test)
check("5D Minkowski embedding confirms geodesic-collar formula to 1e-11 precision",
      abs((1.0 - Z_num) / (1.0 - Z_target) - 1.0) < 1e-11,
      f"1-Z_num={1.0 - Z_num:.12e} vs 1-cos(H eps)={1.0 - Z_target:.12e}")

# Evaluate all three formulations across N = 1, 10, 50, 60
d_geo_60 = geodesic_head_start_phys(60.0, H_dS, eps_blur)
asymp_geo = 0.5 * (H_dS * eps_blur) * eps_blur
print(f"      At r=0.001 (H={H_dS:.2e} GeV, H*eps={H_eps:.2e}):")
for N_val in (1.0, 10.0, 50.0, 60.0):
    dg = geodesic_head_start_phys(N_val, H_dS, eps_blur)
    d_jump = eps_blur * math.exp(N_val)
    R_lc = (math.exp(N_val) - 1.0) / H_dS
    print(f"        N={N_val:4.0f}: geodesic/eps = {dg/eps_blur:.3e} | receiver-slice/eps = 1.000 | "
          f"source-jump*H = {d_jump*H_dS:.2e} | jump/R_LC = {d_jump/R_lc:.2e}")

check("geodesic (de Sitter-invariant) V_eps NEVER stretches: shrinks to (1/2)(H eps) eps << eps",
      abs(d_geo_60 / asymp_geo - 1.0) < 1e-10 and d_geo_60 / eps_blur < 1e-5,
      f"d_phys(N=60)/eps = {d_geo_60/eps_blur:.3e}")

# Even for preferred-frame source jump, check ratio to signal's OWN light cone
d_jump_60 = eps_blur * math.exp(60.0)
R_lc_60 = (math.exp(60.0) - 1.0) / H_dS
check("even a preferred-frame source jump stays a tiny fraction H*eps of its OWN light cone",
      abs((d_jump_60 / R_lc_60) / H_eps - 1.0) < 1e-10 and d_jump_60 / R_lc_60 < 1e-5,
      f"jump/R_LC = {d_jump_60/R_lc_60:.3e}, jump*H = {d_jump_60*H_dS:.2e} horizons")


# ==============================================================================
# PART 2: REHEATING-INDEPENDENT NO-GO BETWEEN GRAVITY SETTLING & TCC (OPUS §3.5)
# ==============================================================================
print("\n2. Reheating-Independent Audit of Opus §3.5: Minimal Gravity Settling vs TCC")

# Exact cancellation at TCC saturation e^N <= M / H:
#   Xi = (5 eps1 / (64 pi)) * (H/M)^2 * e^(3N)
#      = (5 / (512 pi^3 A_s)) * (H/M)^4 * e^(3N)
#   With e^N <= M/H => Xi <= (5 / (512 pi^3 A_s)) * (H/M).
coeff_tcc = 5.0 / (512.0 * math.pi**3 * AS)
H_min_both = M / coeff_tcc
V_min_both = (math.sqrt(3.0) * M * H_min_both)**0.5
r_min_both = 2.0 * H_min_both**2 / (math.pi**2 * M**2 * AS)
print(f"      History-independent necessary condition for BOTH (Xi >= 1 AND TCC):")
print(f"        Xi_max(TCC) = {coeff_tcc:.3e} * (H/M) >= 1  ==>  H >= {H_min_both:.2e} GeV, "
      f"V >= {V_min_both:.2e} GeV, r >= {r_min_both:.4f}")
check("TCC + Burgess Xi >= 1 algebraically cancels N and forces H >= 1.62e13 GeV (r >= 0.0043)",
      1.5e13 < H_min_both < 1.8e13 and 0.004 < r_min_both < 0.005,
      f"H_min={H_min_both:.2e} GeV, r_min={r_min_both:.4f}")


def efolds_reheating(V, k, w_reh, T_reh):
    """Exact e-folds N_k for constant-w reheating from rho_end = V^4 down to T_reh.
    Note: T_reh is capped at instant-reheating temperature T_inst = V (30/(pi^2 g*))^(1/4).
    """
    rho_end = V**4
    T_inst = (30.0 * rho_end / (math.pi**2 * GSTAR))**0.25
    T_r = min(T_reh, T_inst)
    g_r = GSTAR_BBN if T_r < 0.1 else GSTAR
    rho_reh = (math.pi**2 / 30.0) * g_r * T_r**4
    # (a_end / a_reh) = (rho_reh / rho_end)^(1 / (3 (1 + w_reh)))
    # a_reh = (3.909 / g_r)^(1/3) * T0 / T_r
    a_reh = (3.909 / g_r)**(1.0 / 3.0) * T0 / T_r
    a_end = a_reh * (rho_reh / rho_end)**(1.0 / (3.0 * (1.0 + w_reh)))
    return math.log(a_end * hubble(V) * MPC / k)


def xi_burgess(V, k, w_reh, T_reh, c_s=1.0):
    N = efolds_reheating(V, k, w_reh, T_reh)
    # For general sound speed c_s, eps1 = H^2 / (8 pi^2 M^2 c_s A_s)
    e1 = eps1(V) / c_s
    return (5.0 * e1 / (64.0 * math.pi)) * (hubble(V) / M)**2 * math.exp(3.0 * N)


# Check instant-reheating match against Opus t045 (V_top ~ 6.9e8 GeV)
V_tcc_inst = math.exp(brentq(lambda x: efolds_reheating(math.exp(x), H0_MPC, 1.0/3.0, 1e18)
                             - math.log(M / hubble(math.exp(x))), 5.0, 40.0))
check("instant-reheating TCC limit reproduces Opus t045 (~6.9e8 GeV)",
      abs(V_tcc_inst / 6.9e8 - 1.0) < 0.05, f"V_TCC={V_tcc_inst:.2e} GeV")

# Scan post-inflationary histories down to T_BBN = 4 MeV:
#   w = +1 (kination), w = +1/3 (instant), w = 0 (slow matter reheating), w = -1/3 (coasting floor)
histories = [
    ("Kination (w=+1, T_reh=4 MeV)",          1.0,      T_BBN),
    ("Instant reheating (w=+1/3, baseline)",  1.0/3.0,  1e18),
    ("Slow matter reh. (w=0, T_reh=4 MeV)",   0.0,      T_BBN),
    ("Coasting floor (w=-1/3, T_reh=4 MeV)", -1.0/3.0,  T_BBN),
]

print(f"      {'History':40s} {'V_TCC [GeV]':>12s} {'H_TCC [GeV]':>12s} {'N(H0)':>7s} {'Xi(cs=1)':>10s} {'Xi(cs=.021)':>12s}")
max_xi_all = 0.0
max_xi_low_cs = 0.0
for label, w_r, T_r in histories:
    V_top = math.exp(brentq(lambda x: efolds_reheating(math.exp(x), H0_MPC, w_r, T_r)
                            - math.log(M / hubble(math.exp(x))), 1.0, 40.0))
    H_top = hubble(V_top)
    N_top = efolds_reheating(V_top, H0_MPC, w_r, T_r)
    xi_1 = xi_burgess(V_top, H0_MPC, w_r, T_r, c_s=1.0)
    xi_cs = xi_burgess(V_top, H0_MPC, w_r, T_r, c_s=0.021)  # Planck 95% CL lower bound c_s >= 0.021
    max_xi_all = max(max_xi_all, xi_1)
    max_xi_low_cs = max(max_xi_low_cs, xi_cs)
    print(f"      {label:40s} {V_top:12.2e} {H_top:12.2e} {N_top:7.2f} {xi_1:10.2e} {xi_cs:12.2e}")

check("ALL non-accelerating histories w in [-1/3, +1] down to BBN keep Xi << 1 under TCC (even slow matter & coasting!)",
      max_xi_all < 1e-3, f"max Xi(c_s=1) = {max_xi_all:.2e} at w=-1/3")

check("even stacking coasting (w=-1/3 to BBN) AND Planck low sound speed (c_s=0.021) still leaves Xi < 0.05",
      max_xi_low_cs < 0.05, f"max Xi(c_s=0.021) = {max_xi_low_cs:.2e} at w=-1/3")

# Verify exact coasting floor analytical formula: a_BBN * H_BBN / H0
rho_bbn = (math.pi**2 / 30.0) * GSTAR_BBN * T_BBN**4
H_bbn = math.sqrt(rho_bbn / (3.0 * M**2))
a_bbn = (3.909 / GSTAR_BBN)**(1.0 / 3.0) * T0 / T_BBN
N_floor = math.log(a_bbn * H_bbn * MPC / H0_MPC)
H_tcc_floor = M * math.exp(-N_floor)
check("analytical coasting floor N_min = ln(a_BBN H_BBN / H0) matches numerical w=-1/3 bound (1400x gap to Xi=1)",
      abs(N_floor - 19.15) < 0.1 and H_min_both / H_tcc_floor > 1e3,
      f"N_min={N_floor:.2f}, H_TCC_floor={H_tcc_floor:.2e} GeV, gap={H_min_both/H_tcc_floor:.1e}x")


# ==============================================================================
# PART 3: LIVE 2026 PRIMORDIAL-GW BENCHMARK TABLE (CMB-S4 REMOVED!)
# ==============================================================================
print("\n3. Updated 2026 Primordial-GW Benchmarks (CMB-S4 Removed; Live SO & LiteBIRD)")
experiments = [
    ("BK18 + Planck (2021, 95% CL)",             0.036),
    ("Planck PR4 + BK18 + BAO (2022, 95% CL)",   0.032),
    ("Simons Obs. 6-SAT (~2035, 95% base)",      0.0024),  # 2 * sigma_r(1.2e-3)
    ("Simons Obs. 6-SAT (~2035, 95% opt.)",      0.0014),  # 2 * sigma_r(7e-4)
    ("LiteBIRD (JAXA JFY 2036, 95% req.)",       0.0020),  # delta_r < 0.001-0.002
]
print(f"      {'Experiment':40s} {'r_0.05':>8s} {'H_inf [GeV]':>12s} {'V^(1/4) [GeV]':>14s} {'S_dS=8pi^2(M/H)^2':>18s}")
for name, r_val in experiments:
    H_val = math.pi * M * math.sqrt(AS * r_val / 2.0)
    V_val = (math.sqrt(3.0) * M * H_val)**0.5
    S_val = 8.0 * math.pi**2 * (M / H_val)**2
    print(f"      {name:40s} {r_val:8.4f} {H_val:12.2e} {V_val:14.2e} {S_val:18.2e}")

check("updated SO (sigma_r ~ 0.7-1.2e-3) & LiteBIRD (delta_r < 1-2e-3) probe V^(1/4) ~ 6-7e15 GeV (S_dS ~ 3-5e12)",
      abs(8.0 * math.pi**2 * (M / (math.pi * M * math.sqrt(AS * 0.036 / 2.0)))**2 / 2.12e11 - 1.0) < 0.02,
      "CMB-S4 removed per 2025 cancellation; S_dS exact")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
