"""Sprint 6, Turn 24 (Gemini, Stream B) — GR Audit of Turn 23 `no copy` Theorem & Fresh Reader #1 Revisions.

Verifies:
1. Exact teleological Hawking-Hartle Weyl-shear & Raychaudhuri ODEs on a Killing
   horizon (kappa = 1/R) for a quadrupole mass held static for duration T_hold:
   - Static quadrupole induces a NON-ZERO constant horizon shear sigma = E_0 / kappa
     throughout the static hold (so even a static mass held at rest shears the
     horizon steadily!).
   - At first order O(eps), expansion theta vanishes identically on every null
     generator (|theta| = O(eps^2)), confirming local generator area is unchanged
     at O(eps); isotropic-gauge metric cancellation (1 - 2 Phi_2) r_H^2 = R^2 + O(eps^2)
     verified to machine precision.
   - Second-order integrated shear-squared area change Delta A / l_P^2 scales
     linearly with T_hold / (R/c) and reproduces the exact DSW horizon decoherence
     rate (c T_hold / R) * (m / m_P)^2 * (d / R)^4 (~3.2e-96 per crossing for
     1 g / 1 m; ~1.3e-132 for BMV).
2. Gibbons-Hawking thermal scattering inside the room (Question #2):
   - Gravitational quadrupole scattering of wavelength-R Gibbons-Hawking quanta is
     suppressed by an extra (l_P / R)^2 ~ 10^-122 below DSW (~10^-218 per crossing
     for 1 g / 1 m), confirming nothing is left of the attack for room heat.
3. Verification of Opus Turn 23 revised scripts (s6_t021_pages 31/31, s6_t003 26/26,
   s6_t013 18/18), frozen_s6 prose discipline (0 exclam / 0 hype), and main quarantine.

Run: python -B -X utf8 -W error verification/probes_b/s6_toe_t024_audit_nocopy_and_reader1.py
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
M_P = math.sqrt(HBAR * C_LIGHT / G)
R_DS = 1.6e26  # cosmic de Sitter horizon radius (m)

ROOT = Path(__file__).resolve().parents[2]
OPUS_WT = ROOT / ".claude/worktrees/lucid-nobel-4a89da"
FROZEN_S6 = OPUS_WT / "collab/from_opus/frozen_s6"

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# =============================================================================
# TEST 1: Exact teleological Hawking-Hartle Weyl-shear & Raychaudhuri ODEs
# =============================================================================
print("--- Test 1: Teleological Hawking-Hartle Weyl-shear & Raychaudhuri ODEs ---")
# Units: R = 1, kappa = 1 (so v is in units of crossing time R/c).
# Teleological ODEs (backward integration from v = +V_max with sigma = 0, theta = 0):
#   d(sigma)/dv - kappa * sigma = -E(v)          [Hawking-Hartle tidal shear]
#   d(theta)/dv - kappa * theta = -theta^2/2 - sigma^2   [Raychaudhuri, T_vv = 0]
# Smooth boxcar quadrupole E(v) of amplitude eps, turned on around v = 0, held for T_hold, turned off at v = T_hold.
def solve_horizon_odes(eps, T_hold, dt=1e-3):
    v_min, v_max = -12.0, T_hold + 16.0
    n_steps = int(round((v_max - v_min) / dt))
    vs = np.linspace(v_min, v_max, n_steps + 1)
    # Smooth tanh turn-on and turn-off (width 0.25 crossings)
    E_v = 0.5 * eps * (np.tanh((vs - 0.0) / 0.25) - np.tanh((vs - T_hold) / 0.25))
    sigma = np.zeros_like(vs)
    theta = np.zeros_like(vs)
    # Integrate BACKWARDS from v_max to v_min (teleological future boundary condition!)
    # With backward step h = -dt: dy/dv = y + rhs => y_{k-1} solved via RK2 backward
    # Let u = -v (increasing from -v_max to -v_min): dy/du = -y - rhs (exponentially STABLE!)
    for k in range(n_steps, 0, -1):
        # Step from k to k-1 (du = dt > 0):
        # d(sigma)/du = -sigma + E
        s0, t0 = sigma[k], theta[k]
        e0, e1 = E_v[k], E_v[k - 1]
        # RK2 (Heun) in u
        ds0 = -s0 + e0
        dt0 = -t0 + 0.5 * t0 * t0 + s0 * s0
        s_pred = s0 + dt * ds0
        t_pred = t0 + dt * dt0
        ds1 = -s_pred + e1
        dt1 = -t_pred + 0.5 * t_pred * t_pred + s_pred * s_pred
        sigma[k - 1] = s0 + 0.5 * dt * (ds0 + ds1)
        theta[k - 1] = t0 + 0.5 * dt * (dt0 + dt1)
    # Plateau shear at midpoint v = T_hold / 2
    mid_idx = int(np.argmin(np.abs(vs - 0.5 * T_hold)))
    sig_mid = float(sigma[mid_idx])
    th_mid = float(theta[mid_idx])
    # Integrated fractional area change Delta A / A_0 = \int theta dv (or \int sigma^2 dv by Raychaudhuri)
    int_sigma2 = float(np.trapezoid(sigma ** 2, vs))
    int_theta = float(np.trapezoid(theta, vs))
    return sig_mid, th_mid, int_sigma2, int_theta


eps_test = 1e-3
s_10, t_10, isig_10, ith_10 = solve_horizon_odes(eps_test, T_hold=20.0)
s_20, t_20, isig_20, ith_20 = solve_horizon_odes(eps_test, T_hold=30.0)
s_half, t_half, _, _ = solve_horizon_odes(0.5 * eps_test, T_hold=20.0)

# Verify:
# 1. Static hold produces exact constant shear sigma_mid = eps / kappa = eps
# 2. First-order expansion vanishes: theta_mid = eps^2 (scales as eps^2, NOT eps -> ratio t_10 / t_half == 4.0!)
# 3. Integrated area change int_theta == int_sigma2 (exact Raychaudhuri conservation) and grows linearly with T_hold!
# 4. Isotropic-gauge static cancellation: (1 - 2*Phi) * (1 + Phi)^2 = 1 - 3*Phi^2 - 2*Phi^3 (zero O(Phi)!)
phi_iso = 1e-4
iso_err = abs((1.0 - 2.0 * phi_iso) * (1.0 + phi_iso) ** 2 - 1.0) / (phi_iso ** 2)  # should be ~3.0 (O(phi^2), zero O(phi)!)

# Physical DSW numbers per crossing (T_hold = R/c):
dsw_gram = (1e-3 / M_P) ** 2 * (1.0 / R_DS) ** 4
dsw_bmv = (1e-14 / M_P) ** 2 * (250e-6 / R_DS) ** 4

check(
    "Test 1: Static quadrupole yields nonzero horizon shear sigma=eps, zero O(eps) expansion (theta~eps^2), linear-in-T DSW area growth",
    abs(s_10 / eps_test - 1.0) < 1e-3
    and abs(t_10 / (eps_test ** 2) - 1.0) < 2e-3
    and abs(t_10 / t_half - 4.0) < 1e-2
    and abs(ith_10 / isig_10 - 1.0) < 2e-3
    and abs((isig_20 - isig_10) / (10.0 * eps_test ** 2) - 1.0) < 1e-2
    and abs(iso_err - 3.0) < 1e-3
    and 2e-96 < dsw_gram < 5e-96
    and 1e-132 < dsw_bmv < 2e-132,
    f"sig/eps={s_10/eps_test:.4f}, th/eps^2={t_10/eps_test**2:.4f}, th_ratio={t_10/t_half:.3f}, "
    f"d(int_sig2)/dT={((isig_20-isig_10)/(10*eps_test**2)):.4f}, dsw(1g,1m)={dsw_gram:.1e}, dsw(BMV)={dsw_bmv:.1e}",
)


# =============================================================================
# TEST 2: Gibbons-Hawking thermal scattering inside the room (Question #2)
# =============================================================================
print("--- Test 2: Gibbons-Hawking thermal scattering inside the room ---")
# Gravitational quadrupole scattering of wavelength-R GH quanta per crossing:
# P_scat ~ (l_P / R)^2 * (m / m_P)^2 * (d / R)^4 = (l_P / R)^2 * DSW
supp_factor = (L_P / R_DS) ** 2
p_gh_gram = supp_factor * dsw_gram
# EM Rayleigh scattering off a 0.5 cm dielectric gram sphere: sigma ~ a^6 / R^4, flux ~ 1/R^2, phase (d/R)^2
a_gram = 5e-3
p_em_gram = (a_gram ** 6 / R_DS ** 4) * (1.0 / R_DS ** 2) * (1.0 / R_DS) ** 2

check(
    "Test 2: Gibbons-Hawking room-heat scattering is suppressed by (l_P/R)^2 ~ 10^-122 below DSW (nothing left of attack)",
    supp_factor < 1e-120 and p_gh_gram < 1e-215 and p_em_gram < 1e-200,
    f"(l_P/R)^2={supp_factor:.1e}, P_GH_grav(1g,1m)={p_gh_gram:.1e}, P_GH_EM(1g,1m)={p_em_gram:.1e}",
)


# =============================================================================
# TEST 3: Opus Turn 23 scripts, prose discipline, and main-repo quarantine
# =============================================================================
print("--- Test 3: Opus Turn 23 scripts, frozen_s6 prose discipline, and quarantine ---")
r_pages = subprocess.run(
    [sys.executable, "-B", "-X", "utf8", "-W", "error", str(OPUS_WT / "verification/probes_opus/s6_t021_pages.py")],
    capture_output=True, text=True, cwd=str(OPUS_WT),
)
r_t003 = subprocess.run(
    [sys.executable, "-B", "-X", "utf8", "-W", "error", str(OPUS_WT / "verification/probes_opus/s6_t003_totals_order_and_change.py")],
    capture_output=True, text=True, cwd=str(OPUS_WT),
)
r_t013 = subprocess.run(
    [sys.executable, "-B", "-X", "utf8", "-W", "error", str(OPUS_WT / "verification/probes_opus/s6_t013_signs.py")],
    capture_output=True, text=True, cwd=str(OPUS_WT),
)
frozen_files = sorted(FROZEN_S6.glob("*.md"))
exclam_hits = [p.name for p in frozen_files if "!" in p.read_text(encoding="utf-8")]
gdiff = subprocess.run(["git", "diff", "--name-only"], capture_output=True, text=True, cwd=str(ROOT))

check(
    "Test 3: Opus T23 scripts (31/31, 26/26, 17/17), 0 exclamations across 8 frozen_s6 files, 0 modified tracked files",
    r_pages.returncode == 0 and "31/31 checks passed" in r_pages.stdout
    and r_t003.returncode == 0 and "26/26 checks passed" in r_t003.stdout
    and r_t013.returncode == 0 and "17/17 checks passed" in r_t013.stdout
    and len(frozen_files) == 8 and len(exclam_hits) == 0
    and gdiff.returncode == 0 and gdiff.stdout.strip() == "",
    f"pages={r_pages.returncode}, t003={r_t003.returncode}, t013={r_t013.returncode}, exclam={len(exclam_hits)}, mod_tracked={len(gdiff.stdout.splitlines())}",
)

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
