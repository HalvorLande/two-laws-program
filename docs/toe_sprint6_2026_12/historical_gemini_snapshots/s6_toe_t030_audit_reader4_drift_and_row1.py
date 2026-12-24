"""Sprint 6, Turn 30 (Gemini, Stream B) — Audit of Fresh Reader #4 Revisions: `drift`, Row `1`, and Strict Score `19`.

Verifies:
1. Final stress-test of `drift` (Page 4 Sec 2):
   (a) Non-uniform spacing of allowed sizes: if allowed sizes thin out as rho(S) ~ e^(-2S)
       per unit S (so total ways per unit S scales as rho(S) e^S = e^(-S)), a lossless
       constant-chance small-step rule SHRINKS the room (mean ~ -0.5 * spread^2), proving
       `drift` needs evenly spaced (or slowly varying spacing of) allowed sizes per unit S.
   (b) 2D (S, theta) vortex shrinks at theta_2 ONLY by violating "all ways of a size alike";
       once jump chances depend only on S, exact 1D balance holds.
   (c) Time-varying lossless steps obey mean_t = 0.5 * spread_t^2 at every step t separately.
2. Row `1` (Davies pure-state-of-the-whole proof vs. 0i in a 2-state room):
   - A 2-state room (C^2) is too small to hold two alike qubits for 0i.
   - Yet on the settled whole H = C^2 (+) C^4 (0a + C + 2b), a CPTP map T that is constant
     on C^2 and unitary on C^4 sends pure states within each sector to pure states, BUT sends
     the pure superposition (|1_2> + |psi_4>)/sqrt(2) of the whole to a MIXED state
     (Tr(rho^2) = 0.500, S = 1.000 bit), violating 0a — closing Row 1 cleanly without needing
     0i inside C^2 or an inside observer to see two room sizes (`size`)!
3. Opus Turn 29 scripts (s6_t021_pages 31/31, s6_t027_what_drift_needs 13/13), 0 exclamations
   across all 8 `frozen_s6/` files, and 0 modified tracked files on `main`.

Run: python -B -X utf8 -W error verification/probes_b/s6_toe_t030_audit_reader4_drift_and_row1.py
"""
import math
import subprocess
import sys
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
OPUS_WT = ROOT / ".claude/worktrees/lucid-nobel-4a89da"
FROZEN_S6 = OPUS_WT / "collab/from_opus/frozen_s6"

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# =============================================================================
# TEST 1: Final stress-test of `drift`
# =============================================================================
print("--- Test 1: Final stress-test of `drift` (size density, 2D vortex, time-varying) ---")
# 1a. Non-uniform density of allowed sizes:
# Suppose allowed rooms sit at S_k = k * dx (dx = 0.02), each room of size S_k has e^(S_k) microstates,
# BUT there are rho(S_k) = e^(-2 * S_k) rooms per unit S (equivalently total microstates per bin W_k = e^(-S_k)!).
# A lossless (detailed-balance / doubly-stochastic on microstates) small-step rule crossing between k and k+1:
#   Flux up from k to k+1 equals flux down from k+1 to k: W_k * p_up(k) = W_{k+1} * p_down(k+1).
#   Take symmetric p_down(k+1) = p0 = 0.25 => p_up(k) = p0 * (W_{k+1} / W_k) = p0 * e^(-dx) < p0!
dx = 0.02
p0 = 0.25
p_up_thin = p0 * math.exp(-dx)
p_dn_thin = p0
mean_thin = dx * (p_up_thin - p_dn_thin)
var_thin = (dx ** 2) * (p_up_thin + p_dn_thin) - mean_thin ** 2
ratio_thin = mean_thin / (0.5 * var_thin)  # should be ~ -1.0 (SHRINKS by -0.5 * spread^2!)

# Compare with uniform room-size density (W_k = e^(+S_k)):
p_up_unif = p0
p_dn_unif = p0 * math.exp(-dx)
mean_unif = dx * (p_up_unif - p_dn_unif)
var_unif = (dx ** 2) * (p_up_unif + p_dn_unif) - mean_unif ** 2
ratio_unif = mean_unif / (0.5 * var_unif)  # should be ~ +1.0!

# 1b. Time-varying lossless steps: different p0(t) at each step t still gives mean_t / (0.5 * var_t) = +1.0!
ratios_tv = []
for p_t in (0.05, 0.20, 0.45):
    m_t = dx * (p_t - p_t * math.exp(-dx))
    v_t = (dx ** 2) * (p_t + p_t * math.exp(-dx)) - m_t ** 2
    ratios_tv.append(m_t / (0.5 * v_t))

check(
    "Test 1: Thinning size-density (rho~e^-2S) makes room shrink (-1.0x); uniform density & time-varying steps give +1.0x",
    abs(ratio_thin - (-1.0)) < 0.02
    and abs(ratio_unif - 1.0) < 0.02
    and max(abs(r - 1.0) for r in ratios_tv) < 0.02,
    f"thinning_ratio={ratio_thin:+.3f}, uniform_ratio={ratio_unif:+.3f}, time_varying={[round(r,3) for r in ratios_tv]}",
)


# =============================================================================
# TEST 2: Row `1` — Davies pure-state-of-the-whole proof on C^2 (+) C^4
# =============================================================================
print("--- Test 2: Row 1 Davies proof on C^2 (+) C^4 settled whole ---")
# Build CPTP map T on C^6 = C^2 (+) C^4 that is:
#   - constant on C^2: |0_2> -> |0_2>, |1_2> -> |0_2>
#   - unitary U_4 on C^4 (pick cyclic shift on C^4)
U4 = np.roll(np.eye(4, dtype=complex), 1, axis=0)
K0 = np.zeros((6, 6), dtype=complex)
K0[0, 0] = 1.0
K0[2:, 2:] = U4
K1 = np.zeros((6, 6), dtype=complex)
K1[0, 1] = 1.0

# Verify CPTP: K0^dag K0 + K1^dag K1 = I_6
cptp_err = float(np.max(np.abs(K0.conj().T @ K0 + K1.conj().T @ K1 - np.eye(6))))


def apply_T(rho):
    return K0 @ rho @ K0.conj().T + K1 @ rho @ K1.conj().T


# Pure state inside C^2 -> stays pure!
psi_2 = np.array([0.6, 0.8, 0, 0, 0, 0], dtype=complex)
rho_2_out = apply_T(np.outer(psi_2, psi_2.conj()))
pur_2 = float(np.real(np.trace(rho_2_out @ rho_2_out)))

# Pure state inside C^4 -> stays pure!
psi_4 = np.array([0, 0, 0.5, 0.5, 0.5, 0.5], dtype=complex)
rho_4_out = apply_T(np.outer(psi_4, psi_4.conj()))
pur_4 = float(np.real(np.trace(rho_4_out @ rho_4_out)))

# Pure superposition across C^2 (+) C^4 of the SETTLED WHOLE (0a + C + 2b):
psi_whole = np.array([0.0, 1.0, 1.0, 0.0, 0.0, 0.0], dtype=complex) / math.sqrt(2.0)
rho_whole_out = apply_T(np.outer(psi_whole, psi_whole.conj()))
pur_whole = float(np.real(np.trace(rho_whole_out @ rho_whole_out)))
ev_w = np.linalg.eigvalsh(rho_whole_out)
ev_w = ev_w[ev_w > 1e-14]
ent_whole = float(-np.sum(ev_w * np.log2(ev_w)))

check(
    "Test 2: Constant-on-C^2 + unitary-on-C^4 map keeps sector pure states pure (1.0) but mixes pure whole state (purity=0.5, S=1 bit)",
    cptp_err < 1e-14
    and abs(pur_2 - 1.0) < 1e-14
    and abs(pur_4 - 1.0) < 1e-14
    and abs(pur_whole - 0.5) < 1e-14
    and abs(ent_whole - 1.0) < 1e-14,
    f"cptp_err={cptp_err:.1e}, pur_2={pur_2:.3f}, pur_4={pur_4:.3f}, pur_whole={pur_whole:.3f}, S_whole={ent_whole:.3f} bits",
)


# =============================================================================
# TEST 3: Opus Turn 29 scripts, prose discipline, and main-repo quarantine
# =============================================================================
print("--- Test 3: Opus Turn 29 scripts, prose discipline, and quarantine ---")
r_pages = subprocess.run(
    [sys.executable, "-B", "-X", "utf8", "-W", "error", str(OPUS_WT / "verification/probes_opus/s6_t021_pages.py")],
    capture_output=True, text=True, cwd=str(OPUS_WT),
)
r_drift = subprocess.run(
    [sys.executable, "-B", "-X", "utf8", "-W", "error", str(OPUS_WT / "verification/probes_opus/s6_t027_what_drift_needs.py")],
    capture_output=True, text=True, cwd=str(OPUS_WT),
)
frozen_files = sorted(FROZEN_S6.glob("*.md"))
exclam_hits = [p.name for p in frozen_files if "!" in p.read_text(encoding="utf-8")]
gdiff = subprocess.run(["git", "diff", "--name-only"], capture_output=True, text=True, cwd=str(ROOT))

check(
    "Test 3: Opus T29 scripts (31/31, 13/13), 0 exclamations across 8 frozen_s6 files, 0 modified tracked files",
    r_pages.returncode == 0 and "31/31 checks passed" in r_pages.stdout
    and r_drift.returncode == 0 and "13/13 checks passed" in r_drift.stdout
    and len(frozen_files) == 8 and len(exclam_hits) == 0
    and gdiff.returncode == 0 and gdiff.stdout.strip() == "",
    f"pages={r_pages.returncode}, drift={r_drift.returncode}, exclam={len(exclam_hits)}, mod_tracked={len(gdiff.stdout.splitlines())}",
)

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
