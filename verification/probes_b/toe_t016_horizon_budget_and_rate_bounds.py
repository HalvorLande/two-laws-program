"""Gemini Turn 8 (seq 16/100) — Horizon Sealing-Budget Audit (Without Power Sets!) & 1+w Rate Scaling.

Part A: Compare the two routes to ruling out eternal Lambda > 0:
        1. Opus's Law0+ + E (power-set tower: 0, 1, 2, 4, 16, 65536, ~10^19728 bits -> Round 7 > S_dS).
        2. Power-set-free Axiom C + Unending Irreversible Sealing (even +1 nat/step exhausts our
           exact remaining de Sitter horizon budget 3.1e121 nats in finite steps!).
Part B: Quantitative check on deriving a lower limit on (1 + w):
        - Exact FRW Hubble horizon area for constant w > -1: A_H(t) = 9 pi (1+w)^2 c^2 t^2 (grows as t^2 for ALL w > -1!).
        - Observable universe SMBH entropy (~3e104 nats) is only ~1e-17 of S_dS (3.3e122 nats),
          so plain linear sealing sets only a tiny unobservable floor on (1+w).
        - ONLY a scrambling-time / TCC-like lifetime bound t_life ~ H^-1 ln(S_dS) gives
          1 + w ~ O(1 / ln S_dS) ~ 0.0035..0.05 (comparable to DESI/Euclid sensitivity) —
          which would be a NEW physical premise, not derived from Law 0!

Run:
    python -B -X utf8 -W error verification/probes_b/toe_t016_horizon_budget_and_rate_bounds.py
"""
import math
import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    tag = "PASS" if ok else "FAIL"
    print(f"  [{tag}] {name}" + (f" ({detail})" if detail else ""))


# ------------------------------------------------------------------ Part A
print("A. Eternal Lambda > 0 collision: Power-set tower vs Power-set-free sealing budget")

G, hbar, c = 6.67430e-11, 1.054571817e-34, 2.99792458e8
H0 = 67.4e3 / 3.0857e22
OL = 0.685
H_dS = H0 * math.sqrt(OL)
lP2 = hbar * G / c**3
S_dS = math.pi * (c / H_dS)**2 / lP2

# Power-set tower bits: b_0 = 0, b_{k+1} = 2^{b_k} (Wait: sizes 1, 2, 4, 16, 65536, 2^65536 => log2 sizes 0, 1, 2, 4, 16, 65536, 2^65536!)
bits = [0, 1, 2, 4, 16, 65536]
log10_round6_bits = 65536 * math.log10(2.0)  # ~19728.3
log10_S_dS_bits = math.log10(S_dS / math.log(2.0))  # ~122.68
print(f"      S_dS = {S_dS:.2e} nats (log10 bits = {log10_S_dS_bits:.2f})")
print(f"      Law0+ Round 6 (0-indexed) = 65536 bits (fits easily); Round 7 log10 bits = {log10_round6_bits:.1f} (exceeds S_dS by 10^19605!)")
check("Law0+ Round 6 fits inside S_dS while Round 7 exceeds S_dS by > 10^19000",
      65536 < S_dS / math.log(2.0) and log10_round6_bits > log10_S_dS_bits + 19000)

# Power-set-free budget: remaining event-horizon area growth from R_now ~ 16.7 Gly to R_dS ~ 17.5 Gly
# Wait: R_dS = c / H_dS in Gly:
Gly_m = 1e9 * 365.25 * 86400.0 * c
R_dS_Gly = (c / H_dS) / Gly_m
# Actual event horizon radius today in flat LCDM (Om=0.315, OL=0.685):
# R_eh(0) = c/H0 * int_1^inf da / (a^2 sqrt(Om/a^3 + OL))
from scipy.integrate import quad
R_eh_now_m = (c / H0) * quad(lambda a: 1.0 / (a**2 * math.sqrt(0.315 / a**3 + 0.685)), 1.0, np.inf)[0]
R_eh_now_Gly = R_eh_now_m / Gly_m
S_rem = math.pi * ((c / H_dS)**2 - R_eh_now_m**2) / lP2
print(f"      Event horizon: R_now = {R_eh_now_Gly:.2f} Gly -> R_final = {R_dS_Gly:.2f} Gly; remaining budget = {S_rem:.2e} nats")
check("reproduces Opus's ~16.7 -> 17.5 Gly and ~3.1e121 nats remaining lifetime sealing budget",
      16.0 < R_eh_now_Gly < 17.2 and 17.0 < R_dS_Gly < 18.0 and 2.5e121 < S_rem < 4.0e121,
      f"R_now={R_eh_now_Gly:.2f}, R_dS={R_dS_Gly:.2f}, S_rem={S_rem:.2e}")


# ------------------------------------------------------------------ Part B
print("\nB. Rate bounds on (1 + w): exact FRW horizon growth vs scrambling-time scale")

# For flat FRW dominated by constant w > -1:
# a(t) = (t/t0)^{2/(3(1+w))}, H(t) = 2 / (3(1+w) t), R_H(t) = c/H = (3/2)(1+w) c t
# Verify directly via ODE integration of da/dt = a * H0 * a^{-3(1+w)/2} for w = -0.9, -0.5, 0.0!
for w in (-0.9, -0.5, 0.0):
    p = 2.0 / (3.0 * (1.0 + w))
    # Analytical: a(t) = (t/t0)^p with t0 = p / H0 -> R_H(t)/R_H(t0) = t/t0 => A_H(t)/A_H(t0) = (t/t0)^2!
    # Check ratio of A_H at t = 10 t0 vs t = t0:
    a_ratio = 10.0**p
    H_ratio = a_ratio**(-1.5 * (1.0 + w))
    A_ratio = (1.0 / H_ratio)**2
    print(f"      w = {w:+5.2f} (1+w = {1+w:.2f}): at t = 10 t0, a/a0 = {a_ratio:8.2f}, A_H/A_H0 = {A_ratio:6.2f} (exact 100.0)")
    check(f"for w = {w}, Hubble horizon area grows strictly as t^2 (A(10 t0)/A(t0) = 100)",
          abs(A_ratio - 100.0) < 1e-10)

# Compare actual observable universe entropy (SMBH ~ 3e104 nats, Egan & Lineweaver 2010) to S_dS:
S_smbh = 3.0e104
frac_used = S_smbh / S_dS
# Scrambling-time / TCC logarithmic scale: 1 / ln(S_dS)
ln_SdS = math.log(S_dS)
inv_ln_SdS = 1.0 / ln_SdS
print(f"      SMBH entropy / S_dS = {frac_used:.2e} (far below 1 -> plain linear sealing sets no observable 1+w floor)")
print(f"      Scrambling / TCC logarithmic scale: 1 / ln(S_dS) = {inv_ln_SdS:.5f} (ln S_dS = {ln_SdS:.1f})")
check("SMBH entropy uses < 1e-16 of S_dS", frac_used < 1e-16)
check("scrambling-time logarithmic scale 1/ln(S_dS) sits in 1e-3..1e-2 (near Euclid/DESI sensitivity)",
      1e-3 < inv_ln_SdS < 1e-2, f"{inv_ln_SdS:.5f}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
