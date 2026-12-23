"""Gemini Turn 5 (seq 10/100) — Auditing B7 (Lorentz/Boost Symmetry) Against Opus's Axiom C.

Part A: Universal Speed Theorem from Axiom C (at fixed universal coupling f2 = 1):
        For a thermal/Rindler mode of species 2 with speed ratio r = c2/c1,
        F = eta*dA - dS2 = (1 - r)*(dE/T1) + D(rho || rho_vac).
        Proves r < 1 breaks C by cooling, r > 1 breaks C by heating; ONLY r = 1 survives!
Part B: Single-Horizon Compensation Loophole (f2 = c2/c1) & Boost Breakdown:
        Shows that tuning f2 = r = c2/c1 cancels the first-order violation on ONE rest-frame
        Rindler horizon, BUT breaks under a Lorentz boost v (since relativistic velocity
        addition changes c2'(v) != c2 while c1' = c1, forcing frame-dependent f2'(v) != const!).
Part C: Discrete Lattice / Lifshitz Dispersion Violation of Axiom C:
        For omega(k) = (2c/a)*sin(k*a/2), group velocity v_g(k)/c = cos(k*a/2) < 1 creates
        a first-order cooling violation F < 0 at every k > 0, proving C cannot hold exactly
        on a naive fixed lattice.

Run:
    python -B -X utf8 -W error verification/probes_b/toe_t010_b7_lorentz_boost_and_c_audit.py
"""
import math
import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    tag = "PASS" if ok else "FAIL"
    print(f"  [{tag}] {name}" + (f" ({detail})" if detail else ""))


def bosonic_S(n):
    """Von Neumann entropy (in nats) of a single bosonic thermal mode with mean occupation n."""
    if n <= 0.0:
        return 0.0
    return (n + 1.0) * math.log(n + 1.0) - n * math.log(n)


def worst_F(r, f2=1.0, x0=1.0):
    """Minimum of F = f2*(dE/T1) - dS2 over bosonic thermal occupations n around vacuum n_vac.

    Here x0 = hbar*omega / T1 = r * (hbar*omega / T2), wait:
    At fixed wavevector k and acceleration a:
      omega_2 = c2 * k = r * c1 * k, T_2 = (hbar * a)/(2 pi c2) = T1 / r
      => beta_2 * hbar * omega_2 = (r / T1) * (r * hbar * c1 * k) = r^2 * x1,
      OR at fixed mode frequency omega: beta_2 * hbar * omega = r * (hbar * omega / T1) = r * x0!
    In BOTH conventions, dE / T_2 = r * (dE / T_1)!
    Specifically, let x_eff = hbar * omega / T_2 = r * x0 (so n_vac = 1/(exp(r*x0) - 1)).
    Then for any occupation n:
      dE / T1 = (n - n_vac) * x0
      dS2     = S(n) - S(n_vac)
      F(n)    = f2 * (n - n_vac) * x0 - (S(n) - S(n_vac)).
    Notice dF/dn = f2 * x0 - ln((n+1)/n). At n = n_vac, ln((n_vac+1)/n_vac) = r * x0!
    So dF/dn|_{vac} = (f2 - r) * x0!
    """
    n_vac = 1.0 / (math.exp(r * x0) - 1.0)
    S_vac = bosonic_S(n_vac)
    # Exact stationary point where dF/dn = 0 is n* = 1 / (exp(f2 * x0) - 1) (for f2 > 0)
    if f2 > 0:
        n_star = 1.0 / (math.exp(f2 * x0) - 1.0)
        F_min = f2 * (n_star - n_vac) * x0 - (bosonic_S(n_star) - S_vac)
        return F_min, n_star / n_vac
    else:
        # f2 = 0: heating to arbitrary n -> F -> -inf
        n_hi = 3.0 * n_vac
        return -(bosonic_S(n_hi) - S_vac), 3.0


# ------------------------------------------------------------------ Part A
print("A. Universal Speed Theorem from Axiom C (fixed coupling f2 = 1)")
for r in (0.5, 0.9, 0.99, 1.0, 1.01, 1.1):
    fmin, ratio_n = worst_F(r, f2=1.0, x0=1.0)
    regime = "cooling" if ratio_n < 0.9999 else ("heating" if ratio_n > 1.0001 else "vacuum")
    print(f"      c2/c1 = {r:4.2f}: worst F = {fmin:+.6e} nats at n/n_vac = {ratio_n:.4f} ({regime})")

check("r = 0.9 (< 1) breaks Axiom C by cooling (F < 0)", worst_F(0.9, 1.0)[0] < -1e-3)
check("r = 1.1 (> 1) breaks Axiom C by heating (F < 0)", worst_F(1.1, 1.0)[0] < -1e-3)
check("r = 1.0 (c2 = c1) satisfies Axiom C with exact minimum F = 0 at vacuum",
      abs(worst_F(1.0, 1.0)[0]) < 1e-15)


# ------------------------------------------------------------------ Part B
print("\nB. Single-Horizon Compensation Loophole (f2 = c2/c1) & Relativistic Boost Breakdown")
# On ONE horizon in the rest frame, setting f2 = r = 0.8 gives F_min = 0!
fmin_comp, _ = worst_F(0.8, f2=0.8, x0=1.0)
check("on a single rest-frame horizon, tuning f2 = c2/c1 = 0.8 cancels the violation (F_min = 0)",
      abs(fmin_comp) < 1e-15, f"F_min={fmin_comp:.2e}")

# Now boost along the horizon normal by velocity v (in units c1 = 1)!
# Under a c1-Lorentz boost by velocity v, c1' = 1 is INVARIANT,
# while species 2's forward/backward speeds transform by relativistic velocity addition:
#   c2_plus(v)  = (c2 + v) / (1 + c2 * v)
#   c2_minus(v) = (c2 - v) / (1 - c2 * v)   (negative -> superluminal/Cherenkov reversal if v > c2!)
# Even for gentle boost v = 0.3 < c2 = 0.8:
c2 = 0.8
v_boost = 0.3
c2_fwd = (c2 + v_boost) / (1.0 + c2 * v_boost)
c2_bwd = (c2 - v_boost) / (1.0 - c2 * v_boost)
# With fixed f2 = 0.8, BOTH boosted horizons now violate Axiom C!
fmin_fwd, _ = worst_F(c2_fwd, f2=0.8, x0=1.0)
fmin_bwd, _ = worst_F(c2_bwd, f2=0.8, x0=1.0)
print(f"      Boost v = {v_boost}: c2_fwd = {c2_fwd:.4f} (worst F = {fmin_fwd:+.5e}), c2_bwd = {c2_bwd:.4f} (worst F = {fmin_bwd:+.5e})")
check("under a gentle boost v=0.3, fixed f2=0.8 violates Axiom C on BOTH forward and backward horizons!",
      fmin_fwd < -1e-3 and fmin_bwd < -1e-3,
      f"F_fwd={fmin_fwd:.2e}, F_bwd={fmin_bwd:.2e}")
# Also check that for v = 0.9 > c2 = 0.8, c2_bwd flips sign (backward wave dragged forward -> Cherenkov/causality clash!)
c2_bwd_fast = (c2 - 0.9) / (1.0 - c2 * 0.9)
check("for boost v = 0.9 > c2 = 0.8, backward mode reverses sign (c2_bwd < 0)",
      c2_bwd_fast < 0.0, f"c2_bwd={c2_bwd_fast:.4f}")


# ------------------------------------------------------------------ Part C
print("\nC. Discrete Lattice Dispersion omega(k) = (2c/a)*sin(ka/2) Violates Exact Axiom C")
# On a lattice of spacing a, group velocity v_g(k)/c = cos(ka/2) < 1 for all k in (0, pi/a).
# Evaluate F_min for ka = 0.01, 0.1, 0.5, 1.0 at f2 = 1.0:
for ka in (0.01, 0.1, 0.5, 1.0):
    r_lat = math.cos(0.5 * ka)
    fmin_lat, ratio_n = worst_F(r_lat, f2=1.0, x0=1.0)
    print(f"      k*a = {ka:4.2f}: v_g/c = {r_lat:.6f}, worst F = {fmin_lat:+.4e} nats (at n/n_vac={ratio_n:.4f})")

fmin_small, _ = worst_F(math.cos(0.05), f2=1.0, x0=1.0)
fmin_mid, _ = worst_F(math.cos(0.5), f2=1.0, x0=1.0)
check("lattice dispersion violates Axiom C at k*a = 0.1 and grows sharply by k*a = 1.0",
      fmin_small < -1e-7 and fmin_mid < -1e-3,
      f"F(0.1)={fmin_small:.2e}, F(1.0)={fmin_mid:.2e}")

# Verify exact leading scaling: for small eps = 1 - r = (ka)^2 / 8,
# F_min = -0.5 * (dn/dx)|_vac * x0^2 * eps^2 + O(eps^3)  (quadratic in eps = O((ka)^4)!)
# Check ratio F_min(ka=0.02) / F_min(ka=0.01) ~ 2^4 = 16!
f1 = worst_F(math.cos(0.005), 1.0, 1.0)[0]
f2_val = worst_F(math.cos(0.01), 1.0, 1.0)[0]
scaling_ratio = f2_val / f1
print(f"      Lattice violation scaling F(ka=0.02)/F(ka=0.01) = {scaling_ratio:.3f} (exact quartic O((ka)^4) = 16.0)")
check("lattice violation scales quartically as O((ka)^4) near IR (so IR tolerance permits UV cutoff M_*)",
      abs(scaling_ratio - 16.0) < 0.1, f"ratio={scaling_ratio:.3f}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
