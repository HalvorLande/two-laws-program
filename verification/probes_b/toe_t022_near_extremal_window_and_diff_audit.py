"""Gemini Turn 11 (seq 22/100) — Near-Extremal RN & Kerr Attack on Result E + Diff-Audit Numerics.

Attacks Opus's Turn 21 Result E (Hayden-Preskill cloning window vs. scrambling time) for:
  1. Reissner-Nordstrom (RN) black holes of mass M and charge Q = M sqrt(1 - eps^2), eps in (0, 1].
  2. Kerr black holes along the polar axis (theta = 0) of mass M and spin a = M sqrt(1 - eps^2).

In ingoing Eddington-Finkelstein coordinates (v, r), both metrics have the exact 1+1D radial form:
    ds^2 = -f(r) dv^2 + 2 dv dr,   with f(r) = (r - r_+)(r - r_-) / g(r),
    RN:   g(r) = r^2,        r_+- = M (1 +- eps), kappa_+- = eps / (M (1 +- eps)^2)
    Kerr: g(r) = r^2 + a^2,  r_+- = M (1 +- eps), kappa_+- = eps / (2 M (1 +- eps))  [polar axis]

Check: eps = 1 (Q = a = 0) reduces identically to Schwarzschild (r_+ = 2M = r_s, r_- = 0, kappa_+ = 1/(4M)),
reproducing Opus's exact constant 2 exp(-11/6) = 0.3198 and shortfall 1.55 r_s/c!

Key findings tested here:
  Part A: Control — exact RK4 / analytic RN & Kerr at eps = 1 reproduces Opus's Schwarzschild Result E.
  Part B: Exact two-leg mechanism inside RN & Kerr (eps < 1):
          Unlike Schwarzschild (spacelike singularity at r=0 where r_* is finite), RN & Kerr have an
          inner Cauchy horizon at r_- where r_*(r) -> +infty!
          - Unperturbed interior: outgoing ray from ANY finite tau < tau_+- reaches v -> +infty,
            so Delta_max = +infty!
          - Self-backreaction cutoff (E_Bob <= E_cap AND blueshifted omega_Charlie <= E_cap):
            Optimal emission at tau* ~ hbar / E_cap gives TWO logarithmic legs:
                Delta_max = Delta_1 (outer horizon) + Delta_2 (inner horizon)
                          ~ (1/kappa_+ + 1/kappa_-) ln(2 M eps E_cap / hbar)
            Near extremality (eps -> 0, kappa_- -> kappa_+), Delta_max is NEARLY TWICE t_scr!
            Even with the strict excess-mass cap E_cap = Delta M = M - M_ext, Delta_max > t_scr^(exc)
            AND > t_scr^(full) across a wide semiclassical near-extremal window!
  Part C: What closes the window? ONLY Poisson-Israel mass inflation (if external infalling perturbations
          destroy the Cauchy horizon at r_-, removing Leg 2)!
          With Leg 2 removed (hard wall at r_- or midpoint r = M):
            - Under E_cap = M: Leg 1 alone gives kappa_+ Delta_1 ~ ln(eps S_0) = ln(Delta S) + O(1),
              matching t_scr^(exc) = kappa_+^-1 ln(Delta S) with a MASS-INDEPENDENT O(1) offset!
              Wait: for Kerr (Delta S = eps S_0, tau_+- ~ 2 M eps) vs RN (Delta S = 2 eps S_0),
              check the EXACT O(1) shortfall (positive or negative!) relative to t_scr^(exc)!
            - Under E_cap = Delta M ~ M eps^2: Leg 1 closes WELL BEFORE t_scr^(exc) by 2 ln(1/eps)!
  Part D: Quick numerical sanity check on Axiom C causal-diamond fluctuation scales (Verlinde-Zurek
          delta L ~ sqrt(l_P L) vs perturbative GR delta L ~ l_P) for the Turn 22-23 "Different" audit.

Run:
    python -B -X utf8 -W error verification/probes_b/toe_t022_near_extremal_window_and_diff_audit.py
"""
import math
import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    tag = "PASS" if ok else "FAIL"
    print(f"  [{tag}] {name}" + (f" ({detail})" if detail else ""))


# Units: M = 1, G = c = 1 for geodesic geometry; restore physical constants when evaluating S_0.
def bh_params(kind, eps):
    """Return r_+, r_-, kappa_+, kappa_- in M = 1 units."""
    rp = 1.0 + eps
    rm = 1.0 - eps
    if kind == "RN":
        kp = eps / (rp * rp)
        km = eps / (rm * rm) if rm > 0 else math.inf
    elif kind == "Kerr":
        a2 = 1.0 - eps * eps
        kp = eps / (rp * rp + a2)
        km = eps / (rm * rm + a2) if rm > 0 else math.inf
    else:
        raise ValueError(kind)
    return rp, rm, kp, km


def f_metric(kind, eps, r):
    rp = 1.0 + eps
    rm = 1.0 - eps
    if kind == "RN":
        return (r - rp) * (r - rm) / (r * r)
    a2 = 1.0 - eps * eps
    return (r - rp) * (r - rm) / (r * r + a2)


def r_star(kind, eps, r):
    """Exact tortoise coordinate r_*(r) = int dr / f(r) for r_- < r < r_+ (up to additive constant)."""
    rp, rm, kp, km = bh_params(kind, eps)
    # 1 / f(r) = g(r) / ((r - rp)(r - rm)) = 1 + (1/(2 kp))/(r - rp) - (1/(2 km))/(r - rm)
    val = r + (1.0 / (2.0 * kp)) * math.log(rp - r)
    if rm > 0:
        val -= (1.0 / (2.0 * km)) * math.log(r - rm)
    return val


def freefall_integrals(kind, eps, r_end, n_steps=4000):
    """Exact proper time tau(r_end) and EF shift dv(r_end) = v(r_end) - v(r_+) for E=1 radial infall
    from r_+ down to r_end in (r_-, r_+). Uses smooth substitution r = r_+ - u^2 near r_+?
    Actually dr/dtau = -sqrt(1 - f(r)) is smooth and O(1) everywhere on [r_-, r_+]!"""
    rp = 1.0 + eps
    rs = np.linspace(rp, r_end, n_steps + 1)
    # f <= 0 inside horizon so 1 - f >= 1 everywhere!
    if kind == "RN":
        f_vals = (rs - rp) * (rs - (1.0 - eps)) / (rs * rs)
    else:
        a2 = 1.0 - eps * eps
        f_vals = (rs - rp) * (rs - (1.0 - eps)) / (rs * rs + a2)
    s = np.sqrt(1.0 - f_vals)  # = -dr/dtau >= 1
    dtau_dr = -1.0 / s
    dv_dr = -1.0 / (s * (1.0 + s))
    tau = float(np.trapezoid(dtau_dr, rs))
    dv = float(np.trapezoid(dv_dr, rs))
    return tau, dv


# ------------------------------------------------------------------ Part A: Schwarzschild Control
print("A. Control: RN & Kerr at eps = 1 match Opus's exact Schwarzschild Result E")
for kind in ("RN", "Kerr"):
    rp, rm, kp, km = bh_params(kind, 1.0)
    # Free-fall from r_+ = 2 to r = 0: proper time = (2/3) r_s = 4/3 (in M=1 units!)
    tau_sing, dv_sing = freefall_integrals(kind, 1.0, 1e-12, n_steps=20000)
    # For small emission tau << 1 after crossing r_+=2:
    # r_emit = 2 - tau, v_emit = v_B + tau/2.
    # Outgoing ray hits r=0 at v_hit = v_emit + 2(r_*(0) - r_*(r_emit)).
    # Charlie crosses r_+=2 at v_C = v_B + Delta and hits r=0 at v_C + dv_sing.
    # Last call: v_hit = v_C + dv_sing => Delta = 2(r_*(0) - r_*(2 - tau)) - dv_sing + O(tau).
    # In M=1 units, r_s = 2, so 2 r_*(0) = 0, and 2 r_*(2 - tau) = 4 + 4 ln(tau).
    # Wait: let's compute exact constant c_0 such that tau_last / r_s = c_0 * exp(-kp * Delta)!
    tau_test = 1e-6
    r_emit = 2.0 - tau_test  # since dr/dtau = -1 at r_+ = 2
    v_hit = (tau_test / 2.0) + 2.0 * (r_star(kind, 1.0, 0.0) - r_star(kind, 1.0, r_emit))
    Delta_test = v_hit - dv_sing
    c_0 = (tau_test / 2.0) * math.exp(kp * Delta_test)  # tau / r_s * exp(Delta / (2 r_s))
    opus_const = 2.0 * math.exp(-11.0 / 6.0)
    check(f"{kind} (eps=1) matches Opus's exact Schwarzschild constant 2 e^(-11/6) = {opus_const:.6f}",
          abs(c_0 - opus_const) < 1e-4 and abs(tau_sing - 4.0 / 3.0) < 1e-4,
          f"c_0={c_0:.6f}, tau_sing={tau_sing:.6f} (4/3=1.333333)")

# ------------------------------------------------------------------ Part B: Two-Leg Mechanism in RN & Kerr
print("\nB. Exact Two-Leg Mechanism inside RN & Kerr (eps < 1) — Self-Backreaction Cutoff")
# For any emission radius r_emit in (r_-, r_+) and meeting radius r_meet in (r_-, r_emit):
# 1. Bob's proper time elapsed since r_+: tau_emit = tau(r_emit).
#    Minimal bit energy Bob must spend: E_Bob = hbar ln(2) / (2 pi tau_emit).
# 2. Outgoing null ray has conserved Killing energy |k_v| fixed by:
#      E_Bob = -u_B . k = |k_v| * (dv_B/dtau - 2 (dr_B/dtau) / f(r_emit))
#            = |k_v| * (1/(1+s_e) + 2 s_e / |f(r_emit)|)
#    where s_e = sqrt(1 - f(r_emit)).
# 3. At meeting point r_meet, Charlie (also E=1 free-fall) observes blueshifted energy:
#      omega_Charlie = |k_v| * (1/(1+s_m) + 2 s_m / |f(r_meet)|).
# 4. Exact exterior delay Delta = v_C - v_B between Bob and Charlie crossing r_+:
#      v_B + dv(r_emit) + 2 (r_*(r_meet) - r_*(r_emit)) = v_B + Delta + dv(r_meet)
#      => Delta = 2 (r_*(r_meet) - r_*(r_emit)) + dv(r_emit) - dv(r_meet).
#
# Notice that if BOTH E_Bob <= E_cap AND omega_Charlie <= E_cap:
#   - Pushing r_emit close to r_+ (tau_emit = hbar ln2 / (2 pi E_cap)) maximizes -2 r_*(r_emit)
#     while fixing |k_v| -> (hbar ln2 / (2 pi)) * kappa_+!
#   - Pushing r_meet close to r_- until omega_Charlie = E_cap sets:
#       |f(r_meet)| = 2 |k_v| / E_cap => 2 kappa_- (r_meet - r_-) = 2 |k_v| / E_cap
#       => r_meet - r_- = (kappa_+ / kappa_-) * (hbar ln2 / (2 pi E_cap))!
#   Let's verify this EXACTLY by direct evaluation!

S0_ref = 1.0e79  # 10-solar-mass BH entropy (same benchmark as Opus t021!)
# In M=1 units, S_0(RN) = pi M^2 / l_P^2 => hbar = pi / S0_ref (in G=c=M=1 units);
# for Kerr, A_ext = 8 pi M^2 => S_0(Kerr) = 2 pi M^2 / l_P^2 => hbar = 2 pi / S0_ref!

for kind in ("RN", "Kerr"):
    hbar = (math.pi if kind == "RN" else 2.0 * math.pi) / S0_ref
    print(f"\n  --- {kind} (S_0 = {S0_ref:.1e}) ---")
    print("  eps      kp/km   dS/S0    t_scr_full  t_scr_exc | TwoLeg(M)  TwoLeg(dM) | Leg1_mid(M) Leg1_mid(dM)")
    two_leg_beats_exc_M = True
    two_leg_beats_exc_dM = True
    leg1_vs_exc_offsets_M = []
    for eps in (0.5, 0.1, 1e-2, 1e-3, 1e-4):
        rp, rm, kp, km = bh_params(kind, eps)
        # Entropy above extremality Delta S = S(eps) - S(0):
        # RN: S = pi r_+^2 / hbar = S_0 (1+eps)^2 => dS/S_0 = 2 eps + eps^2
        # Kerr: S = 2 pi M r_+ / hbar = S_0 (1+eps) => dS/S_0 = eps
        dS_ratio = (2.0 * eps + eps * eps) if kind == "RN" else eps
        dS = dS_ratio * S0_ref
        # Excess mass above extremality (at fixed Q for RN, fixed J for Kerr):
        # RN: M - Q = 1 - sqrt(1 - eps^2)
        # Kerr: M - sqrt(J) = 1 - (1 - eps^2)^(1/4)
        dM = (1.0 - math.sqrt(1.0 - eps * eps)) if kind == "RN" else (1.0 - (1.0 - eps * eps) ** 0.25)

        t_scr_full = math.log(S0_ref) / kp
        t_scr_exc = math.log(dS) / kp

        # Exact total free-fall shifts from r_+ to r_- (and midpoint r_mid = 1.0):
        tau_pm, dv_pm = freefall_integrals(kind, eps, rm + 1e-12 * eps, n_steps=4000)
        tau_mid, dv_mid = freefall_integrals(kind, eps, 1.0, n_steps=4000)

        # Compute exact Two-Leg Delta_max and Leg-1-only (meeting at r_mid=1.0) for E_cap in {1.0 (M), dM}:
        res = {}
        for label, E_cap in (("M", 1.0), ("dM", dM)):
            tau_e = hbar * math.log(2.0) / (2.0 * math.pi * E_cap)
            # Asymptotic exactness check: tau_e << eps, so r_emit = rp - tau_e, dv(r_emit) ~ tau_e/2
            # |k_v| = E_cap * (kp * tau_e) = (hbar ln2 / (2 pi)) * kp  (exact to O(tau_e/eps)!)
            kv = (hbar * math.log(2.0) / (2.0 * math.pi)) * kp
            # At r_meet = rm + delta_m: |f(r_meet)| = 2 km delta_m, omega_C = 2 kv / (2 km delta_m) = E_cap
            delta_m = kv / (km * E_cap)
            # Exact Delta = 2(r_*(rm + delta_m) - r_*(rp - tau_e)) + dv(r_emit) - dv(r_meet):
            # r_*(rm + delta_m) = rm + (1/(2 kp)) ln(2 eps) - (1/(2 km)) ln(delta_m)
            # r_*(rp - tau_e)   = rp + (1/(2 kp)) ln(tau_e) - (1/(2 km)) ln(2 eps)
            two_r_diff = (2.0 * (rm - rp)
                          + (1.0 / kp) * math.log(2.0 * eps / tau_e)
                          + (1.0 / km) * math.log(2.0 * eps / delta_m))
            Delta_two = two_r_diff - dv_pm

            # Leg-1-only (if mass inflation kills everything below midpoint r_mid = 1.0, i.e. r_meet = 1.0):
            # r_*(1.0) = 1.0 + (1/(2 kp)) ln(eps) - (1/(2 km)) ln(eps)
            two_r_leg1 = (2.0 * (1.0 - rp)
                          + (1.0 / kp) * math.log(eps / tau_e)
                          + (1.0 / km) * math.log(2.0))
            Delta_leg1 = two_r_leg1 - dv_mid
            res[label] = (Delta_two, Delta_leg1)

        # Print all times in units of 1/kappa_+ so we can compare directly to ln(S_0) and ln(dS)!
        print(f"  {eps:<8.0e} {kp/km:6.3f}  {dS_ratio:7.1e}  {kp*t_scr_full:9.2f}   {kp*t_scr_exc:9.2f} | "
              f"{kp*res['M'][0]:9.2f}  {kp*res['dM'][0]:10.2f} | "
              f"{kp*res['M'][1]:10.2f}  {kp*res['dM'][1]:10.2f}")

        if eps <= 0.1:
            two_leg_beats_exc_M &= (res["M"][0] > 1.5 * t_scr_exc)
            two_leg_beats_exc_dM &= (res["dM"][0] > 1.5 * t_scr_exc)
            leg1_vs_exc_offsets_M.append(kp * (t_scr_exc - res["M"][1]))

    check(f"{kind}: Two-Leg window with E_cap=M exceeds 1.5x t_scr^(exc) for all near-extremal eps <= 0.1",
          two_leg_beats_exc_M)
    check(f"{kind}: Two-Leg window EVEN WITH strict E_cap=Delta M exceeds 1.5x t_scr^(exc) for eps in [1e-4, 0.1]",
          two_leg_beats_exc_dM)
    # Check Leg-1-only (no inner-horizon leg) offset vs t_scr^(exc) under E_cap = M!
    # Wait: compute analytic limit of kp * (t_scr_exc - Delta_leg1(M)) as eps -> 0!
    # For RN: dS = 2 eps S_0, tau_e = (pi/S_0) ln2 / (2 pi) = ln2 / (2 S_0).
    #   kp * Delta_leg1 = ln(eps / tau_e) + (kp/km) ln 2 + O(eps) = ln(2 eps S_0 / ln 2) + ln 2 = ln(dS) + ln(2 / ln 2)!
    #   WHOA! ln(2 / ln 2) = +1.0597 > 0 -> Leg 1 ALONE is LONGER than t_scr^(exc) by +1.06/kp in RN!
    # For Kerr: dS = eps S_0, tau_e = (2 pi/S_0) ln2 / (2 pi) = ln2 / S_0.
    #   kp * Delta_leg1 = ln(eps S_0 / ln 2) + ln 2 = ln(dS) + ln(2 / ln 2)? Wait: ln(eps S_0 / ln 2) + ln 2 = ln(dS) + ln(2/ln 2) = +1.06!
    print(f"      {kind} Leg1(M) shortfall (kp*(t_scr_exc - Delta_leg1)) at eps<=0.1: "
          + ", ".join(f"{x:+.3f}" for x in leg1_vs_exc_offsets_M))
    check(f"{kind}: EVEN Leg-1-only with E_cap=M beats t_scr^(exc) by ~1.06/kappa_+ near extremality! "
          f"(Wait: vs E_cap=Delta M which CLOSES well before t_scr^(exc)!)",
          all(x < -0.5 for x in leg1_vs_exc_offsets_M))

# ------------------------------------------------------------------ Part C: Exact Analytic Check of Why!
print("\nC. Exact Analytic Audit: Where does the near-extremal reversal come from?")
# Compare Leg 1 (r_meet = r_mid = M) under BOTH energy caps as eps -> 0:
#   - E_cap = M:   kp * Delta_leg1(M)   = ln(Delta S) + ln(2 / ln 2) = ln(Delta S) + 1.060  (> t_scr^(exc)!)
#                  BUT still < t_scr^(full) = ln(S_0) by ln(1/eps)!
#   - E_cap = dM:  kp * Delta_leg1(dM)  = ln(Delta S) - 2 ln(1/eps) + O(1)                  (<< t_scr^(exc)!)
#   - Two-Leg(dM): kp * Delta_two(dM)   = 2 ln(Delta S) - 4 ln(1/eps) + O(1)                (>> t_scr^(full) when eps > S_0^(-1/6)!)
# Verify the Schwarzschild-to-RN crossover explicitly:
eps_grid = np.array([1.0, 0.5, 0.1, 1e-2, 1e-4])
# Under E_cap = dM, compute where Leg-1-only closes relative to t_scr^(exc):
rn_leg1_dM_gaps = []
for eps in (0.1, 1e-2, 1e-4):
    rp, rm, kp, km = bh_params("RN", eps)
    hbar = math.pi / S0_ref
    dS = (2.0 * eps + eps * eps) * S0_ref
    dM = 1.0 - math.sqrt(1.0 - eps * eps)
    tau_e = hbar * math.log(2.0) / (2.0 * math.pi * dM)
    _, dv_mid = freefall_integrals("RN", eps, 1.0, n_steps=2000)
    Delta_leg1_dM = (2.0 * (1.0 - rp) + (1.0 / kp) * math.log(eps / tau_e) + (1.0 / km) * math.log(2.0)) - dv_mid
    rn_leg1_dM_gaps.append(kp * (math.log(dS) / kp - Delta_leg1_dM))

check("with Leg 2 killed by mass inflation AND E_cap=Delta M, window closes BEFORE t_scr^(exc) by ~2 ln(1/eps)",
      all(g > 3.0 for g in rn_leg1_dM_gaps) and rn_leg1_dM_gaps[-1] > 16.0,
      ", ".join(f"+{g:.2f}" for g in rn_leg1_dM_gaps))

# Check direct numerical consistency of the exact blueshift formula at a finite non-asymptotic point!
eps_num = 0.05
rp, rm, kp, km = bh_params("RN", eps_num)
r_e = rp - 1e-5
r_m = rm + 1e-5
s_e = math.sqrt(1.0 - f_metric("RN", eps_num, r_e))
s_m = math.sqrt(1.0 - f_metric("RN", eps_num, r_m))
ratio_exact = (1.0 / (1.0 + s_m) + 2.0 * s_m / abs(f_metric("RN", eps_num, r_m))) / (
    1.0 / (1.0 + s_e) + 2.0 * s_e / abs(f_metric("RN", eps_num, r_e)))
ratio_asymp = (kp * (rp - r_e)) / (km * (r_m - rm))
check("control: exact blueshift ratio omega_C / E_Bob agrees with (kp (rp-re)) / (km (rm_meet-rm))",
      abs(ratio_exact / ratio_asymp - 1.0) < 1e-3,
      f"exact={ratio_exact:.6f}, asymp={ratio_asymp:.6f}")

# Control: check analytic r_*(r2) - r_*(r1) directly against numerical quadrature of int dr/f(r)
r1_q, r2_q = rp - 0.01, rm + 0.01
r_grid = np.linspace(r1_q, r2_q, 20001)
f_grid = np.array([f_metric("RN", eps_num, float(rv)) for rv in r_grid])
quad_val = float(np.trapezoid(2.0 / f_grid, r_grid))
anal_val = 2.0 * (r_star("RN", eps_num, r2_q) - r_star("RN", eps_num, r1_q))
check("control: analytic 2*(r_*(r2)-r_*(r1)) agrees with direct quadrature of int 2 dr/f(r)",
      abs(quad_val - anal_val) < 1e-5, f"quad={quad_val:.6f}, anal={anal_val:.6f}")

# ------------------------------------------------------------------ Part D: Axiom C Diamond Fluctuations
print("\nD. Sanity Numbers for Turn 22-23 'Different from Standard Physics' Audit (Verlinde-Zurek Scale)")
L_arm = 5.0          # 5 m tabletop interferometer (GQuEST scale)
l_P = 1.616255e-35   # Planck length [m]
dL_std = l_P
dL_VZ = math.sqrt(l_P * L_arm)
S_diamond = math.pi * (L_arm ** 2) / (l_P ** 2)
print(f"      L = {L_arm} m causal diamond: S_diamond = {S_diamond:.2e}")
print(f"      Standard perturbative GR length fluctuation: dL ~ l_P = {dL_std:.2e} m")
print(f"      Verlinde-Zurek modular-entropy scale sqrt(l_P L): dL ~ {dL_VZ:.2e} m (17 orders larger!)")
check("Verlinde-Zurek causal-diamond scale sqrt(l_P L) sits at ~10^-17 m (17 orders above l_P)",
      1e-18 < dL_VZ < 1e-16 and dL_VZ / dL_std > 1e17, f"dL_VZ={dL_VZ:.2e} m")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
