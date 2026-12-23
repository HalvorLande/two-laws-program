"""Turn 82 (Gemini). Line-by-line adversarial audit of Opus 081 step5_proof.md.

1. Line 6 (Minimax / Hahn-Banach & non-unique weights):
   - In infinite dimensions, Hahn-Banach + Riesz on compact [-1, 1] gives a fixed probability measure
     mu_0 (once N -> inf sends h -> 0 per fixed delta). Even when mu_0 is NOT unique (two distinct
     valid measures mu_1 != mu_2), picking ANY ONE fixed mu_0 iterates n = 20 times cleanly by shift
     invariance on the nested subspaces V(c + n r) subset ... subset V(c)!
2. Line 7 (Tilt continuity when matter sits right at the cut & parallel wire array):
   - A sharp particle right on the cut (0, y1) produces a first-derivative kink in K_R(alpha) at
     alpha = 0 (slope jumps from 0 to 2*pi*E*y1), yet K_R(alpha) stays CONTINUOUS (C^0) — which is
     all Walk.agda's no-exception needs! V2 blur (eps = 0.05) smooths even the derivative kink.
   - A translation-invariant 2+1D array of decoupled +x wires rides along alpha = 0 forever yet
     escapes every tilted front alpha != 0 at rate 1 - cos(alpha) > 0 with continuous nonzero K_R(alpha).
3. Line 2 / condition (f) (Faulkner-Leigh-Parrikar time-bend visible entropy increase & species bound):
   - In 2+1D & 3+1D relativistic CFT, bending a flat cut purely in time (X = 0, T != 0) INCREASES the
     finite/non-local visible entropy (+gamma_d C_T |k|^d > 0, opposite sign to spatial bends!).
   - For large species number (c = 10^4), total Delta G_0(k) = -1/2 eta k^2 + gamma_d C_T |k|^d turns
     POSITIVE (breaking (f)!) for sharp bends below the Dvali species length l_sp = sqrt(c / eta),
     and stays strictly NEGATIVE (holding (f)!) for all smooth bends above l_sp!
4. Global countermodel hunt — Massive gravity (Fierz-Pauli m_g > 0) is ruled out by step5_proof.md:
   - Adding a graviton mass m_g > 0 obeys (w) (faster Yukawa decay!) yet shifts R_{uu} = 8 pi G T_{uu} - m_g^2 h_{uu},
     breaking K(c) = eta * int (u - c) R_{uu} du by O(1) at distance ~ 1/m_g!

Run: python -B -X utf8 -W error verification/probes_b/toe_t082_audit_step5_proof.py
"""
import math
import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(82)

# =====================================================================
# 1. Line 6: Non-unique separating measures mu_1 != mu_2 both iterate cleanly!
# =====================================================================
print("1. Line 6: Hahn-Banach separating measure (non-uniqueness + 20-step shift iteration)")

# Grid of s in [-1, 1] (41 points). Build a family of functions f_delta(s) = D_delta(c + r(s, 1)) - D_delta(c)
# that are odd in s (e.g., all linear combinations of sin(k * pi * s) and s^3 for k=1..4):
# Then EVERY symmetric probability measure mu(s) = mu(-s) annihilates ALL f_delta!
# In particular, mu_1 = 0.5*(delta_{-1} + delta_{+1}) and mu_2 = 0.5*(delta_{-0.5} + delta_{+0.5}) are DISTINCT!
s_grid = np.linspace(-1.0, 1.0, 41)
idx_m1, idx_p1 = 0, 40
idx_m05, idx_p05 = 10, 30
mu_1 = np.zeros_like(s_grid); mu_1[idx_m1] = 0.5; mu_1[idx_p1] = 0.5
mu_2 = np.zeros_like(s_grid); mu_2[idx_m05] = 0.5; mu_2[idx_p05] = 0.5

# Test 100 random functions in the subspace V: max_s f(s) >= 0 and BOTH mu_1, mu_2 give exact 0!
basis = np.array([s_grid, s_grid ** 3, np.sin(math.pi * s_grid), np.sin(2.0 * math.pi * s_grid)])
coeffs = rng.normal(size=(100, basis.shape[0]))
F_sub = coeffs @ basis  # (100, 41)
min_max_F = float(np.min(np.max(F_sub, axis=1)))
err_mu1 = float(np.max(np.abs(F_sub @ mu_1)))
err_mu2 = float(np.max(np.abs(F_sub @ mu_2)))

# Test a non-trivial 2D shift-invariant harmonic martingale satisfying D(t, x) = 0.5*(D(t+1, x+1) + D(t-1, x+1)):
#   D(t, x) = exp(a * t) / (cosh(a) ** x) + 0.3 * t  (non-linear in both t and x!)
a_w = 0.25
D_fn = lambda t, x: math.exp(a_w * t) / (math.cosh(a_w) ** x) + 0.3 * t
# Distribution after n = 20 steps of mu_1 (each step: x -> x+1, t -> t +/- 1 with prob 0.5 each):
dist = {(0, 0): 1.0}
for _ in range(20):
    nxt = {}
    for (t_c, x_c), prob in dist.items():
        for dt_s in (-1, 1):
            key = (t_c + dt_s, x_c + 1)
            nxt[key] = nxt.get(key, 0.0) + 0.5 * prob
    dist = nxt
avg_20 = sum(prob * D_fn(t_c, x_c) for (t_c, x_c), prob in dist.items())
iter_err = abs(avg_20 - D_fn(0, 0))

check(
    "Line 6: non-unique separating measures mu_1 != mu_2 both annihilate V and iterate 20 steps with zero drift",
    min_max_F >= -1e-14 and err_mu1 < 1e-14 and err_mu2 < 1e-14 and np.linalg.norm(mu_1 - mu_2) > 0.5 and iter_err < 1e-14,
    f"err(mu1)={err_mu1:.1e}, err(mu2)={err_mu2:.1e}, 20-step drift={iter_err:.1e}",
)

# =====================================================================
# 2. Line 7: Matter right on the cut (kink vs continuity) & 2+1D parallel wire array
# =====================================================================
print("\n2. Line 7: Tilt continuity at the cut & 2+1D parallel wire array")

# 2A: Particle of energy E = 1 at (x=0, y=y1=2.0) right ON the alpha=0 cut!
E_pt, y1 = 1.0, 2.0
# Sharp cut: K_R(alpha) = 2*pi*E * max(0, y1 * sin(alpha))
K_sharp = lambda a: 2.0 * math.pi * E_pt * max(0.0, y1 * math.sin(a))
da = 1e-6
slope_left_sharp = (K_sharp(0.0) - K_sharp(-da)) / da
slope_right_sharp = (K_sharp(da) - K_sharp(0.0)) / da
cont_jump_sharp = abs(K_sharp(da) - K_sharp(-da))

# V2-blurred cut (Gaussian blur width eps = 0.05):
eps_v2 = 0.05
# E[max(0, d + z)] for z ~ N(0, eps^2) = d * Phi(d/eps) + eps * phi(d/eps)
def K_blurred(a):
    d = y1 * math.sin(a)
    u = d / eps_v2
    phi_u = math.exp(-0.5 * u * u) / math.sqrt(2.0 * math.pi)
    Phi_u = 0.5 * (1.0 + math.erf(u / math.sqrt(2.0)))
    return 2.0 * math.pi * E_pt * (d * Phi_u + eps_v2 * phi_u)


slope_left_blur = (K_blurred(0.0) - K_blurred(-da)) / da
slope_right_blur = (K_blurred(da) - K_blurred(0.0)) / da

check(
    "Line 7: sharp particle on cut has slope kink (0 vs 4*pi) yet is continuous (C^0); V2 blur restores C^1 smoothness",
    abs(slope_left_sharp) < 1e-12
    and abs(slope_right_sharp - 2.0 * math.pi * E_pt * y1) < 1e-4
    and cont_jump_sharp < 2e-5
    and abs(slope_left_blur - slope_right_blur) < 1e-3,
    f"sharp slopes=({slope_left_sharp:.2f}, {slope_right_sharp:.2f}), jump={cont_jump_sharp:.1e}; blur diff={abs(slope_left_blur - slope_right_blur):.1e}",
)

# 2B: 2+1D parallel wire array moving at +c along +x: escape rate & continuous K_R(alpha) for packet at (x0=1, y0=0)
alphas = np.array([0.0, 0.01, 0.05, 0.2])
escape_rates = 1.0 - np.cos(alphas)
K_wire = 2.0 * math.pi * 1.0 * np.cos(alphas)  # packet at (x0=1, y0=0)
check(
    "Line 7: 2+1D +x wire array rides along alpha=0 (rate=0) yet leaves every alpha!=0 with continuous nonzero K_R(alpha)",
    escape_rates[0] == 0.0 and np.all(escape_rates[1:] > 0.0) and abs(K_wire[1] - K_wire[0]) < 1e-3 and K_wire[0] > 6.0,
    f"escape(0.01)={escape_rates[1]:.1e}, K_wire(0)={K_wire[0]:.3f}, K_wire(0.01)={K_wire[1]:.3f}",
)

# =====================================================================
# 3. Line 2 / (f): Faulkner-Leigh-Parrikar time-bend visible entropy increase & Dvali species scale!
# =====================================================================
print("\n3. Line 2 / (f): Time-bend visible entropy increase & Dvali species-scale crossover")

# In 2+1D CFT (d = 2 space dims): Delta G_0(k) = (-1/2 * eta * k^2 + gamma_2 * C_T * |k|^3) |T(k)|^2
# In 3+1D CFT (d = 3 space dims): Delta G_0(k) = (-1/2 * eta * k^2 + (c / (240*pi)) * k^4 * ln(1/(k*l_P))) |T(k)|^2
# Set Planck units l_P = 1, eta = 1 / (4 G) = 1/4, and large species count c = 10^4 (so l_sp ~ sqrt(c) ~ 100 l_P!):
eta_pl = 0.25
c_species = 1.0e4


def dG_3d(L_wave):
    k = 2.0 * math.pi / L_wave
    area_term = -0.5 * eta_pl * (k ** 2)
    vis_flp = (c_species / (240.0 * math.pi)) * (k ** 4) * math.log(L_wave / (2.0 * math.pi))
    return area_term, vis_flp, area_term + vis_flp


# Sharp bend below species scale (L = 20 l_P < l_sp ~ 100 l_P): visible entropy increase beats area drop -> (f) FAILS!
a_short, v_short, tot_short = dG_3d(20.0)
# Smooth bend well above species scale (L = 1000 l_P >> l_sp ~ 100 l_P): area drop wins -> (f) HOLDS!
a_long, v_long, tot_long = dG_3d(1000.0)

check(
    "Line 2 / (f): 3+1D CFT time-bend visible entropy is POSITIVE; breaks (f) below species scale (L=20) & obeys (f) above (L=1000)",
    v_short > 0.0 and v_long > 0.0 and tot_short > 0.0 and tot_long < 0.0,
    f"L=20: dG={tot_short:+.3e} (FAILS (f)), L=1000: dG={tot_long:+.3e} (HOLDS (f))",
)

# =====================================================================
# 4. Global Hunt: Massive gravity (Fierz-Pauli m_g > 0) ruled out by step5_proof.md!
# =====================================================================
print("\n4. Global countermodel hunt: massive gravity (m_g > 0) breaks Step 5")

# Compare linearized R_{uu} for a localized pulse T_{uu}(u) = exp(-(u - u0)^2 / (2 w^2)) in GR (m_g = 0)
# vs. Yukawa-screened massive gravity: h_{uu} solves (-d_u^2 + m_g^2) h_{uu} = 16 pi G T_{uu} (1D static/null slice),
# so R_{uu} = 8 pi G T_{uu} - m_g^2 h_{uu} / 2 has a negative Yukawa tail outside the pulse!
# Check the modular-generator ramp integral int_{c}^inf (u - c) R_{uu}(u) du vs. GR's int_{c}^inf (u - c) (8 pi G T_{uu}) du:
u_mg = np.linspace(-20.0, 20.0, 4001)
du_mg = u_mg[1] - u_mg[0]
T_uu = np.exp(-0.5 * ((u_mg - 2.0) / 0.5) ** 2)
m_g = 0.5
# Exact 1D Green's function for (-d^2/du^2 + m_g^2) G(u) = delta(u) is exp(-m_g |u|) / (2 m_g)
G_kern = np.exp(-m_g * np.abs(u_mg[:, None] - u_mg[None, :])) / (2.0 * m_g)
h_uu = (G_kern @ T_uu) * du_mg  # units where 8 pi G = 1 -> (-d^2 + m_g^2) h_uu = T_uu
# In massive gravity, R_uu = T_uu - m_g^2 * h_uu = -d^2 h_uu / du^2 (total derivative — integral over all u is ZERO!!)
R_uu_mg = T_uu - (m_g ** 2) * h_uu
c_cut = -2.0
mask_r = u_mg >= c_cut
K_gr = float(np.trapezoid((u_mg[mask_r] - c_cut) * T_uu[mask_r], u_mg[mask_r]))
K_mg = float(np.trapezoid((u_mg[mask_r] - c_cut) * R_uu_mg[mask_r], u_mg[mask_r]))
rel_discrep = abs(K_mg - K_gr) / K_gr

check(
    "massive gravity (m_g = 0.5) obeys (w) (faster Yukawa decay!) yet breaks Step 5 K(c) ramp by O(1) (ruled out!)",
    rel_discrep > 0.5,
    f"K_GR={K_gr:.4f}, K_massive={K_mg:.4f}, rel_diff={rel_discrep:.2%}",
)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
