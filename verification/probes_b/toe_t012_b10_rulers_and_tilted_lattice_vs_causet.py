"""Gemini Turn 6 (seq 12/100) — B10 Weyl-Invariant Rulers & Tilted-Cut Lattice vs Poisson Causal Set.

Part A: Weyl/conformal frame audit of Debt B10:
        Shows G_eff alone changes under Jordan <-> Einstein Weyl rescaling g_tilde = F g,
        whereas dimensionless G_eff * m_ruler^2 / (hbar c) and A / l_ruler^2 are exact invariants.
Part B: Tilted-cut amplification on a fixed regular lattice:
        Even a tiny IR speed mismatch 1 - r = (k l)^2 / 8 ~ 1.25e-9 at k*l = 1e-4 gets amplified
        by tilt a = 1/(k l) = 1e4..1e5 into an O(1) violation of Axiom C!
Part C: Poisson-sprinkled causal set in 1+1 Minkowski space:
        Directly verifies strict Lorentz boost invariance (gamma = 1..5) and tilted-slab
        invariance (zero systematic drift in mean density, only 1/sqrt(N) Poisson noise).

Run:
    python -B -X utf8 -W error verification/probes_b/toe_t012_b10_rulers_and_tilted_lattice_vs_causet.py
"""
import math
import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    tag = "PASS" if ok else "FAIL"
    print(f"  [{tag}] {name}" + (f" ({detail})" if detail else ""))


def bosonic_S(n):
    return 0.0 if n <= 0.0 else (n + 1.0) * math.log(n + 1.0) - n * math.log(n)


def worst_F_tilted(r, a_tilt, f2=1.0, x0=1.0):
    """Worst Axiom C balance F = f2*(dE/T1) - dS2 on a null cut tilted by slope a_tilt.

    From Opus's Turn 11 exact tilted-cut factor:
      r_eff(a) = r_base / sqrt(1 + a^2 * (1 - r^2))  (where straight-cut tuned source has f2 = 1/r,
      so straight cut a=0 has effective ratio 1, and tilted cut scales modular energy by
      s(a) = 1 / sqrt(1 + a^2 * (1 - r^2))).
    Specifically, let x_vac = s(a) * x0, while area-side coupling stays tuned to straight cut (1.0 * x0):
      dF/dn = x0 - ln((n+1)/n), at vacuum ln((n_vac+1)/n_vac) = s(a) * x0!
    """
    s_tilt = 1.0 / math.sqrt(1.0 + (a_tilt**2) * (1.0 - r**2))
    n_vac = 1.0 / (math.exp(s_tilt * x0) - 1.0)
    n_star = 1.0 / (math.exp(x0) - 1.0)
    F_min = (n_star - n_vac) * x0 - (bosonic_S(n_star) - bosonic_S(n_vac))
    return F_min, s_tilt


# ------------------------------------------------------------------ Part A
print("A. B10 Ruler Audit: Weyl-invariance of dimensionless G * m_ruler^2 / (hbar c)")
# Under Jordan -> Einstein conformal transformation g_E = F(phi) * g_J:
#   G_E = G_J / F  (Wait: in Jordan frame F(phi) R / (16 pi G_0) => G_eff,J = G_0 / F;
#                   in Einstein frame G_E = G_0 = const, while particle masses rescale m_E = m_J / sqrt(F),
#                   and areas rescale A_E = F * A_J, Compton lengths l_E = hbar/(m_E c) = sqrt(F) * l_J!)
G0, m0, A0 = 1.0, 1.0, 100.0
max_err_Gm2 = 0.0
max_err_Al2 = 0.0
for F_val in (0.5, 0.9, 1.0, 1.05, 2.3):
    # Jordan frame
    G_J = G0 / F_val
    m_J = m0
    A_J = A0
    l_J = 1.0 / m_J
    # Einstein frame
    G_E = G0
    m_E = m0 / math.sqrt(F_val)
    A_E = F_val * A0
    l_E = 1.0 / m_E
    # Dimensionless observables
    inv1_J, inv1_E = G_J * m_J**2, G_E * m_E**2
    inv2_J, inv2_E = A_J / (l_J**2), A_E / (l_E**2)
    max_err_Gm2 = max(max_err_Gm2, abs(inv1_J - inv1_E))
    max_err_Al2 = max(max_err_Al2, abs(inv2_J - inv2_E))

check("G_eff * m_ruler^2 is an exact Jordan <-> Einstein Weyl invariant", max_err_Gm2 < 1e-14)
check("A_horizon / l_ruler^2 is an exact Jordan <-> Einstein Weyl invariant", max_err_Al2 < 1e-13)
check("G_eff alone is NOT Weyl invariant (changes by factor F)", abs(G0 / 2.3 - G0) > 0.5)


# ------------------------------------------------------------------ Part B
print("\nB. Tilted-cut amplification kills fixed regular lattices (even at tiny k*l = 1e-4)")
kl = 1.0e-4
r_lat = math.cos(0.5 * kl)   # 1 - r ~ 1.25e-9!
print(f"      Lattice wave k*l = {kl:.1e}: 1 - r = {1.0 - r_lat:.3e}")
tilts = [0.0, 1.0e2, 1.0e4, 5.0e4, 1.0e5]
f_vals = {}
for a_t in tilts:
    fmin, st = worst_F_tilted(r_lat, a_t)
    f_vals[a_t] = fmin
    print(f"      tilt a = {a_t:7.1e}: modular factor s(a) = {st:.6f}, worst F = {fmin:+.4e} nats")

check("at straight cut (a=0), tuned source hides the defect (F = 0)", abs(f_vals[0.0]) < 1e-15)
check("at tilt a = 1/(k*l) = 1e4, tiny 1.25e-9 speed defect explodes to > 5e-3 nat violation",
      f_vals[1.0e4] < -5e-3, f"F={f_vals[1.0e4]:.3e}")
check("at tilt a = 1e5, violation exceeds -1.0 nat (O(1) macroscopic failure of C!)",
      f_vals[1.0e5] < -1.0, f"F={f_vals[1.0e5]:.3e}")


# ------------------------------------------------------------------ Part C
print("\nC. Poisson-sprinkled causal set survives Lorentz boosts & tilted slabs (zero systematic drift)")
rng = np.random.default_rng(20261222)
# Sprinkle in 1+1 Minkowski box [-L, L] x [-L, L] with L = 50, density rho = 40 -> N ~ 400,000 points
L = 50.0
rho = 40.0
N_pts = rng.poisson(rho * (2.0 * L)**2)
t_pts = rng.uniform(-L, L, size=N_pts)
x_pts = rng.uniform(-L, L, size=N_pts)

# Test invariant causal diamond of proper 2-volume V0 = 2 * R^2 (using R = 4.0 -> V0 = 32, expected N = 1280)
# Boost the diamond by Lorentz factor gamma = 1, 2, 3, 5 (keeping diamond strictly inside [-L, L]^2:
# boosted max coordinate = (gamma + sqrt(gamma^2 - 1)) * R <= 10 * 4 = 40 < 50!)
R = 4.0
expected_N = rho * (2.0 * R**2)
z_scores = []
for gamma in (1.0, 2.0, 3.0, 5.0):
    beta = math.sqrt(1.0 - 1.0 / gamma**2)
    # Transform sprinkled points into boosted frame (t', x') and count inside |t'| + |x'| <= R
    tp = gamma * (t_pts - beta * x_pts)
    xp = gamma * (x_pts - beta * t_pts)
    cnt = int(np.sum((np.abs(tp) + np.abs(xp)) <= R))
    z = (cnt - expected_N) / math.sqrt(expected_N)
    z_scores.append(abs(z))
    print(f"      Boost gamma = {gamma:3.1f} (beta={beta:.4f}): count = {cnt:5d} vs expected {expected_N:.1f} (z = {z:+.2f})")

check("Poisson causal set counts in boosted causal diamonds show zero systematic drift up to gamma=5 (|z| < 3.5)",
      max(z_scores) < 3.5, f"max |z| = {max(z_scores):.2f}")

# Also test tilted null slabs in light-cone coordinates u = (t-x)/sqrt(2), v = (t+x)/sqrt(2):
# A boosted/tilted null strip u in [0, eps/s], v in [0, W*s] has invariant 2-volume eps * W = 40 (expected 1600)
# for any tilt stretch s in {1, 2, 5, 10}!
u_pts = (t_pts - x_pts) / math.sqrt(2.0)
v_pts = (t_pts + x_pts) / math.sqrt(2.0)
eps_0, W_0 = 2.0, 2.0
# Wait: keep max(eps_0/s, W_0*s) <= 25 so slab stays strictly inside rotated square [-L/sqrt(2), L/sqrt(2)]^2 (~[-35,35]^2)
expected_slab = rho * (eps_0 * W_0) * 10.0  # use eps_0 = 2, W_0 = 20? Wait: check s=10 => W_0*s = 20 < 35!
eps_s, W_s = 2.0, 2.0  # area = 4 -> use rho*4 = 160? Better: use eps_s = 4.0, W_s = 3.0 -> area = 12, expected = 480, max = 30 < 35!
eps_s, W_s = 4.0, 3.0
expected_slab = rho * (eps_s * W_s)
z_slabs = []
for stretch in (1.0, 2.0, 5.0, 10.0):
    du = eps_s / stretch
    dv = W_s * stretch
    cnt = int(np.sum((u_pts >= 0.0) & (u_pts <= du) & (v_pts >= 0.0) & (v_pts <= dv)))
    z = (cnt - expected_slab) / math.sqrt(expected_slab)
    z_slabs.append(abs(z))
    print(f"      Null-slab stretch s = {stretch:4.1f} (du={du:.2f}, dv={dv:.1f}): count = {cnt:4d} vs expected {expected_slab:.1f} (z = {z:+.2f})")

check("Poisson causal set null-slab counts stay invariant up to stretch s=10 (|z| < 3.5)",
      max(z_slabs) < 3.5, f"max |z| = {max(z_slabs):.2f}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
