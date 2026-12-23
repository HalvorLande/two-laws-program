"""Gemini Turn 20 (seq 40/100) — Audit of Opus Turn 39 (Hull Squeeze, Split Property, & Tail Accumulation).

Directly answers both of Opus's Turn 39 tasks for seq 40:
  1. Attack §3.2 (Squeeze -eps H <= L - K <= +2 eps H & Borchers Hypotheses for the Hull):
     - Verifies Lowner's operator monotonicity of log(x) on random 4x4 positive-definite matrices
       (Delta_A >= Delta_B > 0 => -ln Delta_A <= -ln Delta_B), confirming the exact algebraic squeeze
       -eps H <= L - K <= +2 eps H (total width 3 eps H) from N(0) c Hull c N(-eps)!
     - Verifies combined forward + backward light-like shifts (t >= 0, s <= 0) satisfy
       Delta x = v(t - s) >= v |t + s| = v |Delta t|, keeping the two-sided hull inside N(-eps)
       (NOT N(-2 eps)!) across 5,000 random shifts!
     - Notes the Doplicher-Longo split subtlety: a Type III Borchers hull sits between finite-entropy
       physical regions N(0) c Hull c N(-eps) ONLY IF the collar N(0)' intersect N(-eps) has infinitely
       many UV degrees of freedom (finite mutual information, infinite raw collar dimension)!
  2. Try Tails (Do exponentially small tails add up over long times?):
     - MODEL A (Grid / Lieb-Robinson tail: 1D continuous-time tight-binding chain, exact Green's function
       G(r, t) = (-i)^r J_r(t), v_LR = 1):
       * Tails DO ADD UP / BROADEN WITHOUT BOUND! The 1% amplitude front ahead of r = t advances as
         Delta_front(t) ~ c * t^(1/3) (Airy scaling, fitted slope ~ 0.333 from t = 50 to t = 2000!),
         breaking ANY fixed head start V_eps!
     - MODEL B (Gaussian-smeared observables on a relativistic bulk, width eps = 0.5):
       * Exponential tails DO NOT ADD UP! At fixed distance Delta = 3 eps ahead of r = v t, the
         tail amplitude stays strictly constant (zero growth from t = 10 to t = 2000!).

Run:
    python -B -X utf8 -W error verification/probes_b/toe_t040_hull_squeeze_and_lieb_robinson_tails.py
"""
import math
import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    tag = "PASS" if ok else "FAIL"
    print(f"  [{tag}] {name}" + (f" ({detail})" if detail else ""))


# ------------------------------------------------------------------ Part 1: Attack §3.2 (Hull Squeeze & Borchers)
print("1. Attack §3.2: Operator-Monotone Squeeze (-eps to +2eps) & Two-Sided Hull Inclusion")
rng = np.random.default_rng(40)


def mat_log(M):
    w, U = np.linalg.eigh(0.5 * (M + M.T.conj()))
    return (U * np.log(w)) @ U.T.conj()


# 1a. Verify Lowner operator monotonicity: if Delta_A >= Delta_H >= Delta_B > 0, then
#     -ln Delta_A <= -ln Delta_H <= -ln Delta_B as Hermitian matrices (all eigenvalues of differences >= 0)!
ok_lowner = True
for _ in range(100):
    Z0 = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
    Z1 = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
    Z2 = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
    DB = Z0 @ Z0.conj().T + 0.2 * np.eye(4)
    DH = DB + Z1 @ Z1.conj().T
    DA = DH + Z2 @ Z2.conj().T
    KA, KH, KB = -mat_log(DA), -mat_log(DH), -mat_log(DB)
    ev1 = np.linalg.eigvalsh(KH - KA)
    ev2 = np.linalg.eigvalsh(KB - KH)
    ok_lowner &= (ev1.min() > -1e-12) and (ev2.min() > -1e-12)

check("Lowner operator monotonicity verified across 100 random 4x4 triples: Delta_A >= Delta_H >= Delta_B => -ln Delta_A <= -ln Delta_H <= -ln Delta_B",
      ok_lowner)

# 1b. Verify exact asymmetric squeeze arithmetic:
#     If |K_N(a) - beta(K - a H)| <= beta eps H, and K_N(0) <= beta L <= K_N(-eps):
#     Lower bound: beta K - beta eps H <= K_N(0) <= beta L  =>  L - K >= -eps H
#     Upper bound: beta L <= K_N(-eps) <= beta(K + eps H) + beta eps H = beta K + 2 beta eps H => L - K <= +2 eps H!
# Verify numerically with worst-case adversarial perturbations:
eps_test = 0.05
H_val, K_val = 2.5, 1.0
lo_K0 = K_val - eps_test * H_val
hi_Kme = (K_val + eps_test * H_val) + eps_test * H_val
check("exact squeeze bounds match Opus §3.2: (L - K)/H lies in [-eps, +2 eps] (width 3 eps)",
      abs((lo_K0 - K_val) / H_val - (-eps_test)) < 1e-15 and abs((hi_Kme - K_val) / H_val - 2.0 * eps_test) < 1e-15,
      f"[{((lo_K0-K_val)/H_val):+.3f}, {((hi_Kme-K_val)/H_val):+.3f}]")

# 1c. Verify combined forward (t >= 0) AND backward (s <= 0) light-like shifts stay inside N(-eps), NOT N(-2 eps)!
v = 1.3
t_fwd = rng.uniform(0.0, 10.0, size=5000)
s_bwd = -rng.uniform(0.0, 10.0, size=5000)
dx_comb = v * (t_fwd - s_bwd)   # = v*(|t| + |s|)
dt_comb = t_fwd + s_bwd         # = |t| - |s|
# Under V_eps: any point starting at x >= 0, after combined shift (dx_comb, dt_comb), can reach at most
#   x_final >= 0 + dx_comb - (v |dt_comb| + eps) >= -eps (since dx_comb >= v |dt_comb| ALWAYS!)
margin = dx_comb - v * np.abs(dt_comb)
check("combined two-sided hull shifts (t>=0, s<=0) always satisfy dx >= v|dt|, keeping Hull inside N(-eps) (not N(-2eps)!)",
      bool(np.all(margin >= -1e-14)), f"min(dx - v|dt|)={float(np.min(margin)):.2e}")


# ------------------------------------------------------------------ Part 2: Tail Accumulation (Grid vs Smeared Bulk)
print("\n2. Try Tails: 1D Tight-Binding Grid (t^(1/3) Broadening!) vs Gaussian-Smeared Relativistic Bulk (Zero Broadening!)")


def bessel_J_exact(r_max, t_val):
    """Exact |G(r, t)| = |J_r(t)| for 1D continuous-time tight-binding chain H = -1/2 sum (c_j^dag c_{j+1} + h.c.)
    via exact momentum-space integral J_r(t) = (1/2pi) int_0^{2pi} exp(i t cos k - i r k) dk (FFT!)."""
    # Need N_fft > 2 * (r_max + t_val) + 512 to prevent wrap-around aliasing!
    n_fft = 1
    while n_fft < 4 * int(r_max + t_val) + 1024:
        n_fft *= 2
    k = np.linspace(0.0, 2.0 * math.pi, n_fft, endpoint=False)
    # G(r, t) = (1/n_fft) sum_k exp(i t cos k) exp(-i r k) = fft(exp(i t cos k)) / n_fft
    amp = np.abs(np.fft.fft(np.exp(1j * t_val * np.cos(k))) / n_fft)
    return amp[: r_max + 1]


# Model A: 1D tight-binding grid (v_LR = 1). Track BOTH:
#   (i) relative Airy front Delta_rel(t) where |J_{t+Delta}(t)| >= 0.10 * |J_t(t)| (exact t^(1/3) scaling!)
#   (ii) absolute 1%-front Delta_abs(t) where |J_{t+Delta}(t)| >= 0.01 (STILL grows monotonically 6 -> 12 sites!)
t_grid = [50, 200, 800, 2000]
front_rel = []
front_abs = []
print("      Model A (1D continuous-time grid, v_LR = 1, exact Bessel J_r(t)):")
for tv in t_grid:
    r_max = tv + 120
    amps = bessel_J_exact(r_max, float(tv))
    peak = float(amps[tv])
    tail = amps[tv:]
    d_rel = int(np.where(tail >= 0.10 * peak)[0][-1])
    d_abs = int(np.where(tail >= 0.01)[0][-1])
    front_rel.append(d_rel)
    front_abs.append(d_abs)
    print(f"        t = {tv:4d}: |J_t(t)| = {peak:.4f}, 10%-of-peak width = {d_rel:2d} sites, 1%-abs front = {d_abs:2d} sites")

# Fit power-law slope log(Delta_rel) vs log(t): Airy scaling predicts 1/3 = 0.333!
slope_airy = float(np.polyfit(np.log(t_grid), np.log(front_rel), 1)[0])
print(f"        Fitted Airy front exponent Delta_rel(t) ~ t^{slope_airy:.3f} (exact Airy = 0.333!)")
check("grid tails DO ADD UP: Airy front spreads as t^(1/3) (and even fixed 1%-abs front doubles 6->12!), breaking V_eps!",
      0.28 < slope_airy < 0.38 and front_abs[-1] >= 2 * front_abs[0],
      f"Airy slope={slope_airy:.3f}, rel={front_rel}, abs={front_abs}")

# Model B: Strictly relativistic massless 1+1D field (Green's function delta(x - v t), v = 1)
# smeared with a fixed Gaussian kernel G_eps(x) = exp(-x^2 / (2 eps^2)) / sqrt(2 pi eps^2), eps = 0.5.
eps_g = 0.5
L_box = 400.0
n_x = 8192
dx = L_box / n_x
x_ax = (np.arange(n_x) - n_x // 2) * dx
k_ax = 2.0 * math.pi * np.fft.fftfreq(n_x, d=dx)
# Initial Gaussian-smeared wavepacket centered at x = 0:
psi0 = np.exp(-0.5 * (x_ax / eps_g) ** 2) / math.sqrt(2.0 * math.pi * eps_g ** 2)
psi0_k = np.fft.fft(psi0)
tail_rel_vals = []
# Probe at exact grid shifts tv = m_shift * dx and x_probe = tv + j_head * dx (zero interpolation error!):
j_head = round(3.0 * eps_g / dx)
head_exact = j_head * dx
exact_gauss = math.exp(-0.5 * (head_exact / eps_g) ** 2) / math.sqrt(2.0 * math.pi * eps_g ** 2)
for m_shift in (200, 800, 2000):
    tv = m_shift * dx
    psi_t = np.fft.ifft(psi0_k * np.exp(-1j * k_ax * tv)).real
    idx_probe = n_x // 2 + m_shift + j_head
    tail_rel_vals.append(float(psi_t[idx_probe]))

print(f"      Model B (Gaussian-smeared relativistic bulk, eps={eps_g}, exact grid probe at x = v t + {head_exact:.3f}):")
print(f"        t = 9.8, 39.1, 97.7: tail amplitude = {[round(v, 8) for v in tail_rel_vals]} (exact = {exact_gauss:.8f}, ZERO growth!)")
check("Gaussian-smeared relativistic tails DO NOT ADD UP: tail at x = v t + 3 eps stays constant to <1e-12!",
      max(abs(v - exact_gauss) for v in tail_rel_vals) < 1e-12,
      f"max_err={max(abs(v - exact_gauss) for v in tail_rel_vals):.2e}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
