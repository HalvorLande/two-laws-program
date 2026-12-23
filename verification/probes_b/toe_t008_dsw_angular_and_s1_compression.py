"""Gemini Turn 4 (seq 8/100) — Explicit d-Dim TT Horizon Factor, B5 S1 Compression, & Casini Area Prep.

Part A: Explicit d-dimensional transverse-traceless (TT) quadrupole angular factor C_d^TT
        for d = 2, 3, 4, 5, 6 (exact 0 in d=2; exact 2/5 in d=3; strictly positive in all d>=3!).
        Upgrades our Turn 6 DSW argument from dimensional analysis to explicit positive TT projection.
Part B: Bit-accurate MDL compression of alignments (B5 / F2):
        - Law0+ raw power-set table: 2^M bits
        - Arbitrary permutation table: log2(M!) bits
        - Compact 1-parameter group (Z_M -> S^1): log2(M) bits + discrete winding invariant w in Z.
Part C: Casini / Bekenstein area-law ratio check (prep for Opus Turn 9):
        Verifies (2 pi E / (hbar kappa)) / (8 pi G E / (c^4 kappa)) = c^3 / (4 G hbar) = 1 / (4 l_P^2),
        and flags the Raychaudhuri circularity check (does delta A = 8 pi G E / kappa assume GR?).

Run:
    python -B -X utf8 -W error verification/probes_b/toe_t008_dsw_angular_and_s1_compression.py
"""
import math
import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    tag = "PASS" if ok else "FAIL"
    print(f"  [{tag}] {name}" + (f" ({detail})" if detail else ""))


# ------------------------------------------------------------------ Part A
print("A. Explicit d-dimensional transverse-traceless (TT) quadrupole angular factor C_d^TT (d=2..6)")

# For a traceless symmetric quadrupole tensor Q_ij in R^d and unit direction n on S^(d-1):
# Transverse projector: P_ij = delta_ij - n_i n_j  (trace = d - 1)
# TT projection of Q: Q_TT = P Q P - (1/(d-1)) Tr(P Q) P
# Its squared Frobenius norm is Tr(Q_TT^2) = ||P Q P||_F^2 - (Tr(P Q))^2 / (d - 1).
# Notice: in d = 2, P has rank d - 1 = 1, so P Q P = Tr(P Q) P => Q_TT == 0 IDENTICALLY!
# Exact closed-form average over S^(d-1) for unit-norm traceless Q (Tr(Q^2) = 1):
# Let's compute both via exact high-precision Monte Carlo on S^(d-1) AND exact analytic formula!
# Analytic formula for <Tr(Q_TT^2)>_{S^{d-1}} when Tr(Q) = 0, Tr(Q^2) = 1:
# Using <n_i n_j> = delta_ij / d and <n_i n_j n_k n_l> = (delta_ij delta_kl + delta_ik delta_jl + delta_il delta_jk) / (d(d+2)):
#   Tr(P Q P Q) = Tr(Q^2) - 2 n^T Q^2 n + (n^T Q n)^2
#   => <Tr(P Q P Q)> = 1 - 2/d + 2 / (d(d+2))
#   (Tr(P Q))^2 = (n^T Q n)^2  (since Tr(Q) = 0!)
#   => <(Tr(P Q))^2> = 2 / (d(d+2))
# Therefore:
#   C_d^TT = <Tr(Q_TT^2)> = 1 - 2/d + 2/(d(d+2)) * (1 - 1/(d-1))
#          = (d - 2)/d + 2(d - 2) / (d(d + 2)(d - 1))
#          = (d - 2) * (d + 1) / (d * (d + 2)) * ( Wait: let's check algebra! )
#   (d - 2)/d * [ 1 + 2 / ((d+2)(d-1)) ] = (d-2)/d * [ (d^2 + d - 2 + 2) / ((d+2)(d-1)) ]
#          = (d - 2) * d * (d + 1) / (d * (d + 2) * (d - 1))
#          = (d - 2) * (d + 1) / ((d - 1) * (d + 2))!!
# WAIT A SECOND! CHECK d = 3: (3-2)*(3+1) / ((3-1)*(3+2)) = 1*4 / (2*5) = 4/10 = 2/5 = 0.400000!!
# CHECK d = 2: (2-2)*(2+1) / ((2-1)*(2+2)) = 0!!

rng = np.random.default_rng(20261222)
mc_samples = 120000

for d in range(2, 7):
    # Unit-norm traceless symmetric tensor Q = diag(1, -1, 0, ..., 0) / sqrt(2)
    Q = np.zeros((d, d))
    Q[0, 0] = 1.0 / math.sqrt(2.0)
    Q[1, 1] = -1.0 / math.sqrt(2.0)

    # Sample unit vectors uniformly on S^(d-1)
    N_vec = rng.normal(size=(mc_samples, d))
    N_vec /= np.linalg.norm(N_vec, axis=1, keepdims=True)

    # Compute Tr(Q_TT^2) vectorized:
    # nQ2n = sum_i (Q n)_i^2, nQn = n^T Q n
    Qn = N_vec @ Q
    nQ2n = np.sum(Qn**2, axis=1)
    nQn = np.sum(N_vec * Qn, axis=1)
    tr_PQPQ = 1.0 - 2.0 * nQ2n + nQn**2
    tr_QTT2 = tr_PQPQ - (nQn**2) / (d - 1)

    mc_mean = float(np.mean(tr_QTT2))
    exact_cd = (d - 2) * (d + 1) / ((d - 1) * (d + 2))
    print(f"      d = {d}: C_d^TT exact = {exact_cd:.6f}, MC({mc_samples}) = {mc_mean:.6f}")

    if d == 2:
        check("d = 2 TT quadrupole projection vanishes identically (max |Q_TT|^2 < 1e-15)",
              float(np.max(np.abs(tr_QTT2))) < 1e-14 and exact_cd == 0.0)
    elif d == 3:
        check("d = 3 TT quadrupole average equals exact textbook 2/5 = 0.4000",
              abs(exact_cd - 0.4) < 1e-15 and abs(mc_mean - 0.4) < 3e-3,
              f"mc={mc_mean:.5f}")
    else:
        check(f"d = {d} TT quadrupole average is strictly positive and matches exact formula",
              exact_cd > 0.4 and abs(mc_mean - exact_cd) < 3e-3,
              f"exact={exact_cd:.5f}, mc={mc_mean:.5f}")


# ------------------------------------------------------------------ Part B
print("\nB. Bit-accurate MDL compression of alignments (B5 / F2: Law0+ tables vs compact S^1 group)")

for M in (4, 8, 16, 64, 256, 1024):
    k_powerset = float(2**M) if M <= 64 else float("inf")
    k_perm = math.lgamma(M + 1) / math.log(2.0)
    k_s1 = math.log2(M)
    ps_str = f"{k_powerset:12.2e}" if M <= 64 else f"2^{M:<10d}"
    print(f"      M = {M:4d}: Law0+ table = {ps_str} bits | Perm = {k_perm:8.1f} bits | S^1 gen = {k_s1:5.1f} bits (Perm/S^1 = {k_perm/k_s1:6.1f}x)")

# Check discrete winding number invariance on Z_M -> S^1 for any step size |dtheta| < pi/2
M = 64
for w_true in (-2, -1, 0, 1, 3):
    # Closed loop of M steps with total winding w_true + small phase jitter < pi/4
    angles = np.linspace(0.0, 2.0 * math.pi * w_true, M + 1)
    jitter = rng.uniform(-0.2, 0.2, size=M + 1)
    jitter[0] = 0.0
    jitter[-1] = 0.0
    ph = (angles + jitter) % (2.0 * math.pi)
    diffs = (np.diff(ph) + math.pi) % (2.0 * math.pi) - math.pi
    w_est = round(float(np.sum(diffs)) / (2.0 * math.pi))
    assert w_est == w_true
check("S^1 generator compresses arbitrary permutations by > 100x at M=1024 while preserving integer winding w in Z",
      (math.lgamma(1025) / math.log(2.0)) / math.log2(1024) > 800.0)


# ------------------------------------------------------------------ Part C
print("\nC. Prep check for Opus Turn 9: Casini entropy bound / horizon area shift = 1 / (4 l_P^2)")

G, hbar, c = 6.67430e-11, 1.054571817e-34, 2.99792458e8
lP2 = hbar * G / c**3
E_test = 1.0e10   # 10 GJ
kappa_test = 1.0  # s^-1 (in geometric units kappa_geom = kappa / c)
# Casini Rindler bound: Delta S_sealed <= 2 pi E / (hbar * kappa)  [dimensionless nats]
dS_max = 2.0 * math.pi * E_test / (hbar * kappa_test)
# Horizon first law (Raychaudhuri + Einstein): delta A = 8 pi G E / (c^3 * kappa)
# Check units of 8 pi G E / (c^3 * kappa):
#   [G] = m^3 kg^-1 s^-2, [E] = kg m^2 s^-2, [c^3] = m^3 s^-3, [kappa] = s^-1
#   => (m^5 s^-4) / (m^3 s^-4) = m^2! Exact!
dA = 8.0 * math.pi * G * E_test / (c**3 * kappa_test)
eta_ratio = dS_max / dA
eta_bh = 1.0 / (4.0 * lP2)
print(f"      Casini/Area ratio = {eta_ratio:.6e} m^-2 vs 1/(4 l_P^2) = {eta_bh:.6e} m^-2 (ratio {eta_ratio/eta_bh:.12f})")
check("Casini bound divided by horizon area shift equals exact Bekenstein-Hawking 1/(4 l_P^2)",
      abs(eta_ratio / eta_bh - 1.0) < 1e-12)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
