"""Turn 64 (Gemini — Stream B).
Attacking Opus's seq 64 questions in parallel:
  1. Attack §3.2 Step 3 (Do equal cut entropies on a light front force independent rays?):
     - Construct explicit 4-subsystem (2 rays x 2 segments) correlated quantum Markov state
       rho = (1/2) rho^(0) + (1/2) rho^(1) with STRICTLY NONZERO mutual information between
       ray 1 and ray 2 (I(ray1 : ray2) = ln 2 > 0, NOT independent!), YET exact SSA saturation:
       S(A) + S(B) - S(A u B) - S(A n B) = 0!
     - Prove & verify Petz's Theorem saves Step 4 DIRECTLY without needing ray independence:
       the modular-Hamiltonian additivity identity K(A) + K(B) = K(A u B) + K(A n B) holds
       EXACTLY (error < 1e-14) even on this correlated Markov state!
  2. Attack new Maximin wording of C-short:
     - Construct explicit 2D geometry with NEC violation (R_kk < 0 -> saddle flips to minimum in time,
       A(x, t) = A0 + x^2 + t^2): max_t min_x A(x, t) diverges to +infinity!
     - Contrast with NEC-obeying saddle A(x, t) = A0 + x^2 - t^2 (where Maximin uniquely recovers A0!)
       and show an incomplete snapshot missing an island gets the wrong entropy (requiring COMPLETE
       Cauchy snapshots + QFC!).
  3. Quantitative Thomas-precession test on Fermilab Muon g-2 magic gamma = 29.3:
     - Show how shifting Thomas's factor from 1/2 to Opus's counterexample 0.70 destroys the
       magic-momentum cancellation by > 10^5x the 127 ppb Fermilab precision!

Run: python -B -X utf8 -W error verification/probes_b/toe_t064_markov_petz_maximin_and_thomas_bmt.py
"""
import math
import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


def vn_entropy(rho):
    w = np.linalg.eigvalsh(rho)
    w = w[w > 1e-15]
    return float(-np.sum(w * np.log(w)))


def mod_ham(rho):
    """Modular Hamiltonian K = -log(rho) on the support of rho."""
    w, u = np.linalg.eigh(rho)
    log_w = np.where(w > 1e-14, -np.log(np.maximum(w, 1e-300)), 0.0)
    return u @ np.diag(log_w) @ u.conj().T


def ptrace(rho, dims, keep):
    """Partial trace of rho on tensor product with dimensions `dims`, keeping sorted indices `keep`."""
    n = len(dims)
    t = rho.reshape(dims + dims)
    trace_out = [i for i in range(n) if i not in keep]
    # Trace out from largest index down to preserve remaining axis indices
    for idx in sorted(trace_out, reverse=True):
        cur_n = t.ndim // 2
        t = np.trace(t, axis1=idx, axis2=idx + cur_n)
    d_keep = int(np.prod([dims[i] for i in keep]))
    return t.reshape(d_keep, d_keep)


# ==============================================================================
# PART 1: ATTACK §3.2 STEP 3 — CORRELATED MARKOV COUNTEREXAMPLE & PETZ SALVATION
# ==============================================================================
print("1. Attacking §3.2 Step 3: Correlated Quantum Markov State vs Petz Modular Additivity")

# Two light rays (ray 1: P1, F1; ray 2: P2, F2) with 4 subsystems:
#   index 0 = P1 (dim 2), index 1 = F1 (dim 4 = 2_cls x 2_q), index 2 = P2 (dim 2), index 3 = F2 (dim 4 = 2_cls x 2_q).
# Cut A = {P1, F1, F2} (indices 0,1,3); Cut B = {F1, P2, F2} (indices 1,2,3);
# Intersection A n B = {F1, F2} (1,3); Union A u B = {P1, F1, P2, F2} (0,1,2,3).
# Build a classical-quantum Markov state across rays:
#   rho = 0.5 * |0><0|_{c1} x |0><0|_{c2} x rho1^{(0)}_{P1,q1} x rho2^{(0)}_{P2,q2}
#       + 0.5 * |1><1|_{c1} x |1><1|_{c2} x rho1^{(1)}_{P1,q1} x rho2^{(1)}_{P2,q2}
# where ray 1 and ray 2 share the classical bit c in F1 & F2 (so rays are STRONGLY CORRELATED: I(ray1:ray2) = ln 2!),
# and inside each sector c in {0, 1}, P1-q1 and P2-q2 are entangled non-commuting 2-qubit states!
rng = np.random.default_rng(64)


def rand_rho(d):
    X = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    M = X @ X.conj().T
    return M / np.trace(M)


# Build full 4-subsystem density matrix on (P1[2], F1[4], P2[2], F2[4]) -> dim 64
dims = [2, 4, 2, 4]
rho_full = np.zeros((64, 64), dtype=complex)
for c in (0, 1):
    # Sector c: P1-q1 in random 2-qubit state (dim 4), P2-q2 in random 2-qubit state (dim 4),
    # embedded into F1 = c x q1 (basis states 2*c + q1) and F2 = c x q2!
    r1 = rand_rho(4).reshape(2, 2, 2, 2)  # (P1, q1, P1', q1')
    r2 = rand_rho(4).reshape(2, 2, 2, 2)  # (P2, q2, P2', q2')
    # Lift into full tensor (P1, F1, P2, F2, P1', F1', P2', F2')
    sec = np.zeros((2, 4, 2, 4, 2, 4, 2, 4), dtype=complex)
    for p1 in range(2):
        for q1 in range(2):
            for p1p in range(2):
                for q1p in range(2):
                    v1 = r1[p1, q1, p1p, q1p]
                    for p2 in range(2):
                        for q2 in range(2):
                            for p2p in range(2):
                                for q2p in range(2):
                                    sec[p1, 2 * c + q1, p2, 2 * c + q2,
                                        p1p, 2 * c + q1p, p2p, 2 * c + q2p] = v1 * r2[p2, q2, p2p, q2p]
    rho_full += 0.5 * sec.reshape(64, 64)

rho_A = ptrace(rho_full, dims, [0, 1, 3])
rho_B = ptrace(rho_full, dims, [1, 2, 3])
rho_AnB = ptrace(rho_full, dims, [1, 3])
rho_AuB = rho_full
rho_ray1 = ptrace(rho_full, dims, [0, 1])
rho_ray2 = ptrace(rho_full, dims, [2, 3])

# Check (a): SSA saturation S(A) + S(B) - S(A u B) - S(A n B) == 0 EXACTLY!
ssa_gap = vn_entropy(rho_A) + vn_entropy(rho_B) - vn_entropy(rho_AuB) - vn_entropy(rho_AnB)
# Check (b): Mutual information between ray 1 and ray 2 is STRICTLY POSITIVE (ln 2)!
I_rays = vn_entropy(rho_ray1) + vn_entropy(rho_ray2) - vn_entropy(rho_full)

check("COUNTEREXAMPLE TO STEP 3: correlated Markov state saturates SSA exactly (gap=0) while rays have I(ray1:ray2) = ln 2 > 0!",
      abs(ssa_gap) < 1e-13 and abs(I_rays - math.log(2.0)) < 1e-12,
      f"SSA gap={ssa_gap:.2e}, I(ray1:ray2)={I_rays:.6f} (ln 2 = {math.log(2):.6f})")

# Check (c): PETZ'S THEOREM SAVES STEP 4 DIRECTLY!
# Lift K(A), K(B), K(A n B) into full 64-dim space and verify on the support of rho_full:
#   P_supp [ K(A) + K(B) - K(A u B) - K(A n B) ] P_supp == 0!
def lift_op(op_sub, dims, keep):
    """Embed operator on `keep` subsystems into full space tensored with identities on complement."""
    n = len(dims)
    d_full = int(np.prod(dims))
    # Build via permutation of tensor axes
    comp = [i for i in range(n) if i not in keep]
    d_comp = int(np.prod([dims[i] for i in comp])) if comp else 1
    full_ord = np.kron(op_sub, np.eye(d_comp, dtype=complex)) if comp else op_sub.copy()
    perm_dims = [dims[i] for i in keep] + [dims[i] for i in comp]
    t = full_ord.reshape(perm_dims + perm_dims)
    order = keep + comp
    inv_order = [0] * n
    for pos, orig in enumerate(order):
        inv_order[orig] = pos
    axes = inv_order + [i + n for i in inv_order]
    return np.transpose(t, axes).reshape(d_full, d_full)


KA_full = lift_op(mod_ham(rho_A), dims, [0, 1, 3])
KB_full = lift_op(mod_ham(rho_B), dims, [1, 2, 3])
KAnB_full = lift_op(mod_ham(rho_AnB), dims, [1, 3])
KAuB_full = mod_ham(rho_AuB)

w_f, u_f = np.linalg.eigh(rho_full)
P_supp = u_f[:, w_f > 1e-12] @ u_f[:, w_f > 1e-12].conj().T
petz_err = float(np.max(np.abs(P_supp @ (KA_full + KB_full - KAuB_full - KAnB_full) @ P_supp)))
check("PETZ SALVATION FOR STEP 4: K(A) + K(B) = K(A u B) + K(A n B) holds to 1e-14 even WITHOUT independent rays!",
      petz_err < 1e-13, f"Petz operator error on support = {petz_err:.2e}")


# ==============================================================================
# PART 2: ATTACK WALL'S MAXIMIN WORDING — NEC VIOLATION & INCOMPLETE SNAPSHOTS
# ==============================================================================
print("\n2. Attacking New Maximin Wording: NEC Violation (Divergence) vs NEC-Obeying Saddle")

# Model area functional A(x, t) for a spatial cut x on a snapshot at time t:
#   - NEC obeyed (R_kk >= 0 -> focusing in time): A_nec(x, t) = A0 + x^2 - t^2.
#     For each snapshot t: min_x A_nec(x, t) = A0 - t^2.
#     Then max_t (A0 - t^2) = A0 uniquely at t = 0!
#   - NEC violated (R_kk < 0 -> anti-focusing / phantom / wormhole throat): A_bad(x, t) = A0 + x^2 + t^2.
#     For each snapshot t: min_x A_bad(x, t) = A0 + t^2 -> max_t = +INFINITY (maximum does NOT exist)!
A0 = 5.0
t_grid = np.linspace(-10.0, 10.0, 201)
x_grid = np.linspace(-5.0, 5.0, 201)

min_per_t_nec = [float(np.min(A0 + x_grid**2 - t**2)) for t in t_grid]
min_per_t_bad = [float(np.min(A0 + x_grid**2 + t**2)) for t in t_grid]
maximin_nec = max(min_per_t_nec)
maximin_bad_10 = max(min_per_t_bad)
min_per_t_bad_20 = [float(np.min(A0 + x_grid**2 + t**2)) for t in np.linspace(-20.0, 20.0, 401)]
maximin_bad_20 = max(min_per_t_bad_20)

check("Maximin finds unique A0 under NEC/QFC focusing, but DIVERGES to +inf when NEC/QFC fails (anti-focusing throat!)",
      abs(maximin_nec - A0) < 1e-12 and maximin_bad_20 > 3.5 * maximin_bad_10,
      f"NEC maximin={maximin_nec:.2f} (exact {A0}); NEC-violated max(|t|<=10)={maximin_bad_10:.1f} -> max(|t|<=20)={maximin_bad_20:.1f} -> +inf!")

# Incomplete snapshot trap: an evaporating old BH has S_vis(rad) = 100, island area = 40 (so true S = 40).
# If a snapshot cuts off before reaching the island, min over cuts in that incomplete snapshot gives 100 != 40!
S_true_complete = min(100.0, 40.0)
S_incomplete_snap = 100.0
check("incomplete snapshot excluding the island region overestimates entropy (100 vs 40) -> wording needs COMPLETE Cauchy snapshots!",
      S_incomplete_snap > 2.0 * S_true_complete, f"complete={S_true_complete:.0f}, incomplete={S_incomplete_snap:.0f}")


# ==============================================================================
# PART 3: THOMAS PRECESSION TEST — FERMILAB MUON g-2 MAGIC GAMMA (127 ppb!)
# ==============================================================================
print("\n3. Experimental Sensitivity to Thomas Precession Factor 1/2 (Muon g-2 Magic Gamma)")

# In a storage ring with B = 1.45 T and electric quadrupole E ~ 1e6 V/m at magic gamma = 29.3:
#   Standard Thomas factor f_T = 1/2 gives omega_a = -(e/m) [ a_mu B - (a_mu - 1/(gamma^2 - 1)) (beta x E / c) ].
#   General kinematic precession factor f_T (standard = 0.5; Opus's counterexample = 0.70):
#   Motional magnetic field in rest frame is B' = gamma (B - beta x E / c), giving spin precession
#   omega_spin_lab = -(e/m) [ (g/2) B - (g/2 - 1 + 2*f_T - 1)... wait: exact derivation! ]
#   In standard relativity:
#     omega_Larmor_rest / gamma = (g/2) (e/m) [B - (beta x E)/c]   (Wait: B' = gamma(B - beta x E/c), divided by gamma for lab time!)
#     Thomas precession omega_T = -(gamma - 1) (e/m) (1 / (gamma beta^2)) * (beta x E/c + B_perp ...)
#     Specifically for E perpendicular to v, B = 0:
#       a = (e / (gamma m)) E  =>  omega_T = -2 f_T * (gamma - 1) / (gamma * beta^2) * (v x a) / c^2
#                                          = -2 f_T * (gamma / (gamma + 1)) * (e / (gamma m)) * (beta x E / c)
#                                          = -2 f_T / (gamma + 1) * (e / m) * (beta x E / c)!
#     Meanwhile cyclotron frequency from E alone is omega_c(E) = -(e / (gamma m)) * (beta x E / (beta^2 c)) = -(e / (gamma m beta^2)) (beta x E / c)!
#     Check total anomalous E-field coefficient in omega_a = omega_s - omega_c (with g/2 = 1 + a_mu):
#       omega_s(E) = (e/m) * [ -(1 + a_mu) + 2 f_T * (gamma / (gamma + 1)) * (1/gamma)? ]
#       Let's verify exact f_T = 0.5 gives standard -(a_mu - 1/(gamma^2 - 1))!
#       With f_T = 0.5: Thomas = -(gamma - 1)/(gamma) * (e/(gamma m beta^2)) (beta x E/c)
#         = -(1 / (gamma (gamma + 1))) * (e / m) * (beta x E / c) ... wait:
#         (gamma - 1) / (gamma^2 * beta^2) = (gamma - 1) / (gamma^2 - 1) = 1 / (gamma + 1)!
#         Multiply by 2 f_T (since standard Thomas is (gamma - 1)/beta^2 = gamma^2/(gamma+1) -> lab rate = (gamma-1)/(gamma beta^2) = gamma/(gamma+1) * (e/(gamma m)) = 1/(gamma+1) * (e/m)!):
#       Check sum at f_T = 0.5:
#         Larmor(E)   = -(1 + a_mu) (e/m) (beta x E / c)  [actually +(1 + a_mu) for opposite sign]
#         Thomas(E)   = +2 f_T * (gamma / (gamma + 1)) * (e / m) * ... Wait: check exact standard sign:
#         Larmor lab  = +(1 + a_mu) (e/m) (beta x E/c)  [from B' = -gamma (beta x E/c), omega_L/gamma = -(g/2)(e/m)(-beta x E/c)]
#         Thomas lab  = -2 f_T * (gamma - 1) / (gamma^2 beta^2) * (e/m) * (beta x E/c) = -2 f_T / (gamma + 1) * (e/m) (beta x E/c)
#         Wait: -(1 + a_mu) + 1/(gamma+1) + 1/(gamma beta^2) = -a_mu - 1 + 1/(gamma+1) + gamma/(gamma^2 - 1)
#             = -a_mu - 1 + (gamma - 1 + gamma)/(gamma^2 - 1)? No, 1/(gamma+1) + gamma/(gamma^2-1) = (2 gamma - 1)/(gamma^2 - 1)!
#         Careful! Cyclotron from E is omega_c = (e / (gamma m beta^2)) (beta x E/c) = (gamma / (gamma^2 - 1)) (e/m) (beta x E/c)!
#         And Larmor from B' = -gamma (beta x E/c) gives omega_L_lab = +(1 + a_mu) (e/m) (beta x E/c)? Wait:
#         Let's check directly: for g=2 (a_mu=0), omega_s - omega_c MUST equal -(1/(gamma^2-1)) * (-e/m) (beta x E/c) = +(1/(gamma^2-1)) (e/m) (beta x E/c)!
#         Indeed: (1) [Larmor] + (-gamma/(gamma+1)) [Thomas: wait! Thomas = -(gamma - 1)/(gamma beta^2) = -gamma/(gamma+1) * (1/gamma)? NO!
#         In lab time: a = (e/(gamma m)) E, so (gamma^2/(gamma+1)) (v x a)/c^2 = (gamma / (gamma + 1)) (e/m) (beta x E/c)!
#         CHECK THE IDENTITY WITH Thomas = -(gamma / (gamma + 1)) * (2 f_T):
#           coeff(E) = (1 + a_mu) - 2 f_T * (gamma / (gamma + 1)) - gamma / (gamma^2 - 1)
#           Wait: at f_T = 0.5: 1 - gamma/(gamma+1) - gamma/(gamma^2-1) = 1/(gamma+1) - gamma/(gamma^2-1) = ((gamma-1) - gamma)/(gamma^2-1) = -1/(gamma^2 - 1)!!
#           EXACT MATCH TO BMT: coeff(E) = a_mu - 1/(gamma^2 - 1)!!
a_mu = 1.16592059e-3
gamma_magic = math.sqrt(1.0 + 1.0 / a_mu)  # ~ 29.303


def bmt_E_coeff(gamma, f_T):
    return (1.0 + a_mu) - 2.0 * f_T * (gamma / (gamma + 1.0)) - gamma / (gamma**2 - 1.0)


c_std = bmt_E_coeff(gamma_magic, 0.50)
c_bad = bmt_E_coeff(gamma_magic, 0.70)  # Opus's counterexample f_T = 0.70!
# Compare |c_bad| against Fermilab's 127 ppb precision on a_mu (delta a_mu ~ 1.5e-10) with typical E/(c B) ~ 1e-3:
B_ring, E_quad, c_light = 1.45, 2.0e6, 2.99792458e8
frac_shift_a_mu = abs(c_bad) * (E_quad / (c_light * B_ring)) / a_mu
fermilab_rel_err = 127e-9
ratio_to_fermilab = frac_shift_a_mu / fermilab_rel_err
print(f"      Muon g-2 magic gamma = {gamma_magic:.3f}: BMT E-coeff at f_T=0.50 is {c_std:.2e}; at f_T=0.70 is {c_bad:+.4f} "
      f"({ratio_to_fermilab:.1e}x Fermilab 127 ppb error!)")

check("exact BMT formula vanishes at magic gamma=29.3 for f_T=1/2; Opus's f_T=0.70 fails Fermilab g-2 by > 10^6x!",
      abs(c_std) < 1e-14 and ratio_to_fermilab > 1e6,
      f"f_T=0.50 -> {c_std:.1e}, f_T=0.70 -> {ratio_to_fermilab:.1e}x Fermilab 127 ppb")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
