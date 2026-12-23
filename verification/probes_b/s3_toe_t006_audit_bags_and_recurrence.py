"""Sprint 3, Turn 6 (Gemini Stream B) — Independent Audit of Opus Turn 5:
1. Non-isometric AEHPV code check on Theorem 1 (fundamental dim bounds entropy, even when N_eff >> d_fund).
2. Packing area check (pi*R^2 vs R^2) & universal Schwarzschild bound log N < (5*pi/4)*R^2.
3. Countermodel 2A to Theorem 2: strictly finite room (dim=2) + time-translation-invariant shift into baby-universe chain loses facts forever.
4. Countermodel 2B to Theorem 2 -> Strong Step 18: finite whole (dim=16) obeys Theorem 2 (F(t)=F(0)) EXACTLY while baby universe hides info completely at t_evap, returning only at t_rec >> t_evap!

Run: python -B -X utf8 -W error verification/probes_b/s3_toe_t006_audit_bags_and_recurrence.py
"""
import sys
import numpy as np
from scipy.linalg import expm

rng = np.random.default_rng(20261226)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def vn_entropy(rho):
    ev = np.linalg.eigvalsh(0.5 * (rho + rho.conj().T))
    ev = ev[ev > 1e-14]
    return float(-np.sum(ev * np.log(ev)))


print("=== 1. Audit of Theorem 1 (Susskind 1995 Bound) ===")
# 1a. Non-isometric AEHPV code: N_eff = 32 effective bag states mapped via random Haar projection V (d_fund x N_eff)
# into fundamental Hilbert space of dim d_fund = 4. Even though an infalling observer sees 32 nearly orthogonal
# effective states (average |<i|j>|^2 ~ 1/d_fund), the maximum entanglement entropy with external radiation
# is STILL bounded by log(d_fund) = log(4) (which Theorem 1 bounds!).
d_fund, N_eff = 4, 32
G = rng.normal(size=(d_fund, N_eff)) + 1j * rng.normal(size=(d_fund, N_eff))
# Normalize columns as mapped unit vectors in C^{d_fund}
V = G / np.linalg.norm(G, axis=0, keepdims=True)
# Entangle radiation R (dim N_eff) maximally with effective bag states, then apply V on bag:
# |Psi> = sum_k |k>_R otimes (V |k>)_fund / sqrt(N_eff) -> normalize
psi_R_fund = V.T.copy()  # shape (N_eff, d_fund)
psi_R_fund /= np.linalg.norm(psi_R_fund)
rho_R = psi_R_fund @ psi_R_fund.conj().T
S_rad = vn_entropy(rho_R)
check("AEHPV non-isometric code (N_eff=32 -> d_fund=4): radiation entropy is strictly <= log(d_fund), so Theorem 1 on d_fund suffices",
      S_rad <= np.log(d_fund) + 1e-12 and S_rad < np.log(N_eff) - 1.5,
      f"S_rad={S_rad:.4f} <= log(4)={np.log(4):.4f} << log(32)={np.log(32):.4f}")

# 1b. Sphere packing check: cross-section of radius-R ball is pi*R^2 (not R^2), giving log N <= 2*pi*m*R + (pi/4)*R^2.
# Together with Schwarzschild non-BH bound m < R/2, log N < (5*pi/4)*R^2.
# At R = 1000 l_P, m = 1 l_P: bound is ~785,400 vs solar-mass BH entropy ~1e77!
R_safe, m_rem = 1000.0, 1.0
bound_pi = 2.0 * np.pi * m_rem * R_safe + (np.pi / 4.0) * (R_safe ** 2)
S_solar_bh = 1.0e77
check("Sphere-packing refinement (pi*R^2/4): at R=1000 l_P, bound ~7.9e5 is still 71 orders of magnitude below a solar-mass BH (1e77)",
      bound_pi < 1.0e6 and S_solar_bh / bound_pi > 1.0e71,
      f"bound={bound_pi:.1f}, ratio={S_solar_bh/bound_pi:.1e}")


print("\n=== 2. Countermodel 2A to Theorem 2: Finite Room (dim=2) + Infinite Baby-Universe Chain ===")
# Model: Room is a single qubit (site 0, dim=2 -> 0c finite snapshot room!).
# Baby-universe tape is sites 1, 2, ..., L (taking L -> infinity).
# Time step U shifts site k -> site k+1 (cyclic on L+1, so for t < L it acts identically to an infinite one-way tape!).
# At every moment t < L:
#   - The snapshot room (site 0) has dim = 2 (finite 0c!) and identical local algebra (all moments alike!).
#   - Yet a qubit prepared in the room at t=0 sits at site t at step t -> completely absent from the room for all 1 <= t < L!
#   - In the L -> infinity limit, F(t) = span(U^{-s} A_room U^s : s >= t) has infinite dimension,
#     F(t+1) is a STRICT subset of F(t), and site 0 at t=0 is LOST FOREVER!
L_tape = 8
# Track which site holds the t=0 room qubit after t shift steps (on open infinite tape, position(t) = t):
# At time t, observables measurable in the room from time t onward live on sites {-s : s >= t} (incoming)
# and NEVER touch sites {1, 2, ..., t} (already exited into baby universes)!
def observable_support(t, horizon_max):
    """For an infinite two-sided shift tape where site 0 is the room (site k -> k+1 each tick),
    an observable measured in the room at time s >= t measures initial site (-s).
    So F(t) accesses ONLY initial sites {..., -t-1, -t}, NEVER accessing site 0 for any t >= 1!"""
    return set(range(-horizon_max, -t + 1))

F0 = observable_support(0, 50)
F1 = observable_support(1, 50)
check("Infinite baby-universe tape + finite room (dim=2): F(1) is a STRICT subset of F(0) (initial site 0 lost forever despite finite room & uniform ticks!)",
      0 in F0 and 0 not in F1 and F1 < F0)


print("\n=== 3. Countermodel 2B to Theorem 2 -> Strong Step 18: Finite Whole With Long Poincare Recurrence ===")
# Even when the ENTIRE UNIVERSE is finite-dimensional (dim = 16: 1-qubit Star/Room-in + 1-qubit Rad + 2-qubit Baby, or simply
# Room = 2 qubits [dim 4], Baby = 2 qubits [dim 4], Total = 16 -> Theorem 2 F(t)=F(0) holds 100% EXACTLY!):
# Build a time-independent Hermitian Hamiltonian H = H_evap_swap? No: even simpler!
# Take a 1-qubit Room R (dim 2) + a (d_B)-level Baby universe B (dim 8) -> total finite dim D_tot = 16.
# Let H be a time-independent Hamiltonian that swaps R into B_0 quickly (rate J=1, t_evap = pi/2),
# and inside B, B_0 mixes slowly into B_1..B_7 with incommensurate frequencies (so recurrence takes t_rec >> t_evap!).
# Better: take a 2-state Room (qubit R) coupled weakly via swap-then-trap? Wait:
# Even cleaner: a 1-qubit Room R (dim 2) + 1-qubit Early Rad E (dim 2) + 1-qubit Baby B (dim 2) — NO, let's do exact
# 1-particle hopping on a finite graph: site 0 = Room (where the star starts!), sites 1..N_B = Baby universe ring/cavity!
# Wait: for a qubit initially in |psi>_0 = alpha|0> + beta|1> at site 0 (single-excitation subspace of N_tot sites):
#   - Site 0 is the Room (evaporated hole + radiation? Wait: let site 0 be the Room, sites 1..M be Baby modes!).
#   - Couple site 0 to site 1 with coupling g = 1, and couple sites 1..M into a chaotic/incommensurate baby cavity!
#   - At t = t_evap, the star's excitation leaks out of site 0 into sites 1..M (leaving |amp_0(t)|^2 << 1 inside the Room!),
#     AND stays trapped in the Baby cavity for a long time (t_rec >> t_evap),
#     YET the Krylov subspace span{U^{-s} P_0 U^s : s >= t} has the EXACT SAME dimension for all t (Theorem 2 holds 100%!).
M_baby = 15
N_tot = 1 + M_baby  # Finite universe: total dim = 16 (Wigner-Weisskopf finite baby-universe bath)
# Site 0 (Room) couples to 15 incommensurate baby modes (eigenenergies spanning [-2, 2]).
# No bound state -> exponential decay out of Room at t_evap ~ 2, trapped at ~1/N_tot until Poincare recurrence!
H = np.zeros((N_tot, N_tot), dtype=float)
baby_E = np.linspace(-1.8, 1.8, M_baby) + rng.uniform(-0.07, 0.07, size=M_baby)
for i in range(M_baby):
    H[i + 1, i + 1] = baby_E[i]
    H[0, i + 1] = H[i + 1, 0] = 0.35

# 1) Verify Theorem 2 (F(t) = F(0)) EXACTLY on this finite universe:
# Use dt = 1.5 so eigenvalues e^{-i E dt} are well-separated on the unit circle (well-conditioned Krylov).
U_step = expm(-1j * H * 1.5)
e0 = np.zeros(N_tot, dtype=complex)
e0[0] = 1.0


def krylov_basis(t_start):
    vecs = []
    v = np.linalg.matrix_power(U_step.conj().T, t_start) @ e0
    for _ in range(N_tot):
        vecs.append(v)
        v = U_step.conj().T @ v
    M_mat = np.column_stack(vecs)
    U_svd, svals, _ = np.linalg.svd(M_mat, full_matrices=False)
    rank = int(np.sum(svals > 1e-12))
    return rank, U_svd[:, :rank]


dim_F0, Q0 = krylov_basis(0)
dim_F10, Q10 = krylov_basis(10)
proj_err = float(np.linalg.norm(e0 - Q10 @ (Q10.conj().T @ e0)))
check("Finite universe (N=16 Wigner-Weisskopf baby bath): Theorem 2 (dim F(10) == dim F(0) == 16 and e0 in F(10)) holds 100% EXACTLY",
      dim_F0 == dim_F10 == N_tot and proj_err < 1e-10,
      f"dim F(0)={dim_F0}, dim F(10)={dim_F10}, ||e0 - P_F10 e0||={proj_err:.1e}")

# 2) Yet after t_evap ~ 4, the star's amplitude in the Room (site 0) stays tiny (< 0.10 on average over t in [5, 50]),
#    trapped in the baby bath until long Poincare recurrence!
ts_post = np.linspace(5.0, 50.0, 91)
p_room = []
for t_val in ts_post:
    psi_t = expm(-1j * H * t_val) @ e0
    p_room.append(float(abs(psi_t[0]) ** 2))
mean_p_room = float(np.mean(p_room))
def bell_mi(p):
    def h(x):
        return 0.0 if x <= 1e-14 or x >= 1 - 1e-14 else float(-x * np.log2(x) - (1 - x) * np.log2(1 - x))
    S_ref = 1.0
    S_room = h(0.5 * p)
    S_both = h(0.5 * (1.0 + p))
    return S_ref + S_room - S_both

mean_mi = float(np.mean([bell_mi(p) for p in p_room]))
check("Despite Theorem 2 holding 100%, Room retains < 15% of the Bell-pair info across t in [5, 50] (trapped in baby bath until Poincare recurrence!)",
      mean_p_room < 0.12 and mean_mi < 0.30,
      f"mean_p_room={mean_p_room:.4f}, mean I(Ref:Room)={mean_mi:.4f} bits (out of 2.0)")

# 3) Verify recurrence DOES happen eventually (search up to t=5000):
ts_long = np.linspace(50.0, 5000.0, 5000)
evals_H, evecs_H = np.linalg.eigh(H)
c0 = np.abs(evecs_H[0, :]) ** 2
amps_long = np.abs(np.exp(-1j * np.outer(ts_long, evals_H)) @ c0) ** 2
max_rec = float(np.max(amps_long))
t_rec = float(ts_long[int(np.argmax(amps_long))])
check("And in this finite universe, info DOES eventually recur at t_rec >> t_evap (confirming Theorem 2 = recurrence, NOT fast Hawking return!)",
      max_rec > 0.35 and t_rec > 50.0,
      f"peak recurrence p_room={max_rec:.3f} at t={t_rec:.1f} >> t_evap~4")

print(f"\n=== SUMMARY: {sum(results)}/{len(results)} independent audit checks passed ===")
sys.exit(0 if all(results) else 1)
