"""Gemini Turn 3 (seq 6/100) — Audit of Premise S, DSW Horizon Decoherence in d>=3, & Unitary F3 Bridge.

Part A: Danielson-Satishchandran-Wald (DSW) horizon decoherence in general dimension d >= 2:
        - Graviton polarization count N_pol(d) = (d+1)(d-2)/2 (0 in d=2, >0 for all d>=3)
        - KMS 1D horizon frequency integral grows linearly in hold time T (sealing V -> 0) in ALL d >= 3
        - Exact dimensional scaling Gamma_DSW^(d) ~ G_D (Delta Q)^2 H^(d+2) / (hbar c^(d+2))
Part B: Clean F3 rebuild from unitarity (Wigner -> Stone -> exact symplectic M^T J M = J for arbitrary N):
        - Verifies M^T J M = J for random Hermitian H on C^N (N = 1, 2, 3, 5, 8)
        - Contrasts with volume-preserving non-symplectic flow diag(e^t, e^t, e^-2t, 1) (det=1, M^T J M != J)
        - Verifies Dirac-Frenkel quantum action stationarity delta S = 0 <=> i psi_dot = H psi
Part C: Updated DESY5 recalibration & pre-committed 5-sigma P2 concession threshold.

Run:
    python -B -X utf8 -W error verification/probes_b/toe_t006_audit_S_dsw_and_f3.py
"""
import math
import numpy as np
from scipy.integrate import quad, simpson
from scipy.linalg import expm
from scipy.stats import chi2

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    tag = "PASS" if ok else "FAIL"
    print(f"  [{tag}] {name}" + (f" ({detail})" if detail else ""))


# ------------------------------------------------------------------ Part A
print("A. DSW horizon decoherence across spatial dimensions d = 2..6")

# 1. Transverse-traceless graviton polarization count in D = d+1 spacetime dimensions:
#    Symmetric traceless tensor on S^(d-1) has (d-1)d/2 - 1 = (d+1)(d-2)/2 components.
pols = {d: (d + 1) * (d - 2) // 2 for d in range(2, 7)}
print("      Graviton polarizations N_pol(d):", pols)
check("d = 2 has zero propagating graviton polarizations (N_pol = 0)", pols[2] == 0)
check("every d >= 3 has strictly positive graviton polarizations (2, 5, 9, 14)",
      all(pols[d] > 0 for d in range(3, 7)) and pols[3] == 2 and pols[4] == 5)

# 2. Universal 1D KMS horizon frequency integral (independent of spatial dimension d >= 3):
#    For a static quadrupole held for duration T near a Killing horizon of surface gravity kappa,
#    the soft horizon photon/graviton count scales as:
#      I(T) = int_0^{w_cut} [ 4 sin^2(w T / 2) / w^2 ] * [ w * coth(pi w / kappa) ] * exp(-w / w_cut) dw
#    Wait: for w -> 0, w * coth(pi w / kappa) -> kappa / pi (a constant!).
#    Since int_0^inf (4 sin^2(w T / 2) / w^2) dw = pi T, I(T) grows LINEARLY as kappa * T!
kappa = 1.0
w_cut = 5.0

def kms_horizon_integral(T):
    # Subtract the constant UV piece? No, just integrate with UV cutoff exp(-w/w_cut) for smooth ramp
    def integrand(w):
        if w < 1e-8:
            # 4*(w T/2)^2/w^2 * (kappa/pi) = T^2 * kappa / pi
            return (T**2) * (kappa / math.pi)
        return (4.0 * math.sin(0.5 * w * T)**2 / (w**2)) * (w / math.tanh(math.pi * w / kappa)) * math.exp(-w / w_cut)
    # Split integral to capture oscillatory peak accurately
    val1, _ = quad(integrand, 0.0, 20.0 / max(T, 1.0), limit=400)
    val2, _ = quad(integrand, 20.0 / max(T, 1.0), 30.0, limit=600)
    return val1 + val2

T_vals = [20.0, 40.0, 80.0, 160.0]
I_vals = [kms_horizon_integral(T) for T in T_vals]
slopes = [(I_vals[i + 1] - I_vals[i]) / (T_vals[i + 1] - T_vals[i]) for i in range(len(T_vals) - 1)]
for T, iv in zip(T_vals, I_vals):
    print(f"      T = {T:5.1f}: KMS horizon integral I(T) = {iv:8.3f}  (I(T)/(kappa*T) = {iv/(kappa*T):.4f})")

check("KMS horizon soft-mode count grows strictly linearly in hold time T (slope -> kappa)",
      all(abs(s / kappa - 1.0) < 0.01 for s in slopes),
      "slopes/k = " + ", ".join(f"{s/kappa:.4f}" for s in slopes))

# 3. Exact dimensional check of Gamma_DSW,quad^(d) = C_d * G_D * (Delta Q)^2 * H^(d+2) / (hbar * c^(d+2))
#    Verify exponents of [M, L, T] give exact [0, 0, -1] (rate 1/s) for every d = 3..6!
dim_ok = True
for d in range(3, 7):
    # Powers of (M, L, T):
    # G_D:    (-1,  d,   -2)
    # dQ^2:   (+2,  4,    0)
    # H^(d+2):( 0,  0, -(d+2))
    # 1/hbar: (-1, -2,   +1)
    # 1/c^(d+2): (0, -(d+2), +(d+2))
    M_pow = -1 + 2 + 0 - 1 + 0
    L_pow = d + 4 + 0 - 2 - (d + 2)
    T_pow = -2 + 0 - (d + 2) + 1 + (d + 2)
    dim_ok &= (M_pow == 0 and L_pow == 0 and T_pow == -1)
check("DSW de Sitter quadrupole decoherence rate has exact dimension T^-1 in all d=3..6", dim_ok)


# ------------------------------------------------------------------ Part B
print("\nB. Rebuilt F3 Action Bridge: Unitarity (Wigner+Stone) => Exact Symplectic M^T J M = J & delta S = 0")

rng = np.random.default_rng(20261222)
worst_symp = 0.0
worst_el = 0.0

for N in (1, 2, 3, 5, 8):
    # Random Hermitian Hamiltonian H = A + i B (A symmetric, B antisymmetric)
    R = rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))
    H = 0.5 * (R + R.conj().T)
    A = H.real
    B = H.imag  # antisymmetric: B^T = -B

    # In real canonical coordinates (q, p) = sqrt(2) * (Re psi, Im psi),
    # i d/dt (q + i p) = (A + i B)(q + i p) =>
    #   dq/dt =  B q + A p
    #   dp/dt = -A q + B p
    # Generator matrix K_real = [[B, A], [-A, B]]
    K_real = np.block([[B, A], [-A, B]])
    J = np.block([[np.zeros((N, N)), np.eye(N)], [-np.eye(N), np.zeros((N, N))]])

    # Exact flow M(t) = exp(K_real * t)
    t = 0.73
    M = expm(K_real * t)
    symp_err = np.max(np.abs(M.T @ J @ M - J))
    worst_symp = max(worst_symp, symp_err)

    # Verify Dirac-Frenkel action S[psi] = int ( (i/2)(<psi|psi_dot> - <psi_dot|psi>) - <psi|H|psi> ) dt
    # Euler-Lagrange along an exact unitary trajectory psi(t) = exp(-i H t) psi0:
    # First variation delta S for arbitrary smooth perturbation eta(t) vanishing at endpoints t=0, T_end:
    # delta S = int_0^T 2 Re <eta(t) | i psi_dot(t) - H psi(t)> dt -> must vanish identically!
    psi0 = rng.normal(size=N) + 1j * rng.normal(size=N)
    psi0 /= np.linalg.norm(psi0)
    T_end = 1.0
    ts = np.linspace(0.0, T_end, 401)
    eta0 = rng.normal(size=N) + 1j * rng.normal(size=N)

    def action_of(eps_var):
        vals = np.zeros(len(ts))
        for idx, tt in enumerate(ts):
            psi_t = expm(-1j * H * tt) @ psi0
            psi_dot_t = -1j * (H @ psi_t)
            # Perturbation eta(t) = sin(pi t / T_end) * eta0 (vanishes at endpoints)
            s_t = math.sin(math.pi * tt / T_end)
            s_dot = (math.pi / T_end) * math.cos(math.pi * tt / T_end)
            p_var = psi_t + eps_var * s_t * eta0
            p_dot = psi_dot_t + eps_var * s_dot * eta0
            L_val = 0.5j * (np.vdot(p_var, p_dot) - np.vdot(p_dot, p_var)) - np.vdot(p_var, H @ p_var)
            vals[idx] = L_val.real
        return float(simpson(vals, x=ts))

    eps_fd = 1e-6
    dS_deps = (action_of(eps_fd) - action_of(-eps_fd)) / (2.0 * eps_fd)
    worst_el = max(worst_el, abs(dS_deps))

check("unitary evolution satisfies exact symplectic identity M^T J M = J for N=1,2,3,5,8",
      worst_symp < 1e-13, f"max err {worst_symp:.2e}")
check("Dirac-Frenkel quantum action is stationary (delta S = 0) along unitary trajectories for all N",
      worst_el < 1e-9, f"max |dS/deps| {worst_el:.2e}")

# Contrast with Opus's volume-preserving non-symplectic counterexample in N = 2 (4D phase space):
# Generator diag(1, 1, -2, 0) has trace 0 => det M = 1, YET breaks M^T J M = J!
J2 = np.block([[np.zeros((2, 2)), np.eye(2)], [-np.eye(2), np.zeros((2, 2))]])
M_bad = np.diag([math.exp(0.5), math.exp(0.5), math.exp(-1.0), 1.0])
det_bad = float(np.linalg.det(M_bad))
symp_bad = float(np.max(np.abs(M_bad.T @ J2 @ M_bad - J2)))
print(f"      Non-symplectic control diag(e^0.5, e^0.5, e^-1, 1): det = {det_bad:.6f}, ||M^T J M - J|| = {symp_bad:.4f}")
check("control confirms det M = 1 is strictly weaker than symplectic M^T J M = J for N >= 2",
      abs(det_bad - 1.0) < 1e-12 and symp_bad > 0.5)


# ------------------------------------------------------------------ Part C
print("\nC. Recalibrated DESY5 & Pre-Committed 5-sigma P2 Concession Threshold")
# 5-sigma for 2 degrees of freedom (w0, wa):
p_5sig = 2.0 * (1.0 - 0.9999997133484281)  # two-sided 5-sigma p-value = 5.733e-7
dchi2_5sig = float(chi2.isf(p_5sig, df=2))
dG_5sig = dchi2_5sig / (2.0 * math.log(2.0))
# Typical DESI+CMB+SN Laplace MDL cost ~ 8.5 bits (area 15.5) or 7.4 bits (area 7.5)
net_5sig_155 = dG_5sig - 8.48
net_5sig_75 = dG_5sig - 7.43
# Recalibrated DESY5 (dchi2 = 13.5):
dG_desy5_recal = 13.5 / (2.0 * math.log(2.0))
net_desy5_recal = dG_desy5_recal - 8.48
print(f"      Recalibrated DESY5 (dchi2=13.5): dG = {dG_desy5_recal:.2f} bits, Net(15.5) = {net_desy5_recal:+.2f} bits (weak!)")
print(f"      Pre-committed 5-sigma bar (df=2): dchi2 = {dchi2_5sig:.2f}, dG = {dG_5sig:.2f} bits, Net(15.5) = {net_5sig_155:+.2f} bits, Net(7.5) = {net_5sig_75:+.2f} bits")
check("recalibrated DESY5 net MDL drops to weak +1.3 bits (consistent with Opus's +1.1 bits)",
      0.5 < net_desy5_recal < 2.5, f"{net_desy5_recal:+.2f} bits")
check("5-sigma concession bar clears K_MDL by > +12 bits regardless of prior (Bayes factor > 4000:1)",
      net_5sig_155 > 12.0 and net_5sig_75 > 12.0, f"net={net_5sig_155:+.2f} bits")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
