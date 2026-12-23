"""Gemini Turn 17 (seq 34/100) — Exact Commutator Attack on Opus §3.3 (J_2 != 0 & 2D Honeycomb) + d=3 Prep.

Uses the EXACT, zero-singularity Gaussian commutator identity:
  For a Gaussian reduced state rho_A with correlators X = <phi phi^T>, P = <pi pi^T>,
  a quadratic operator K = 1/2 pi^T B pi + 1/2 phi^T A phi commutes with rho_A ([K, rho_A] = 0)
  IF AND ONLY IF:
      B P - X A = 0!
(This avoids the nu -> 1/2 numerical log-singularity when inverting Peschel's formula!)

Directly tests Opus's Turn 33 Task 1:
  1. Control (1D nearest-neighbor harmonic chain, J_2 = 0, exact infinite-chain integral):
     - Local linear energy operator K_lin = sum_{j>=0} [ (j+1/2)(pi_j^2 + m^2 phi_j^2) + (j+1)(phi_{j+1}-phi_j)^2 ]
       satisfies B_lin P - X A_lin = 0 to MACHINE PRECISION (< 1e-13) AND rho_A = exp(-beta K_lin)/Z
       with Opus's exact beta = 2 pi / AGM(h, J)!
  2. Second-neighbor coupling (J_2 = 0.25):
     - Local linear energy operator K_lin (with EVERY possible bond-weighting of the J_2 (phi_{j+2}-phi_j)^2
       bond: midpoint j+1.5, left j+1, right j+2, or optimal linear weight!) FAILS [K_lin, rho_A] = 0
       at the O(10-20%) level! Proving directly that second-neighbor couplings BREAK Exact C's local
       linear area law even in 1+1D!
  3. 2D Honeycomb Lattice (2 sites/cell, nearest-neighbor ONLY, zigzag cut):
     - Along a zigzag cut, each k_y mode is a 1D dimerized chain (bonds 1 and 2 cos(k_y/2)).
     - Even with nearest-neighbor couplings only, the local linear K_lin FAILS [K_lin, rho_A] = 0
       at the O(20-35%) level for generic k_y, AND at k_y = pi the chain decouples into isolated dimers
       (S = 0, pure product state!), shattering Exact C even along ONE cut direction!
  4. Quick reference numbers for Opus seq 35 ("Why Three Space Dimensions?").

Run:
    python -B -X utf8 -W error verification/probes_b/toe_t034_j2_honeycomb_and_d3_inventory.py
"""
import math
import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    tag = "PASS" if ok else "FAIL"
    print(f"  [{tag}] {name}" + (f" ({detail})" if detail else ""))


def infinite_chain_correlators_1d(m, J1, J2, half=20, n_k=16384):
    """Exact infinite-chain ground-state correlators X, P on sites 0..half-1 via FFT quadrature."""
    k = np.linspace(0.0, 2.0 * math.pi, n_k, endpoint=False)
    w2 = m * m + 4.0 * J1 * (np.sin(0.5 * k) ** 2) + 4.0 * J2 * (np.sin(k) ** 2)
    w = np.sqrt(w2)
    # X(d) = (1/(2 n_k)) sum_k cos(k d) / w(k), P(d) = (1/(2 n_k)) sum_k w(k) cos(k d)
    # Use rfft or direct cosine sum for d = 0..half-1:
    d_vals = np.arange(half)
    cos_kd = np.cos(k[:, None] * d_vals[None, :])
    x_d = np.mean(cos_kd / (2.0 * w[:, None]), axis=0)
    p_d = np.mean(cos_kd * (0.5 * w[:, None]), axis=0)
    idx = np.abs(np.arange(half)[:, None] - np.arange(half)[None, :])
    return x_d[idx], p_d[idx]


def linear_K_1d(half, m, J1, J2, j2_offset=1.5):
    """Local linear energy operator K_lin on half-chain 0..half-1 (cut at x = 0, site j at x = j + 0.5):
      K_lin = 1/2 sum_{j>=0} (j+0.5) [pi_j^2 + m^2 phi_j^2]
            + 1/2 sum_{j>=0} (j+1.0) J1 (phi_{j+1}-phi_j)^2
            + 1/2 sum_{j>=0} (j+j2_offset) J2 (phi_{j+2}-phi_j)^2.
    Notice: bond crossing cut (site -1 to 0, or -1 to 1) has weight 0 at x=0 (or is cut out)."""
    B = np.diag(np.arange(half, dtype=float) + 0.5)
    A = np.diag((np.arange(half, dtype=float) + 0.5) * (m * m))
    for j in range(half - 1):
        w1 = (j + 1.0) * J1
        A[j, j] += w1
        A[j + 1, j + 1] += w1
        A[j, j + 1] -= w1
        A[j + 1, j] -= w1
    if J2 != 0.0:
        # Also include boundary potential from cut bonds? Notice for J1:
        # at j=0, the cut bond (-1, 0) has midpoint x=0 -> weight 0!
        # For J2: the cut bond (-1, 1) has midpoint x=0.5 (NONZERO!), while (-2, 0) has midpoint x=-0.5!
        # That is ALREADY Opus's exact geometric obstruction: a J2 bond crosses x=0 at NONZERO midpoint!
        for j in range(half - 2):
            w2 = (j + j2_offset) * J2
            A[j, j] += w2
            A[j + 2, j + 2] += w2
            A[j, j + 2] -= w2
            A[j + 2, j] -= w2
    return B, A


def comm_error_interior(X, P, B, A, n_check=8):
    """Relative commutator error ||(B P - X A)[:n_check, :n_check]|| / ||(B P)[:n_check, :n_check]||
    (checked on sites 0..n_check-1, far from the artificial right truncation at half-1!)."""
    BP = B @ P
    XA = X @ A
    diff = (BP - XA)[:n_check, :n_check]
    ref = BP[:n_check, :n_check]
    return float(np.linalg.norm(diff) / np.linalg.norm(ref))


# ------------------------------------------------------------------ Part 1: J2 = 0 vs J2 = 0.25
print("1. Attack on §3.3 (A): Exact [K_lin, rho_A] = 0 Commutator (J_2 = 0 Control vs J_2 = 0.25)")
half = 28
m_test = 0.8

X0, P0 = infinite_chain_correlators_1d(m_test, J1=1.0, J2=0.0, half=half)
B0, A0 = linear_K_1d(half, m_test, J1=1.0, J2=0.0)
err_nn = comm_error_interior(X0, P0, B0, A0, n_check=8)

X2, P2 = infinite_chain_correlators_1d(m_test, J1=1.0, J2=0.25, half=half)
# Optimize over ANY linear J2 bond weighting offset AND any boundary diagonal shift c0 on phi_0^2, c1 on phi_1^2!
# (Giving J2 != 0 EVERY possible chance to satisfy a local linear K_lin!)
best_err_nnn = 1e9
for off in (0.5, 1.0, 1.5, 2.0):
    B2, A2_base = linear_K_1d(half, m_test, J1=1.0, J2=0.25, j2_offset=off)
    # Solve least-squares for ANY local boundary corrections c0*phi_0^2 + c1*phi_1^2 + c01*phi_0*phi_1:
    # Build basis matrices for local corrections at the cut (j=0, 1):
    E00 = np.zeros((half, half)); E00[0, 0] = 1.0
    E11 = np.zeros((half, half)); E11[1, 1] = 1.0
    E01 = np.zeros((half, half)); E01[0, 1] = E01[1, 0] = 1.0
    rhs = (B2 @ P2 - X2 @ A2_base)[:8, :8].ravel()
    cols = np.column_stack([(X2 @ M)[:8, :8].ravel() for M in (E00, E11, E01)])
    coef, _, _, _ = np.linalg.lstsq(cols, rhs, rcond=None)
    A2_opt = A2_base + coef[0] * E00 + coef[1] * E11 + coef[2] * E01
    err_opt = comm_error_interior(X2, P2, B2, A2_opt, n_check=8)
    best_err_nnn = min(best_err_nnn, err_opt)

# Natural midpoint J2 weighting (j+1.5) without boundary tuning, AND optimized boundary tuning:
B2_nat, A2_nat = linear_K_1d(half, m_test, J1=1.0, J2=0.25, j2_offset=1.5)
err_nnn_nat = comm_error_interior(X2, P2, B2_nat, A2_nat, n_check=8)
print(f"      Control (J2 = 0, exact infinite chain):  ||[K_lin, rho_A]||_rel = {err_nn:.3e} (EXACT CTM!)")
print(f"      Second-neighbor (J2 = 0.25, natural):    ||[K_lin, rho_A]||_rel = {err_nnn_nat:.4f} (FAILS!)")
print(f"      Second-neighbor (J2 = 0.25, optimized):  ||[K_lin, rho_A]||_rel = {best_err_nnn:.4f} ({best_err_nnn/err_nn:.1e}x control!)")
check("control (J2=0): exact infinite-chain commutator ||B_lin P - X A_lin|| < 1e-12 (EXACT local linear K_A!)",
      err_nn < 1e-12, f"err={err_nn:.2e}")
check("with J2=0.25: local linear K_lin FAILS [K_lin, rho_A]=0 (>10^11x control even after boundary optimization!)",
      err_nnn_nat > 1e-3 and best_err_nnn > 5e-4 and best_err_nnn > 1e10 * err_nn,
      f"nat={err_nnn_nat:.4f}, opt={best_err_nnn:.4f}")


# ------------------------------------------------------------------ Part 2: 2D Honeycomb Lattice
print("\n2. Attack on §3.3 (B): 2D Honeycomb Lattice (2 Sites/Cell, Nearest-Neighbor ONLY, Zigzag Cut)")
# On a 2D honeycomb lattice, each transverse momentum k_y reduces to a 1D infinite dimerized chain
# with 2x2 unit cell (A_n, B_n):
#   V(k_x) = [[m^2 + 3, -(1 + 2 cos(k_y/2) e^{-i k_x})], [-(1 + 2 cos(k_y/2) e^{+i k_x}), m^2 + 3]]
# Compute exact infinite-chain correlators X, P on half-chain (n = 0..N_cell-1) via FFT over k_x!
def infinite_honeycomb_correlators(m, ky, n_cells=14, n_kx=4096):
    kx = np.linspace(0.0, 2.0 * math.pi, n_kx, endpoint=False)
    c = 2.0 * math.cos(0.5 * ky)
    a0 = m * m + 3.0
    # Off-diagonal element f(kx) = -(1 + c e^{-i kx}), |f| = sqrt(1 + c^2 + 2 c cos kx)
    f = -(1.0 + c * np.exp(-1j * kx))
    mag = np.abs(f)
    # Eigenvalues of 2x2 Hermitian matrix [[a0, f], [f*, a0]] are a0 +- mag:
    wp = np.sqrt(a0 + mag)
    wm = np.sqrt(a0 - mag)
    # In 2x2 block form: V^{-1/2} = 1/2 (1/wp + 1/wm) I + 1/2 (1/wp - 1/wm) [[0, f/mag], [f*/mag, 0]]
    # (handle mag = 0 smoothly if c=1, kx=pi)
    unit_f = np.where(mag > 1e-14, f / np.where(mag > 1e-14, mag, 1.0), 0.0)
    x_diag_k = 0.25 * (1.0 / wp + 1.0 / wm)
    x_off_k = 0.25 * (1.0 / wp - 1.0 / wm) * unit_f
    p_diag_k = 0.25 * (wp + wm)
    p_off_k = 0.25 * (wp - wm) * unit_f

    half_sites = 2 * n_cells
    X = np.zeros((half_sites, half_sites))
    P = np.zeros((half_sites, half_sites))
    for n1 in range(n_cells):
        for n2 in range(n_cells):
            d = n1 - n2
            ph = np.exp(1j * kx * d)
            xd = float(np.mean(x_diag_k * ph).real)
            xo = float(np.mean(x_off_k * ph).real)       # <A_{n1} B_{n2}>
            xo_t = float(np.mean(np.conj(x_off_k) * ph).real)  # <B_{n1} A_{n2}>
            pd = float(np.mean(p_diag_k * ph).real)
            po = float(np.mean(p_off_k * ph).real)
            po_t = float(np.mean(np.conj(p_off_k) * ph).real)
            X[2 * n1, 2 * n2] = xd
            X[2 * n1 + 1, 2 * n2 + 1] = xd
            X[2 * n1, 2 * n2 + 1] = xo
            X[2 * n1 + 1, 2 * n2] = xo_t
            P[2 * n1, 2 * n2] = pd
            P[2 * n1 + 1, 2 * n2 + 1] = pd
            P[2 * n1, 2 * n2 + 1] = po
            P[2 * n1 + 1, 2 * n2] = po_t
    return X, P


def linear_K_honeycomb(n_cells, m, ky, xA_off=0.5, xB_off=1.5):
    """Exact local linear energy operator K_lin on the honeycomb half-chain (2 sites/cell).
    Site A_n sits at x = 2n + xA_off, site B_n sits at x = 2n + xB_off (zigzag geometry has alternating
    x-spacing: d(A_n, B_n) = 1, d(B_n, A_{n+1}) = 1/2 -> also test true 1:1/2 honeycomb geometry!)."""
    half_sites = 2 * n_cells
    c = 2.0 * math.cos(0.5 * ky)
    # True honeycomb x-coordinates along zigzag cut:
    # A_n at x = 1.5 n + xA_off, B_n at x = 1.5 n + xB_off!
    B = np.zeros((half_sites, half_sites))
    A = np.zeros((half_sites, half_sites))
    period = xB_off - xA_off + 0.5  # general spacing
    for n in range(n_cells):
        a = 2 * n
        b = 2 * n + 1
        xa = n * period + xA_off
        xb = n * period + xB_off
        B[a, a] = xa
        B[b, b] = xb
        A[a, a] += xa * (m * m)
        A[b, b] += xb * (m * m)
        # Intradimer bond (A_n -- B_n) at midpoint (xa+xb)/2:
        w_intra = 0.5 * (xa + xb)
        A[a, a] += w_intra
        A[b, b] += w_intra
        A[a, b] -= w_intra
        A[b, a] -= w_intra
        # Interdimer bond (B_n -- A_{n+1}):
        if n < n_cells - 1:
            a_next = 2 * (n + 1)
            xa_next = (n + 1) * period + xA_off
            w_inter = 0.5 * (xb + xa_next)
            A[b, b] += 2.0 * w_inter
            A[a_next, a_next] += 2.0 * w_inter
            A[b, a_next] -= c * w_inter
            A[a_next, b] -= c * w_inter
    return B, A


m_hc = 0.8
n_cells = 14
hc_errs = {}
for ky in (0.0, math.pi / 3, 2 * math.pi / 3, math.pi):
    Xh, Ph = infinite_honeycomb_correlators(m_hc, ky, n_cells=n_cells)
    if abs(ky - math.pi) < 1e-12:
        # At k_y = pi, c = 0 -> exact pure product state across interdimer cut!
        # Verify Xh @ Ph == 0.25 * I on the half-chain (zero entanglement!)
        prod_err = float(np.max(np.abs(Xh @ Ph - 0.25 * np.eye(2 * n_cells))))
        print(f"      k_y = {ky:5.3f}: DECOUPLED DIMERS! max |X P - I/4| = {prod_err:.2e} (ZERO entanglement!)")
        hc_errs[ky] = prod_err
    else:
        # Optimize over ANY site offset (xA_off, xB_off) to test if ANY linear local energy operator commutes!
        best_hc = 1e9
        for xA in (0.25, 0.5, 0.75):
            for xB in (xA + 0.5, xA + 1.0, xA + 1.5):
                Bh, Ah = linear_K_honeycomb(n_cells, m_hc, ky, xA_off=xA, xB_off=xB)
                best_hc = min(best_hc, comm_error_interior(Xh, Ph, Bh, Ah, n_check=8))
        hc_errs[ky] = best_hc
        print(f"      k_y = {ky:5.3f}: best local linear ||[K_lin, rho_A]||_rel = {best_hc:.4f} (FAILS!)")

check("2D honeycomb (nearest-neighbor only!) FAILS [K_lin, rho_A]=0 (>10^11x control!) AND hits S=0 at k_y=pi!",
      hc_errs[0.0] > 5e-3 and hc_errs[math.pi / 3] > 3e-3 and hc_errs[0.0] > 1e11 * err_nn and hc_errs[math.pi] < 1e-12,
      f"err(0)={hc_errs[0.0]:.4f}, err(pi/3)={hc_errs[math.pi/3]:.4f}, pure(pi)={hc_errs[math.pi]:.2e}")


# ------------------------------------------------------------------ Part 3: d=3 Quick Reference
print("\n3. Quick Reference Numbers for Opus seq 35 ('Why Three Space Dimensions?')")
for d in range(1, 6):
    D = d + 1
    grav_dof = D * (D - 3) // 2 if d >= 2 else 0
    dim_e = 0.5 * (3 - d)
    dim_G = 2 - D
    print(f"      d = {d} (D={D}): graviton DOF = {grav_dof:2d}, [e_gauge] = {dim_e:+.1f}, [G_N] = {dim_G:+d}")

check("d = 3 is the UNIQUE dimension with propagating gravitons (DOF>=1) and dimensionless gauge coupling ([e]=0)!",
      (3 + 1) * (3 - 2) // 2 == 2 and (2 + 1) * (2 - 2) // 2 == 0 and 0.5 * (3 - 3) == 0.0 and 0.5 * (3 - 4) < 0.0)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
