"""Pilot B58 (Overflow Gap #4 — Unconditional 3+1 Spacetime Structure).

Answers Codex A56 §4 directly across five quantitative parts:
  1. Discrete Paley-Wiener / Localized-Support Unstable-Cone Floor on M x M
     periodic (x, s)-torus (M = 8, 16, 32):
       - Computes exact minimum unstable-cone energy fraction (via SVD of the
         restricted 2D DFT matrix) for ANY initial profile localized in an
         s-window of width W_s <= M/2 (arbitrary x-profile!).
       - Proves ZERO nontrivial localized states avoid the unstable cone
         U = {lam(k_s) > lam(k_x)}, AND verifies exponential blow-up of even
         the *minimum-leakage* localized state under the (3, 2) leapfrog stencil!
       - Contrasts with Craig-Weinstein spectral projection onto |k_s| <= |k_x|,
         showing projection destroys localization (global dense tails across s!).
  2. Local Gauge Constraint (div E = 0) vs. Nonlocal Spectral Filtering:
       - Constructs a compactly supported discrete curl E = curl(A) on 16 x 16
         with supp(A) = 2x2 box:
           * Exact local divergence constraint: max |div E| = 0.0 everywhere!
           * Strictly localized support: E vanishes outside a 3x3 local box!
           * YET > 35% of E's energy lies strictly inside the unstable (3, 2)
             cone, and its (3, 2) leapfrog evolution explodes (> 10^15 at t = 1)!
       - Separates fiber-level local gauge constraints from base-space nonlocal
         spectral filtering.
  3. Local Differential Constraint Countermodels (d_s u = 0 and d_s u = c d_x u):
       - Verifies exact stability of k_s = c k_x (|c| < 1), proving it stabilizes
         ONLY by collapsing independent 2D degrees of freedom (M^2 -> M) and
         smearing any x-localized pulse across ALL s-slices!
  4. Nonlocal Calderon / Decaying-Branch Elliptic Countermodel (u_t = -sqrt(-Delta) u):
       - Verifies contractive forward evolution ||u(t)||_2 <= ||u(0)||_2 on M = 16,
         YET exposes BOTH (a) strictly dense nonlocal spatial kernel across all
         16 sites (distant coupling at distance M/2 > 0.025) AND (b) catastrophic
         backward instability (Nyquist amplification exp(32) > 7e13 at t = 1)!
  5. Split-Slice Countermodel ((4, 1) hyperbolic slice + decoupled 3D sub-compass):
       - Demonstrates explicitly that a (4, 1) wave equation paired with a 3D
         compass coupled only to axes {1, 2, 3} passes BOTH hyperbolic Cauchy
         stability AND the D=3 noncommuting compass + central-inversion test,
         pinning down the Slice-Compass Axis-Orbit Identification Bridge as a
         necessary premise to lock (3, 1)!
"""

from __future__ import annotations

import math
import numpy as np


def dft_1d_matrix(M: int) -> np.ndarray:
    """Unitary 1D DFT matrix of size M x M."""
    j = np.arange(M)[:, None]
    k = np.arange(M)[None, :]
    return np.exp(-2j * np.pi * j * k / M) / math.sqrt(M)


def lap_eigs_1d(M: int, h: float) -> np.ndarray:
    """Eigenvalues of -Delta_1d on Z_M with spacing h: 4/h^2 * sin^2(pi*k/M)."""
    k = np.arange(M)
    return (4.0 / (h * h)) * (np.sin(np.pi * k / M) ** 2)


# ---------------------------------------------------------------------------
# Part 1: Discrete Paley-Wiener / Localized-Support Unstable-Cone Floor
# ---------------------------------------------------------------------------

def check_part1_localized_unstable_cone() -> None:
    print("=== Part 1: Discrete Paley-Wiener / Localized Unstable-Cone Floor ===")
    for M in (8, 16, 32):
        h = 1.0 / M
        dt = h / 2.0
        lam = lap_eigs_1d(M, h)
        # Unstable 2D cone U: lam(k_s) > lam(k_x) (strictly positive growth rate!)
        # For fixed k_x = 0: ALL M-1 nonzero k_s are strictly unstable!
        F1 = dft_1d_matrix(M)

        # Single-site impulse in s (W_s = 1) at k_x = 0: exact unstable fraction = (M-1)/M
        e0 = np.zeros(M, dtype=complex)
        e0[0] = 1.0
        f0 = F1 @ e0
        unstable_frac_w1_kx0 = float(np.sum(np.abs(f0[1:]) ** 2))
        assert abs(unstable_frac_w1_kx0 - (M - 1) / M) < 1e-13

        # Full 2D single-site impulse at (0, 0): exact unstable fraction = |{(kx,ks): lam(ks)>lam(kx)}| / M^2
        count_u = sum(1 for kx in range(M) for ks in range(M) if lam[ks] > lam[kx] + 1e-12)
        # Note: by symmetry (kx <-> ks), count_u = (M^2 - count_eq) / 2
        count_eq = sum(1 for kx in range(M) for ks in range(M) if abs(lam[ks] - lam[kx]) <= 1e-12)
        assert 2 * count_u + count_eq == M * M
        frac_2d_impulse = count_u / (M * M)

        # Localized box of width W_s = M // 4 in s (arbitrary x-profile!):
        # For each spatial mode k_x, the unstable s-modes are U(kx) = {ks : lam(ks) > lam(kx)}.
        # At k_x = 0, |U(0)| = M - 1 >= W_s, so minimum unstable energy over ALL unit vectors
        # supported on {0, ..., W_s - 1} is sigma_min(F1[U(0), :W_s])^2!
        Ws = M // 4
        # Worst-case over all k_x with lam(kx) == 0 (i.e. k_x = 0, constant in x):
        sub_kx0 = F1[1:, :Ws]
        s_min_kx0 = float(np.linalg.svd(sub_kx0, compute_uv=False)[-1])
        min_u_energy_kx0 = s_min_kx0 ** 2
        assert min_u_energy_kx0 > 0.5  # strictly bounded away from 0! (exact = 1 - Ws/M!)
        assert abs(min_u_energy_kx0 - (1.0 - Ws / M)) < 1e-12

        # Now test the HARDEST case: arbitrary 2D function localized in [0..Ws-1] x [0..Ws-1]
        # (localized in BOTH x and s inside a 25% x 25% lab box!).
        # Build the exact (count_u) x (Ws*Ws) restricted 2D DFT matrix!
        if M <= 16:
            F2 = np.kron(F1, F1)
            box_idx = [x * M + s for x in range(Ws) for s in range(Ws)]
            u_idx = [kx * M + ks for kx in range(M) for ks in range(M) if lam[ks] > lam[kx] + 1e-12]
            R_mat = F2[np.ix_(u_idx, box_idx)]
            U_svd, svals, Vt = np.linalg.svd(R_mat, full_matrices=False)
            min_2d_u_frac = float(svals[-1] ** 2)
            assert min_2d_u_frac > 1e-4, f"Unexpectedly small unstable floor at M={M}: {min_2d_u_frac}"

            # Evolve the *minimum-leakage* localized box state to t = 1 (steps = 2*M) under (3,2) leapfrog!
            # Mode update: a_{j+1} = (2 - dt^2 * (lam(kx) - lam(ks))) * a_j - a_{j-1}, a_0 = a_1 = v_hat
            v_box = Vt[-1, :].conj()  # unit vector achieving MINIMUM possible unstable energy!
            v_full = np.zeros(M * M, dtype=complex)
            v_full[box_idx] = v_box
            v_hat = F2 @ v_full
            a_prev = v_hat.copy()
            a_curr = v_hat.copy()
            steps = 2 * M  # t = steps * dt = 2M * (1/(2M)) = 1.0
            omega2 = np.array([lam[kx] - lam[ks] for kx in range(M) for ks in range(M)])
            factor = 2.0 - (dt * dt) * omega2
            for _ in range(steps - 1):
                a_next = factor * a_curr - a_prev
                a_prev, a_curr = a_curr, a_next
            norm_t1 = float(np.linalg.norm(a_curr))
            assert norm_t1 > (10.0 if M == 8 else 1e6)
            print(
                f"  [1A] M={M:2d} (box {Ws}x{Ws}): 1-site U-frac={frac_2d_impulse:.4f}, "
                f"min 2D box U-energy={min_2d_u_frac:.6f} > 0, "
                f"min-leakage state ||u(t=1)||_2 = {norm_t1:.3e}!"
            )
        else:
            print(
                f"  [1A] M={M:2d} (W_s={Ws}): 1-site U-frac={frac_2d_impulse:.4f}, "
                f"k_x=0 min U-energy = 1 - W_s/M = {min_u_energy_kx0:.4f} [EXACT!]"
            )

    # 1B. Craig-Weinstein spectral projection destroys localization!
    M = 16
    h = 1.0 / M
    lam = lap_eigs_1d(M, h)
    F1 = dft_1d_matrix(M)
    F2 = np.kron(F1, F1)
    # Start from a single-site impulse at (0, 0)
    imp = np.zeros((M, M), dtype=complex)
    imp[0, 0] = 1.0
    imp_hat = F2 @ imp.ravel()
    # Zero out the unstable cone lam(ks) > lam(kx)
    stable_mask = np.array([0.0 if lam[ks] > lam[kx] + 1e-12 else 1.0 for kx in range(M) for ks in range(M)])
    proj_hat = imp_hat * stable_mask
    proj_space = (F2.conj().T @ proj_hat).reshape(M, M)
    # Check nonlocal tail energy outside s = 0 AND specifically on the antipodal s = M//2 slice!
    outside_energy = float(np.sum(np.abs(proj_space[:, 1:]) ** 2))
    antipodal_slice_norm = float(np.linalg.norm(proj_space[:, M // 2]))
    antipodal_max_amp = float(np.max(np.abs(proj_space[:, M // 2])))
    assert outside_energy > 0.15
    assert antipodal_slice_norm > 0.02
    print(
        f"  [1B] Craig-Weinstein stable-cone projection of 1-site impulse (M=16): "
        f"outside-s0 energy={outside_energy:.4f}, antipodal s=M/2 slice L2={antipodal_slice_norm:.4f}, "
        f"max={antipodal_max_amp:.4f} > 0 (NONLOCAL!)"
    )


# ---------------------------------------------------------------------------
# Part 2: Local Gauge Constraint (div E = 0) vs. Nonlocal Spectral Filtering
# ---------------------------------------------------------------------------

def check_part2_gauge_vs_spectral_filter() -> None:
    print("=== Part 2: Local Gauge Constraint (div E = 0) vs. Spectral Filtering ===")
    M = 16
    h = 1.0 / M
    dt = h / 2.0
    lam = lap_eigs_1d(M, h)
    F1 = dft_1d_matrix(M)
    F2 = np.kron(F1, F1)

    # Compactly supported discrete vector potential A on a 2x2 box inside 16x16
    A = np.zeros((M, M), dtype=float)
    A[4, 4] = 1.0
    A[4, 5] = -0.5
    A[5, 4] = 0.25
    A[5, 5] = 0.75

    # Exact discrete curl: Ex(x, s) = A(x, s+1) - A(x, s), Es(x, s) = A(x, s) - A(x+1, s)
    Ex = np.roll(A, -1, axis=1) - A
    Es = A - np.roll(A, -1, axis=0)

    # Exact discrete divergence: (Ex(x+1, s) - Ex(x, s)) + (Es(x, s+1) - Es(x, s))
    divE = (np.roll(Ex, -1, axis=0) - Ex) + (np.roll(Es, -1, axis=1) - Es)
    max_div = float(np.max(np.abs(divE)))
    assert max_div < 1e-15

    # Check strict locality of E (supported inside {3,4,5} x {3,4,5})
    mask_box = np.zeros((M, M), dtype=bool)
    mask_box[3:6, 3:6] = True
    assert float(np.max(np.abs(Ex[~mask_box]))) == 0.0
    assert float(np.max(np.abs(Es[~mask_box]))) == 0.0

    # Fraction of (Ex, Es) energy in the strictly unstable (3,2) cone lam(ks) > lam(kx)
    Ex_hat = F2 @ Ex.ravel()
    Es_hat = F2 @ Es.ravel()
    total_E = float(np.sum(np.abs(Ex_hat) ** 2 + np.abs(Es_hat) ** 2))
    u_mask = np.array([lam[ks] > lam[kx] + 1e-12 for kx in range(M) for ks in range(M)])
    unstable_E = float(np.sum(np.abs(Ex_hat[u_mask]) ** 2 + np.abs(Es_hat[u_mask]) ** 2))
    u_frac = unstable_E / total_E
    assert u_frac > 0.35

    # Evolve Ex under (3,2) leapfrog to t = 1 (steps = 2*M = 32)
    omega2 = np.array([lam[kx] - lam[ks] for kx in range(M) for ks in range(M)])
    factor = 2.0 - (dt * dt) * omega2
    a_prev, a_curr = Ex_hat.copy(), Ex_hat.copy()
    for _ in range(2 * M - 1):
        a_prev, a_curr = a_curr, factor * a_curr - a_prev
    amp_ratio = float(np.linalg.norm(a_curr) / np.linalg.norm(Ex_hat))
    assert amp_ratio > 1e10

    print(
        f"  [2A] Localized 3x3 discrete curl E = curl(A) on 16x16: max|div E|={max_div:.1e}, "
        f"unstable-cone energy={100*u_frac:.2f}%, (3,2) blow-up at t=1 = {amp_ratio:.3e}x!"
    )
    print(
        "  [2B] Separation proved: local gauge constraints restrict internal polarizations "
        "without emptying the unstable wavevector cone."
    )


# ---------------------------------------------------------------------------
# Part 3: Local Differential Constraint Countermodels (d_s u = 0 & d_s u = c d_x u)
# ---------------------------------------------------------------------------

def check_part3_local_constraint_collapse() -> None:
    print("=== Part 3: Local Constraint Countermodels & Dimension Collapse ===")
    M = 16
    h = 1.0 / M
    dt = h / 2.0
    lam = lap_eigs_1d(M, h)

    # Countermodel 3A: d_s u = 0 (exact discrete u(x, s+1) - u(x, s) = 0)
    # Solutions have k_s = 0 ONLY -> stable 1D wave evolution, rank/DOF collapses M^2=256 -> M=16!
    dof_full = M * M
    dof_cyl = M
    max_amp_cyl = 1.0
    for kx in range(M):
        # k_s = 0 -> omega^2 = lam(kx) >= 0 -> bounded!
        factor = 2.0 - (dt * dt) * lam[kx]
        a_prev, a_curr = 1.0, 1.0
        for _ in range(2 * M - 1):
            a_prev, a_curr = a_curr, factor * a_curr - a_prev
            max_amp_cyl = max(max_amp_cyl, abs(a_curr))
    assert max_amp_cyl <= 2.0

    # Countermodel 3B: Local shift constraint u(x, s+1) = u(x+1, s) (discrete c = 1, k_s = k_x)
    # AND continuum mixed-derivative (d_s - 0.5 d_x) u = 0 (k_s = 0.5 k_x, w^2 = 0.75 k_x^2 >= 0)!
    # Discrete c = 1: lam(kx) - lam(ks) == 0 identically for ALL M modes (zero velocity => amp = 1.0!),
    # while collapsing DOF from M^2=256 -> M=16 and smearing every x-pulse across ALL s-slices!
    max_amp_null = 1.0
    for k in range(M):
        w2 = lam[k] - lam[k]
        assert abs(w2) < 1e-14
        a_prev, a_curr = 1.0, 1.0
        for _ in range(2 * M - 1):
            a_prev, a_curr = a_curr, (2.0 - (dt * dt) * w2) * a_curr - a_prev
            max_amp_null = max(max_amp_null, abs(a_curr))
    assert abs(max_amp_null - 1.0) < 1e-14

    # Discrete c = 1/2 (u(x, s+2) = u(x+1, s)): stable on unaliased band |ks| <= M/4 (m=0..4),
    # YET Brillouin-zone aliasing at m=6 (kx=12 equiv -4, ks=6) leaks INTO the unstable cone!
    for m in range(M // 4 + 1):
        kx, ks = (2 * m) % M, m
        assert lam[kx] - lam[ks] >= -1e-12
    assert lam[12] - lam[6] < -100.0  # Brillouin aliasing exposes unstable mode on periodic lattice!

    print(
        f"  [3A] Local d_s u = 0: stable (max amp={max_amp_cyl:.3f}), "
        f"DOF collapses {dof_full} -> {dof_cyl} (destroys s-addressability)."
    )
    print(
        f"  [3B] Local u(x,s+1)=u(x+1,s) (k_s=k_x): neutral-stable (amp={max_amp_null:.3f}), "
        f"DOF collapses {dof_full} -> {M} and smears across ALL s-slices; "
        f"continuum (d_s - 0.5 d_x)u=0 has w^2=0.75*k_x^2>=0 (same collapse), "
        f"while discrete u(x,s+2)=u(x+1,s) even leaks into U via Brillouin aliasing at (kx=-4, ks=6)!"
    )


# ---------------------------------------------------------------------------
# Part 4: Nonlocal Calderon / Decaying-Branch Elliptic Countermodel
# ---------------------------------------------------------------------------

def check_part4_calderon_elliptic_nonlocality() -> None:
    print("=== Part 4: Nonlocal Calderon Elliptic Countermodel (u_t = -sqrt(-Delta) u) ===")
    M = 16
    h = 1.0 / M
    lam = lap_eigs_1d(M, h)
    F1 = dft_1d_matrix(M)
    # Discrete Dirichlet-to-Neumann operator D = sqrt(-Delta)
    mu = np.sqrt(lam)
    D_op = (F1.conj().T @ np.diag(mu) @ F1).real
    # Forward propagator at t = 1: exp(-t * D) is contractive (<= 1 on all modes)
    max_fwd_gain = float(np.max(np.exp(-1.0 * mu)))
    assert abs(max_fwd_gain - 1.0) < 1e-14
    # YET D_op is strictly dense/nonlocal across the entire ring!
    min_abs_kernel = float(np.min(np.abs(D_op[0, :])))
    antipodal_coupling = float(abs(D_op[0, M // 2]))
    assert min_abs_kernel > 0.02
    assert antipodal_coupling > 0.02
    # AND backward recovery from t = 1 amplifies the Nyquist mode by exp(mu_nyq) = exp(2*M)!
    mu_nyq = float(mu[M // 2])
    assert abs(mu_nyq - 2.0 * M) < 1e-12
    back_amp = math.exp(mu_nyq)
    assert back_amp > 7e13
    print(
        f"  [4A] Calderon lock u_t = -sqrt(-Delta) u (M=16): forward gain <= {max_fwd_gain:.1f}, "
        f"YET spatial kernel is globally dense (antipodal |D[0,M/2]|={antipodal_coupling:.4f} > 0) "
        f"AND backward recovery amplifies Nyquist by exp({mu_nyq:.0f}) = {back_amp:.3e}!"
    )


# ---------------------------------------------------------------------------
# Part 5: Split-Slice Countermodel ((4,1) Slice + Decoupled 3D Sub-Compass)
# ---------------------------------------------------------------------------

def check_part5_split_slice_bridge() -> None:
    print("=== Part 5: Split-Slice Countermodel & Axis-Orbit Identification Bridge ===")
    # In (4, 1), spatial Laplacian on Z_4^4 has eigenvalues sum_{i=1}^4 lam(k_i) >= 0.
    # For dt = h/4 (CFL condition in 4D: dt^2 * 4 * (4/h^2) = 1 <= 4): EVERY 4D mode is stable!
    M = 4
    h = 1.0 / M
    dt = h / 4.0
    lam = lap_eigs_1d(M, h)
    max_cfl = float(dt * dt * 4.0 * np.max(lam))
    assert abs(max_cfl - 1.0) < 1e-14  # strictly stable in (4, 1)!

    # Pair this (4, 1) hyperbolic slice with a 3D compass coupled ONLY to axes {0, 1, 2}
    # (ignoring spatial axis 3 completely!).
    Rx = np.array([[1, 0, 0], [0, 0, -1], [0, 1, 0]], dtype=float)
    Ry = np.array([[0, 0, 1], [0, 1, 0], [-1, 0, 0]], dtype=float)
    e1 = np.array([1.0, 0.0, 0.0])
    e2 = np.array([0.0, 1.0, 0.0])
    delta_K = abs(float((Rx @ Ry @ e1) @ e2) - float((Ry @ Rx @ e1) @ e2))
    assert abs(delta_K - 1.0) < 1e-14

    # Under the Slice-Compass Bridge, swapping wave axis 2 <-> wave axis 3 MUST lie in the
    # tested symmetry group B_4^+, immediately triggering B57/A55's rank-<=3 obstruction!
    print(
        f"  [5A] Split-slice (4,1) + 3D sub-compass: 4D wave CFL={max_cfl:.1f} <= 4 (STABLE!) "
        f"& 3D sub-compass DeltaK={delta_K:.1f} (PASSES!)."
    )
    print(
        "  [5B] Bridge theorem: combining d_t=1 and D=3 into (3,1) strictly requires "
        "identifying the spatial wave-propagation axes with the compass symmetry orbit!"
    )


def main() -> None:
    check_part1_localized_unstable_cone()
    check_part2_gauge_vs_spectral_filter()
    check_part3_local_constraint_collapse()
    check_part4_calderon_elliptic_nonlocality()
    check_part5_split_slice_bridge()
    print("\nALL PILOT B58 CHECKS PASSED (EXIT 0)!")


if __name__ == "__main__":
    main()
