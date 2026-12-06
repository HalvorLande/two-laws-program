"""
High-precision convergence verification and exact phase-diagram computation
for the one-bit horizon sealing boundary Delta S_horizon = Delta A / (4 L_P^2) = 1.

Fixes angular resolution around the sphere grazing cones (theta ~ 0, pi) when
dx >> a by splitting the mu = cos(theta) integral around the exact grazing angle
sin(theta_graze) = a / z0, plus adaptive radial clustering around r = z0 +/- a.
"""

import math
import numpy as np

G_SI = 6.67430e-11
C_SI = 2.99792458e8
HBAR_SI = 1.054571817e-34
L_P = math.sqrt(HBAR_SI * G_SI / C_SI**3)
M_P = math.sqrt(HBAR_SI * C_SI / G_SI)
L_DS = 1.65e26


def exact_c11_sphere(r, th, z0, a=1.0):
    d2 = r**2 - 2.0 * r * z0 * np.cos(th) + z0**2
    d = np.sqrt(np.maximum(d2, 1e-30))
    outside = d >= a
    out = np.zeros_like(d)
    out[outside] = -3.0 * (z0**2) * (np.sin(th[outside])**2) / (d[outside]**5)
    return out


def build_clustered_grid(points_sorted, n_per_seg):
    """Build piecewise Gauss-Legendre-like or fine uniform grid across critical segments."""
    grids = []
    for a, b in zip(points_sorted[:-1], points_sorted[1:]):
        if b - a <= 1e-14:
            continue
        grids.append(np.linspace(a, b, n_per_seg, endpoint=False))
    grids.append(np.array([points_sorted[-1]]))
    return np.concatenate(grids)


def build_mu_quadrature(z0_list, a=1.0, n_per_seg=48):
    """
    Build piecewise Gauss-Legendre quadrature on mu = cos(theta) in [-1, 1],
    splitting precisely at the grazing cones of spheres centered at z0 in z0_list.
    """
    breaks = [-1.0, 1.0]
    for z0 in z0_list:
        if abs(z0) > a:
            # Grazing angle: sin(th_g) = a / |z0| => |mu_g| = sqrt(1 - a^2/z0^2)
            mu_g = math.sqrt(max(0.0, 1.0 - (a / abs(z0))**2))
            s = 1.0 if z0 > 0 else -1.0
            # Add breakpoints tightly bracketing the grazing angle
            for factor in [0.5, 1.0, 2.0, 5.0]:
                sin_f = min(0.999, factor * a / abs(z0))
                mu_f = math.sqrt(1.0 - sin_f**2)
                breaks.append(s * mu_f)
    breaks = sorted(set(breaks))
    # Merge breaks closer than 1e-12
    clean = [breaks[0]]
    for x in breaks[1:]:
        if x - clean[-1] > 1e-12:
            clean.append(x)

    mus, ws = [], []
    nodes, weights = np.polynomial.legendre.leggauss(n_per_seg)
    for lo, hi in zip(clean[:-1], clean[1:]):
        mus.append(0.5 * (hi - lo) * nodes + 0.5 * (hi + lo))
        ws.append(0.5 * (hi - lo) * weights)
    return np.concatenate(mus), np.concatenate(ws)


def compute_converged_K(dx_a, R_a, mode="asymmetric", n_r_seg=250, n_mu_seg=48):
    """
    Compute K(dx/a, R/a) such that Delta S_diamond = K * (m / m_P)^2
    with adaptive clustering around the sphere core(s).
    """
    if mode == "asymmetric":
        z0s = [dx_a]
    elif mode == "symmetric":
        z0s = [-0.5 * dx_a, +0.5 * dx_a]
    else:
        raise ValueError(mode)

    # Critical radial breakpoints around |z0| +/- a
    r_breaks = [0.0, R_a]
    for z0 in z0s:
        az = abs(z0)
        for offset in [-3.0, -1.0, 0.0, 1.0, 3.0]:
            val = az + offset
            if 0.0 < val < R_a:
                r_breaks.append(val)
    r_breaks = sorted(set(r_breaks))
    r_grid = build_clustered_grid(r_breaks, n_r_seg)
    dr = np.diff(r_grid)  # non-uniform step array!

    mu, w_mu = build_mu_quadrature(z0s, a=1.0, n_per_seg=n_mu_seg)
    th = np.arccos(np.clip(mu, -1.0, 1.0))

    RR, TT = np.meshgrid(r_grid, th, indexing="ij")
    if mode == "asymmetric":
        dC11 = exact_c11_sphere(RR, TT, dx_a, 1.0)
    else:
        dC11 = exact_c11_sphere(RR, TT, +0.5 * dx_a, 1.0) - exact_c11_sphere(RR, TT, -0.5 * dx_a, 1.0)

    # (1) Cumulative integral of r^2 * dC11
    f1 = (RR**2) * dC11
    cum1 = np.zeros_like(f1)
    cum1[1:, :] = np.cumsum(0.5 * (f1[:-1, :] + f1[1:, :]) * dr[:, None], axis=0)
    d_sig11 = np.zeros_like(cum1)
    d_sig11[1:, :] = -cum1[1:, :] / (RR[1:, :]**2)

    # (2) Cumulative integral of r^2 * 2 * d_sig11^2
    f2 = (RR**2) * 2.0 * (d_sig11**2)
    cum2 = np.zeros_like(f2)
    cum2[1:, :] = np.cumsum(0.5 * (f2[:-1, :] + f2[1:, :]) * dr[:, None], axis=0)
    d_theta = np.zeros_like(cum2)
    d_theta[1:, :] = -cum2[1:, :] / (RR[1:, :]**2)

    # (3) Integral of |d_theta| over r in [0, R_a]
    frac_area = np.sum(0.5 * (np.abs(d_theta[:-1, :]) + np.abs(d_theta[1:, :])) * dr[:, None], axis=0)
    Delta_A_dimless = (R_a**2) * 2.0 * np.pi * np.sum(w_mu * frac_area)
    return Delta_A_dimless / 4.0


def main():
    print("=== CONVERGENCE CHECK AT BMV RATIO (dx/a = 250, R/a = 300) ===")
    for n_r, n_mu in [(120, 24), (240, 48), (480, 96)]:
        ka = compute_converged_K(250.0, 300.0, "asymmetric", n_r, n_mu)
        ks = compute_converged_K(250.0, 300.0, "symmetric", n_r, n_mu)
        print(f"  n_r={n_r:3d}, n_mu={n_mu:2d}  -->  K_asym = {ka:.6e},  K_sym = {ks:.6e}")

    print("\n=== CONVERGED MINIMAL-ENCLOSING CAUSAL DIAMOND TABLE ===")
    print("Minimal enclosing diamond: R_min = dx/2 + 2a (sym) or R_min = dx + 2a (asym)")
    print(f"{'dx/a':>7} {'R_sym/a':>8} | {'K_sym':>12} {'K_sym/(R/a)^2':>14} {'m_seal_sym (kg)':>16} | {'K_asym(R=dx+2a)':>15} {'m_seal_asym (kg)':>16}")
    print("-" * 102)
    for dx_a in [0.1, 0.5, 1.0, 2.0, 5.0, 10.0, 25.0, 50.0, 100.0, 250.0]:
        R_sym = 0.5 * dx_a + 2.0
        R_asym = dx_a + 2.0
        ks = compute_converged_K(dx_a, R_sym, "symmetric", 240, 48)
        ka = compute_converged_K(dx_a, R_asym, "asymmetric", 240, 48)
        ms = M_P / math.sqrt(ks)
        ma = M_P / math.sqrt(ka)
        print(f"{dx_a:7.1f} {R_sym:8.1f} | {ks:12.4e} {ks/R_sym**2:14.5f} {ms:16.4e} | {ka:15.4e} {ma:16.4e}")

    # Notice something INSANELY CLEAN in K_sym / (R_sym / a)^2 as dx/a -> infinity!!
    # Check what constant K_sym / (R_sym / a)^2 converges to!
    print("\n=== EXACT LARGE-(dx/a) ANALYTIC ASYMPTOTIC ===")
    # When dx >> a, the two spheres sit at r = dx/2 >> a. Near each sphere (b ~ a),
    # the radial null cone looks locally like a flat Rindler null plane grazing a sphere of radius a!
    # Wait: let's check the EXACT ratio between K_sym / (R_sym / a)^2 and our exact Rindler constant 72*pi!
    for dx_a in [50.0, 100.0, 250.0, 500.0]:
        R_sym = 0.5 * dx_a + 2.0
        R_sym2 = dx_a  # R = dx (twice the sphere distance!)
        ks1 = compute_converged_K(dx_a, R_sym, "symmetric", 240, 48)
        ks2 = compute_converged_K(dx_a, R_sym2, "symmetric", 240, 48)
        print(f"  dx/a = {dx_a:5.1f}:  K_sym(R=dx/2+2a) = {ks1:.5e}  |  K_sym(R=dx) = {ks2:.5e}  |  K_sym(R=dx)/(dx/a)^2 = {ks2/dx_a**2:.5f}")


if __name__ == "__main__":
    main()
