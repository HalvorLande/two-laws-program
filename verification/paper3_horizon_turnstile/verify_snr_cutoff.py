"""
Verify the exact physical mechanism that eliminates the R -> infinity
Raychaudhuri lensing divergence and uniquely selects the minimal enclosing
causal diamond R = R_min = max(a, dx):

  1. Finite integrated shear-energy flux E_shear as R -> oo (no R^2 blowup).
  2. Heisenberg diffraction cancellation of BOTH R and a for any passive probe
     measuring the grazing lensing deflection alpha = 4 G m / (c^2 a).
  3. Quantum vacuum metric noise floor delta h_vac(R) ~ L_P / R on a causal
     diamond of radius R: SNR^2(R) = (Delta h(R) / delta h_vac(R))^2 strictly
     DECREASES with R, attaining its unique global maximum at R = R_min!
  4. Exact numerical comparison across proton, macromolecule, BMV, Planck-mass,
     and dust-grain superpositions.
"""

import math
import sympy as sp

G_SI = 6.67430e-11
C_SI = 2.99792458e8
HBAR_SI = 1.054571817e-34
L_P = math.sqrt(HBAR_SI * G_SI / C_SI**3)
M_P = math.sqrt(HBAR_SI * C_SI / G_SI)
L_DS = 1.65e26


def verify_symbolic_identities():
    G, m, c, hbar, a, dx, R, E_p = sp.symbols("G m c hbar a dx R E_p", positive=True)
    L_p = sp.sqrt(hbar * G / c**3)
    m_p = sp.sqrt(hbar * c / G)

    print("=== 1. HEISENBERG DIFFRACTION CANCELLATION OF (a, R) ===")
    alpha = 4 * G * m / (c**2 * a)          # lensing angle at grazing aperture a
    theta_diff = hbar * c / (E_p * a)       # diffraction limit of probe through aperture a
    # Transverse displacement at distance R: delta_b = alpha * R; diffraction width: w = theta_diff * R
    snr_probe = sp.simplify((alpha * R) / (theta_diff * R))
    print("Probe SNR = (alpha * R) / (theta_diff * R) =", snr_probe)
    # Substitute passive probe bound E_p = m * c^2:
    snr_passive = sp.simplify(snr_probe.subs(E_p, m * c**2) / (m / m_p)**2)
    print("For passive probe (E_p = m c^2): SNR = ", snr_passive, "* (m / m_P)^2  (R and a CANCEL IDENTICALLY!)")

    print("\n=== 2. VACUUM METRIC NOISE SNR ON CAUSAL DIAMOND OF RADIUS R ===")
    dh_vac = L_p / R                        # irreducible vacuum metric strain noise at scale R
    dh_dip = G * m * dx / (c**2 * R**2)     # differential dipole potential at radius R >= max(a, dx)
    dh_quad = G * m * dx**2 / (c**2 * R**3) # differential quadrupole strain at radius R >= max(a, dx)

    snr2_dip = sp.simplify((dh_dip / dh_vac)**2)
    snr2_quad = sp.simplify((dh_quad / dh_vac)**2)
    print("SNR_dip^2(R)  =", sp.simplify(snr2_dip / ((m / m_p)**2 * (dx / R)**2)), "* (m/m_P)^2 * (dx/R)^2")
    print("SNR_quad^2(R) =", sp.simplify(snr2_quad / ((m / m_p)**2 * (dx / R)**4)), "* (m/m_P)^2 * (dx/R)^4")
    print("d/dR SNR_dip^2(R)  =", sp.diff(snr2_dip, R), " (< 0 strictly for all R > 0!)")
    print("d/dR SNR_quad^2(R) =", sp.diff(snr2_quad, R), " (< 0 strictly for all R > 0!)")

    print("\n=== 3. FINITE INTEGRATED SHEAR-ENERGY FLUX AS R -> INFINITY ===")
    z0, r = sp.symbols("z0 r", positive=True)
    # For r > z0, sigma(r) = sigma_0 * (z0 / r)^2, so r^2 * sigma^2 = sigma_0^2 * z0^4 / r^2
    radial_int = sp.integrate(z0**4 / r**2, (r, z0, R))
    print("int_{z0}^R r^2 (z0/r)^4 dr =", sp.simplify(radial_int))
    print("Limit R -> oo:             ", sp.limit(radial_int, R, sp.oo), "(STRICTLY FINITE!)")


def print_phase_table():
    print("\n=== 4. UNIFIED EXPERIMENTAL COMPARISON (EXACT SUPREMUM AT R = R_min = max(a, dx)) ===")
    benchmarks = [
        ("Proton interferometer",     1.6726e-27, 8.4e-16, 1.0e-2,  1.0e-2),
        ("Macromolecule (10^4 amu)",  1.66e-23,   2.0e-9,  1.0e-7,  1.0e-2),
        ("BMV micro-diamond (2017)",  1.0e-14,    1.0e-6,  2.5e-4,  2.0),
        ("Heavy nanosphere (1 ng)",   1.0e-12,    5.0e-6,  1.0e-4,  1.0),
        ("Tight-diamond bound",       2.36e-9,    5.0e-5,  1.0e-3,  1.0),
        ("Planck-mass sphere (m_P)",  M_P,        1.2e-4,  1.0e-3,  1.0),
        ("Dust grain (1 mg)",         1.0e-6,     4.0e-4,  1.0e-2,  1.0),
    ]
    print(f"{'System':<28} | {'Branch A (PD)':>12} | {'Branch B: sup SNR^2':>19} | {'Branch B: Tight K=85':>20} | {'DSW (Earth D_R)':>15}")
    print("-" * 106)
    D_earth = C_SI**2 / 9.80665  # Earth's acceleration Rindler horizon ~ 9.16e15 m
    for name, m, a, dx, T in benchmarks:
        if dx >= 2 * a:
            E_G = (6.0 / 5.0) * G_SI * m**2 / a - G_SI * m**2 / dx
        else:
            E_G = 0.5 * G_SI * m**2 * dx**2 / a**3
        phi_pd = E_G * T / HBAR_SI

        R_min = max(a, dx)
        snr2_sup = (m / M_P)**2 * (dx / R_min)**2
        dS_tight = 85.0 * (m / M_P)**2 * min(1.0, (dx / a)**2)
        dS_dsw = (m / M_P)**2 * (dx / D_earth)**4 * (C_SI * T / D_earth)
        print(f"{name:<28} | {phi_pd:12.3e} | {snr2_sup:19.3e} | {dS_tight:20.3e} | {dS_dsw:15.3e}")


if __name__ == "__main__":
    verify_symbolic_identities()
    print_phase_table()
