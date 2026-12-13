"""Historical area proxies and linearized null-plane shear checks.

The plane has a transverse separation, unlike the spherical screen in
causal_diamond_exact.py.  The final table repeats assumed lever arms and
approximate source-size scalings.  No decoder or bit count follows from
these quantities.  See verify_rindler_spectrum.py for the supported source.
"""

import math
import numpy as np
import sympy as sp
from scipy import integrate

# ---------------------------------------------------------------------------
# Physical constants (SI)
# ---------------------------------------------------------------------------
G_SI = 6.67430e-11          # m^3 kg^-1 s^-2
C_SI = 2.99792458e8         # m s^-1
HBAR_SI = 1.054571817e-34   # J s
L_P = math.sqrt(HBAR_SI * G_SI / C_SI**3)          # 1.616255e-35 m
M_P = math.sqrt(HBAR_SI * C_SI / G_SI)             # 2.176434e-8 kg
T_P = L_P / C_SI                                   # 5.391247e-44 s
L_DS = 1.65e26                                     # de Sitter radius sqrt(3/Lambda), m


def verify_4d_weyl_null_projection():
    """
    Symbolically derive R_{A mu B nu} k^mu k^nu and C_{A mu B nu} k^mu k^nu
    to first order in Phi(x,y,z) directly from the 4D Newtonian-gauge metric:
        ds^2 = -(1 + 2*eps*Phi) dt^2 + (1 - 2*eps*Phi) (dx^2 + dy^2 + dz^2)
    for a null vector k^mu = (1, 0, 0, 1) (Rindler horizon u = t - z = 0).
    """
    t, x, y, z, eps = sp.symbols("t x y z eps", real=True)
    coords = [t, x, y, z]
    Phi = sp.Function("Phi")(x, y, z)

    g = sp.diag(-(1 + 2 * eps * Phi),
                (1 - 2 * eps * Phi),
                (1 - 2 * eps * Phi),
                (1 - 2 * eps * Phi))
    g_inv = sp.diag(-(1 - 2 * eps * Phi),
                    (1 + 2 * eps * Phi),
                    (1 + 2 * eps * Phi),
                    (1 + 2 * eps * Phi))

    # Christoffel symbols Gamma^a_{bc} to O(eps)
    Gamma = [[[sp.Integer(0) for _ in range(4)] for _ in range(4)] for _ in range(4)]
    for a in range(4):
        for b in range(4):
            for c in range(4):
                val = 0
                for d in range(4):
                    if g_inv[a, d] != 0:
                        term = (sp.diff(g[d, b], coords[c])
                                + sp.diff(g[d, c], coords[b])
                                - sp.diff(g[b, c], coords[d]))
                        val += sp.Rational(1, 2) * g_inv[a, d] * term
                Gamma[a][b][c] = sp.series(val, eps, 0, 2).removeO().expand()

    # Riemann tensor R^a_{bcd} to O(eps) (Gamma*Gamma is O(eps^2) -> drops out)
    # R^a_{bcd} = d_c Gamma^a_{bd} - d_d Gamma^a_{bc}
    R_down = [[[[sp.Integer(0) for _ in range(4)] for _ in range(4)]
               for _ in range(4)] for _ in range(4)]
    eta = [-1, 1, 1, 1]
    for a in range(4):
        for b in range(4):
            for c in range(4):
                for d in range(4):
                    val = sp.diff(Gamma[a][b][d], coords[c]) - sp.diff(Gamma[a][b][c], coords[d])
                    R_down[a][b][c][d] = sp.simplify(eta[a] * val)

    # Ricci tensor R_{bd} = eta^{ac} R_{abcd}
    Ric = [[sp.Integer(0) for _ in range(4)] for _ in range(4)]
    for b in range(4):
        for d in range(4):
            Ric[b][d] = sp.simplify(sum(eta[a] * R_down[a][b][a][d] for a in range(4)))

    # Scalar curvature R
    R_scal = sp.simplify(sum(eta[b] * Ric[b][b] for b in range(4)))

    # Weyl tensor C_{abcd} = R_{abcd} - 1/2 (g_{ac} R_{bd} - g_{ad} R_{bc} - g_{bc} R_{ad} + g_{bd} R_{ac})
    #                        + 1/6 R (g_{ac} g_{bd} - g_{ad} g_{bc})
    # Evaluate for k = (1, 0, 0, 1) and transverse indices A, B in {1 (x), 2 (y)}
    k = [1, 0, 0, 1]
    eta_mat = sp.diag(-1, 1, 1, 1)

    def C_comp(a, b, c, d):
        r_term = R_down[a][b][c][d]
        ric_term = -sp.Rational(1, 2) * (
            eta_mat[a, c] * Ric[b][d] - eta_mat[a, d] * Ric[b][c]
            - eta_mat[b, c] * Ric[a][d] + eta_mat[b, d] * Ric[a][c]
        )
        sc_term = sp.Rational(1, 6) * R_scal * (
            eta_mat[a, c] * eta_mat[b, d] - eta_mat[a, d] * eta_mat[b, c]
        )
        return sp.simplify(r_term + ric_term + sc_term)

    C_proj = {}
    R_proj = {}
    for A in [1, 2]:
        for B in [1, 2]:
            c_val = sum(C_comp(A, m, B, n) * k[m] * k[n] for m in range(4) for n in range(4))
            r_val = sum(R_down[A][m][B][n] * k[m] * k[n] for m in range(4) for n in range(4))
            C_proj[(A, B)] = sp.simplify(c_val / eps)
            R_proj[(A, B)] = sp.simplify(r_val / eps)

    R_kk = sp.simplify(sum(Ric[m][n] * k[m] * k[n] for m in range(4) for n in range(4)) / eps)

    print("=== SYMBOLIC 4D LINEARIZED WEYL VERIFICATION ===")
    print("R_{mu nu} k^mu k^nu / eps =", R_kk)
    print("R_{x mu x nu} k^mu k^nu / eps =", R_proj[(1, 1)])
    print("C_{x mu x nu} k^mu k^nu / eps =", C_proj[(1, 1)])
    print("C_{y mu y nu} k^mu k^nu / eps =", C_proj[(2, 2)])
    print("C_{x mu y nu} k^mu k^nu / eps =", C_proj[(1, 2)])

    # Check explicitly against 2 * TF(d_A d_B Phi)
    Phi_xx = sp.diff(Phi, x, 2)
    Phi_yy = sp.diff(Phi, y, 2)
    Phi_xy = sp.diff(Phi, x, y)
    assert sp.simplify(C_proj[(1, 1)] - (Phi_xx - Phi_yy)) == 0
    assert sp.simplify(C_proj[(2, 2)] - (Phi_yy - Phi_xx)) == 0
    assert sp.simplify(C_proj[(1, 2)] - 2 * Phi_xy) == 0
    print("VERIFIED EXACTLY: C_{A mu B nu} k^mu k^nu = 2 * TF(d_A d_B Phi)!")

    # Now compute the exact shear integral along the entire null ray z = t in (-oo, +oo)
    # for a point mass Phi = -G*m / sqrt(x^2 + y^2 + z^2)
    b, r_s = sp.symbols("b r_s", positive=True)
    # Use polar transverse coords x = b cos(phi), y = b sin(phi):
    # Integrate C_{A mu B nu} k^mu k^nu wrt z from -oo to +oo
    # Note: int_{-oo}^{oo} d_A d_B (-1/sqrt(x^2+y^2+z^2)) dz = d_A d_B (2 ln b)
    # Let's verify explicitly with SymPy!
    z_sym = sp.symbols("z_sym", real=True)
    x_sym, y_sym = sp.symbols("x_sym y_sym", real=True)
    r_expr = sp.sqrt(x_sym**2 + y_sym**2 + z_sym**2)
    phi_pt = -1 / r_expr  # units of G m / c^2 = r_s / 2

    # Compute exact integral of (d_xx - d_yy) phi_pt and 2 d_xy phi_pt over z_sym in (-oo, oo)
    # Evaluate at y_sym = 0, x_sym = b > 0 by rotational symmetry
    c_xx_axis = sp.diff(phi_pt, x_sym, 2) - sp.diff(phi_pt, y_sym, 2)
    c_xx_axis = sp.simplify(c_xx_axis.subs({x_sym: b, y_sym: 0}))
    int_c_xx = sp.integrate(c_xx_axis, (z_sym, -sp.oo, sp.oo))
    print("Integral_{-oo}^{oo} (d_xx - d_yy)(-1/r) dz at (b,0) =", sp.simplify(int_c_xx))
    # The trace-free projected component is the full difference of
    # transverse Hessians.  The two diagonal components have opposite signs.
    amplitude = sp.simplify(-b**2 * int_c_xx)
    assert amplitude == 4
    print("Asymptotic plane shear norm: sigma_AB sigma^AB =", 2 * amplitude**2, "(G m / c^2)^2 / b^4")

    # Differentiate this same shear for a transverse shift dx << b.
    sig_xx = amplitude * (x_sym**2 - y_sym**2) / (x_sym**2 + y_sym**2)**2
    sig_xy = amplitude * (2 * x_sym * y_sym) / (x_sym**2 + y_sym**2)**2
    dsig_xx = sp.simplify(sp.diff(sig_xx, x_sym))
    dsig_xy = sp.simplify(sp.diff(sig_xy, x_sym))
    # Delta sigma_AB Delta sigma^AB = 2 * (dsig_xx^2 + dsig_xy^2) * (Gm dx / c^2)^2
    norm_dip = sp.simplify(2 * (dsig_xx**2 + dsig_xy**2))
    print("Dipole |d/dx sigma|^2 (in units of (Gm dx / c^2)^2) =", norm_dip)
    # Notice it is PURELY RADIAL (depends only on b = sqrt(x^2 + y^2))!
    # Substitute x^2 + y^2 = b^2:
    phi_ang = sp.symbols("phi_ang", real=True)
    norm_dip_polar = sp.simplify(norm_dip.subs({x_sym: b * sp.cos(phi_ang), y_sym: b * sp.sin(phi_ang)}))
    print("In polar coordinates: |Delta sigma|^2 =", norm_dip_polar, "* (G m dx / c^2)^2")

    # Integrate over the Rindler horizon plane b in [b_min, oo), phi in [0, 2*pi):
    b_min = sp.symbols("b_min", positive=True)
    int_plane = sp.integrate(norm_dip_polar * b, (b, b_min, sp.oo)) * 2 * sp.pi
    print("Integral_{b >= b_min} |Delta sigma|^2 d^2b =", sp.simplify(int_plane), "* (G m dx / c^2)^2")

    assert sp.simplify(norm_dip_polar * b**6) == 128
    assert sp.simplify(int_plane * b_min**4) == 64 * sp.pi
    return int_plane


def compute_exact_causal_diamond_and_rindler():
    """Check the symbolic projection and evaluate finite-grid comparisons."""
    verify_4d_weyl_null_projection()

    # If f is the line integral of the potential, f'(b)=2 M_enc(b)/b
    # in these units. The projected shear on the axis is -(f'' - f'/b).
    b_s = sp.symbols("b_s", positive=True)
    # Uniform sphere a = 1: M_enc(b) = 1 - (1 - b^2)^(3/2) for b <= 1, else 1
    M_in = 1 - (1 - b_s**2)**sp.Rational(3, 2)
    f_p_in = 2 * M_in / b_s
    shear_mag_in = sp.simplify(-(sp.diff(f_p_in, b_s) - f_p_in / b_s))
    print("\n=== UNIFORM SPHERE EXACT PROJECTED SHEAR (a=1, Gm/c^2=1) ===")
    print("Inside (b <= 1): gamma(b) =", shear_mag_in)
    print("Limit b -> 0:", sp.limit(shear_mag_in, b_s, 0))
    print("Limit b -> 1-:", sp.limit(shear_mag_in, b_s, 1))
    print("Outside (b >= 1): gamma(b) = 4 / b^2  (at b=1+: 4)")

    # Let's verify exact radial shear magnitude gamma(b) = |sigma_xx| at (b, 0):
    # sigma_xx(x, y) = gamma(b) * (x^2 - y^2)/b^2,  sigma_xy(x, y) = gamma(b) * (2 x y)/b^2
    # Check: sigma_AB sigma^AB = 2 * (sigma_xx^2 + sigma_xy^2) = 2 * gamma(b)^2.
    def gamma_sphere(b_arr):
        out = np.empty_like(b_arr, dtype=float)
        inside = b_arr < 1.0
        b_in = b_arr[inside]
        # Avoid 0/0 at b_in == 0:
        # gamma(b) = (4/b^2) * [1 - (1 - b^2)^(3/2)] - 6 * sqrt(1 - b^2)
        # Taylor at b -> 0: 4/b^2 * (3/2 b^2 - 3/8 b^4) - 6(1 - 1/2 b^2) = (6 - 3/2 b^2) - (6 - 3 b^2) = 3/2 b^2!
        # Completely smooth! Zero singularity at b = 0!
        s = np.sqrt(np.maximum(0.0, 1.0 - b_in**2))
        val_in = np.where(
            b_in > 1e-6,
            (4.0 / np.where(b_in > 1e-6, b_in**2, 1.0)) * (1.0 - s**3) - 6.0 * s,
            1.5 * b_in**2
        )
        out[inside] = val_in
        out[~inside] = 4.0 / (b_arr[~inside]**2)
        return out

    def sigma_components(X, Y):
        B2 = X**2 + Y**2
        B = np.sqrt(B2)
        g = gamma_sphere(B)
        safe_B2 = np.where(B2 > 1e-18, B2, 1.0)
        s_xx = np.where(B2 > 1e-18, g * (X**2 - Y**2) / safe_B2, 0.0)
        s_xy = np.where(B2 > 1e-18, g * (2.0 * X * Y) / safe_B2, 0.0)
        return s_xx, s_xy

    # Compute exact 2D integral I(dx/a) = int_{R^2} |Delta sigma|^2 d^2b (in units of (G m / c^2)^2 / a^2)
    # where |Delta sigma|^2 = 2 * [(s_xx(x-dx/2,y) - s_xx(x+dx/2,y))^2 + (s_xy(x-dx/2,y) - s_xy(x+dx/2,y))^2]
    print("\n=== FINITE-GRID UNIFORM-SPHERE DIFFERENTIAL SHEAR INTEGRAL I(dx/a) ===")
    print("I(dx/a) := a^2 / (Gm/c^2)^2 * int_{R^2} |Delta sigma_inf|^2 d^2b")
    for dx_a in [0.01, 0.1, 0.5, 1.0, 2.0, 5.0, 20.0, 100.0]:
        # Integrate in polar coords (r, theta) around origin using refined radial grid
        # Split radial domain around 0, dx/2 - 1, dx/2 + 1, inf
        r_max = max(50.0, 10.0 * dx_a)
        n_th = 240
        thetas = np.linspace(0, 2 * np.pi, n_th, endpoint=False)
        dth = 2 * np.pi / n_th

        # Use piecewise Gauss-Legendre in r
        pts = sorted(set([0.0, max(0.0, dx_a / 2 - 1.0), dx_a / 2, dx_a / 2 + 1.0,
                          dx_a + 3.0, r_max]))
        total = 0.0
        for r0, r1 in zip(pts[:-1], pts[1:]):
            if r1 <= r0:
                continue
            nodes, weights = np.polynomial.legendre.leggauss(64)
            rs = 0.5 * (r1 - r0) * nodes + 0.5 * (r1 + r0)
            ws = 0.5 * (r1 - r0) * weights
            RR, TT = np.meshgrid(rs, thetas, indexing="ij")
            XX = RR * np.cos(TT)
            YY = RR * np.sin(TT)
            sxx_L, sxy_L = sigma_components(XX + dx_a / 2.0, YY)
            sxx_R, sxy_R = sigma_components(XX - dx_a / 2.0, YY)
            dens = 2.0 * ((sxx_R - sxx_L)**2 + (sxy_R - sxy_L)**2) * RR
            total += np.sum(ws[:, None] * dens) * dth
        # Add analytic tail r > r_max: |Delta sigma|^2 ~ 128 * (dx_a)^2 / r^6 => int = 2*pi*128*(dx_a)^2 / (4 r_max^4)
        tail = 2 * np.pi * 128.0 * (dx_a**2) / (4.0 * r_max**4)
        total += tail
        print(f"  dx/a = {dx_a:6.2f}  -->  I(dx/a) = {total:12.5f}  (I / (dx/a)^2 = {total / dx_a**2:10.5f})")

    # Check exact limit as dx/a -> infinity: two completely separated spheres!
    # For a single sphere: I_single = int_{R^2} 2 * gamma(b)^2 d^2b = 4 pi * int_0^oo b gamma(b)^2 db
    def single_sphere_integrand(b_val):
        g = gamma_sphere(np.array([b_val]))[0]
        return 4.0 * np.pi * b_val * g**2

    I_in, _ = integrate.quad(single_sphere_integrand, 0.0, 1.0)
    I_out, _ = integrate.quad(single_sphere_integrand, 1.0, np.inf)
    I_single = I_in + I_out
    # The same transverse integral yields the long-arm coefficient in area_tail.md.
    assert math.isclose(I_in, 4 * math.pi, rel_tol=1e-9)
    assert math.isclose(I_out, 32 * math.pi, rel_tol=1e-9)
    print(f"\nSingle sphere integral: I_in = {I_in:.6f} (4 pi), I_out = {I_out:.6f} (32 pi)")
    print(f"2 * I_single (large separation) = {2 * I_single:.6f} (72 pi)")

    print("\n" + "=" * 78)
    print("HISTORICAL AREA PROXIES ONLY | No decoder or path probabilities")
    print("=" * 78)

    benchmarks = [
        # name, m (kg), a (m), dx (m), T (s), R_lab (m)
        ("Proton interferometer",          1.6726e-27, 8.4e-16, 1.0e-2,  1.0e-2, 1.0),
        ("Macromolecule (10^4 amu)",       1.66e-23,   2.0e-9,  1.0e-7,  1.0e-2, 1.0),
        ("BMV micro-diamond (2017 prop.)", 1.0e-14,    1.0e-6,  2.5e-4,  2.0,    1.0e-3),
        ("Heavy nanosphere (1 ng)",        1.0e-12,    5.0e-6,  1.0e-4,  1.0,    1.0e-3),
        ("Planck-mass sphere (22 ug)",     M_P,        1.2e-4,  1.0e-3,  1.0,    1.0e-2),
        ("Dust grain (1 mg)",              1.0e-6,     4.0e-4,  1.0e-2,  1.0,    1.0e-1),
    ]

    print(f"\nPlanck mass m_P = {M_P:.4e} kg, Planck length L_P = {L_P:.4e} m, L_dS = {L_DS:.2e} m\n")

    for name, m, a, dx, T, R_lab in benchmarks:
        # 1a. Linearized O(G) Fiducial Diamond (r_L=0, r_R=dx, radius R=R_lab):
        dS_1_lab = math.pi * m * C_SI * dx**2 / (HBAR_SI * R_lab)
        # 1b. Linearized O(G) Cosmological de Sitter Horizon (r_L=0, r_R=dx):
        dS_1_dS = math.pi * m * C_SI * dx**2 / (HBAR_SI * L_DS)

        # Approximate the plane integral by its large-separation limit.
        # For overlap retain the old interpolation and leading self-energy term.
        if dx >= 2 * a:
            E_G = (6.0 / 5.0) * G_SI * m**2 / a - G_SI * m**2 / dx
            I_val = 2.0 * I_single
        else:
            E_G = 0.5 * G_SI * m**2 * (dx**2) / (a**3)
            # Small dx/a asymptote of I(dx/a):
            I_val = 2.0 * I_single * min(1.0, (dx / a)**2 / 4.0)  # approximate for print

        Phi_PD = E_G * T / HBAR_SI

        # Single-crossing plane estimate (cT_cross = a):
        dS_tidal_static = (I_val / 8.0) * (m / M_P)**2

        # Historical plane lever arm, distinct from the radiative exponent N.
        dS_rindler_T = dS_tidal_static * (C_SI * T / a)**2

        # Far-plane proxy at fixed distance D = R_lab (dipole regime D >> dx):
        # int_{b >= D} |Delta sigma|^2 d^2b = 64 pi (Gm dx / c^2)^2 / D^4
        # Single-crossing (affine length ~ D): Delta A ~ (1/2) D^2 * 64 pi (Gm dx/c^2)^2 / D^4 = 32 pi (Gm dx/c^2)^2 / D^2
        # => Delta S_diamond(R_lab) = 8 pi * (m / m_P)^2 * (dx / R_lab)^2
        dS_diamond_R = 8.0 * math.pi * (m / M_P)**2 * (dx / R_lab)**2

        print(f"{name}:")
        print(f"  m = {m:.2e} kg, a = {a:.1e} m, dx = {dx:.1e} m, T = {T:.1e} s")
        print(f"  (m/m_P)^2                  = {(m/M_P)**2:.3e}")
        print(f"  O(G)  dS_diamond (R_lab)   = {dS_1_lab:.3e}  [G cancels, off-center only]")
        print(f"  O(G)  dS_dS (L_dS)         = {dS_1_dS:.3e}  [G cancels, off-center only]")
        print(f"  O(G^2) dS_tidal (static)   = {dS_tidal_static:.3e}  [assume cT ~ a]")
        print(f"  O(G^2) dS_far_plane       = {dS_diamond_R:.3e}  [assume transverse cutoff R_lab]")
        print(f"  O(G^2) dS_Rindler (dur T)  = {dS_rindler_T:.3e}  [free null plane over cT]")
        print(f"  Penrose-Diosi Phi_PD (T)   = {Phi_PD:.3e} rad   [E_G T / hbar]")
        print()


if __name__ == "__main__":
    compute_exact_causal_diamond_and_rindler()
