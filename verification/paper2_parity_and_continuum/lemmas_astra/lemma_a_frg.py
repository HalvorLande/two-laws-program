"""Finite FRG projections and a local spin-2 spectral test. Run with Python 3.

Recomputes the physical branches seeded near the published solutions. The
Taylor expansions are about r=R/k^2=0 in four dimensions. Each formulation
has its own field normalization, background projection and cutoff.
"""
from __future__ import annotations

import argparse
import json
import hashlib
import os
from pathlib import Path
import platform
from math import factorial, pi
from tempfile import NamedTemporaryFile

import numpy as np
from numpy.polynomial import Polynomial as Poly
import scipy
from scipy.optimize import root
from scipy.signal import lfilter
import sympy as sp


R = Poly([0., 1.])
SM = (4, 45 / 2, 12)
VACUUM = (0, 0, 0)
SOURCES = {
    "FLNR": "https://arxiv.org/pdf/1410.4815",
    "AS": "https://arxiv.org/pdf/1802.00498",
    "BMS": "https://arxiv.org/pdf/0902.4630",
    "BMS_pole": "https://arxiv.org/pdf/0901.2984",
    "EV": "https://arxiv.org/pdf/1709.07252",
}


def coefficients(poly, count):
    values = poly.coef[:count]
    return np.pad(values, (0, count - len(values)))


def quotient(numerator, denominator, count):
    """Taylor quotient modulo r^count, including the singularity check at r=0."""
    if abs(denominator.coef[0]) < 1e-13:
        raise ArithmeticError("Propagator denominator at the expansion point vanished")
    return Poly(lfilter([1.], denominator.coef, coefficients(numerator, count)))


def flnr_residual(u, beta):
    """FLNR App. A, (A1)-(A19). lambda_{K+1}=lambda_{K+2}=0."""
    f, df = Poly(u), Poly(beta)
    f1, f2, f3 = (f.deriv(j) for j in (1, 2, 3))
    count = len(u)
    dt = 3*f + (3-R)*f1
    ds = 2*f + (3-2*R)*f1 + (3-R)**2*f2
    dv, dc = 4-R, 3-R
    ghost_numerator = Poly([-144, -24, 607/15])*dc + Poly([-36, -12, 511/30])*dv
    tensor = (Poly([240, -90, -1/3, 311/756])*f1
              + Poly([-60, 30, 1/6, -311/756])*R*f2
              + Poly([30, -15, -1/12, 311/1512])*df.deriv())
    scalar = (Poly([48, 18, 29/15, 37/756])*f1
              + Poly([216, -12, -121/5, -29/10, -37/756])*f2
              + Poly([-54, 0, 91/10, 29/15, 181/1680])*R*f3
              + Poly([6, 3, 29/60, 37/1512])*df.deriv()
              + Poly([27, 0, -91/20, -29/30, -181/3360])*df.deriv(2))
    if abs(dt.coef[0]*ds.coef[0]) < 1e-12:
        raise ArithmeticError("FLNR denominator vanishes at the expansion point")
    # Clear formal-series denominators first. Direct division then subtraction
    # of long Taylor series causes severe cancellation at higher orders.
    rhs = (ghost_numerator*dt*ds + dv*dc*(tensor*ds + scalar*dt))/(24*pi)
    return coefficients((df + 4*f - 2*R*f1)*dv*dc*dt*ds - rhs, count)


def as_residual(u, beta, matter, endomorphism=0.):
    """AS (52)-(56), averaged spectral staircase, with (34)-(35) endomorphisms."""
    ns, nd, nv = matter
    c = endomorphism
    at, asc, av, ad, av1 = -c/6, c/3, c/4, -c/4, -c/4
    f, df = Poly(u), Poly(beta)  # f here is (4*pi)^2 varphi from AS (56).
    f1, f2, f3 = (f.deriv(j) for j in (1, 2, 3))
    count = len(u)

    def lin(a):
        return 1 + a*R

    def div(p, q):
        return quotient(p, q, count)

    tt = 5/2 * div(lin(at-1/6)*lin(at-1/12), lin(at+1/6))
    tt += 5/12 * div((df.deriv() + 2*f1 - 2*R*f2)*lin(at-2/3)*lin(at-1/6), f1)
    sd = lin(asc-1/3)*f2 + f1/3
    scalar = 1/2 * div(f2*lin(asc-1/2)*lin(asc+11/12), sd)
    scalar += div((df.deriv(2)-2*R*f3)*lin(asc+3/2)*lin(asc-1/3)*lin(asc-5/6), sd)/12
    ghost = -div(Poly([72, 18*(1+8*av), -19+18*av+72*av**2]), lin(av-1/4))/48
    matter_trace = ns/2*lin(1/4)*lin(1/6) - 2*nd*lin(ad+1/6)
    matter_trace += nv/2*(3*div(lin(av1+1/6)*lin(av1+1/12), lin(av1+1/4))
                          - lin(1/2)*lin(-1/12))
    return coefficients(df + 4*f - 2*R*f1 - tt - scalar - ghost - matter_trace, count)


def jacobian(function, x):
    """Complex-step derivative of real analytic residuals before eigensolving."""
    unit = np.eye(len(x))
    return np.column_stack([function(x + 1.e-25j*column).imag/1.e-25 for column in unit])


def fixed_point(residual, seed):
    seed = np.asarray(seed, dtype=float)
    zero = np.zeros_like(seed)
    stat = lambda x: residual(x, zero)
    solution = root(stat, seed, jac=lambda x: jacobian(stat, x), tol=1.e-11)
    if not solution.success or np.linalg.norm(solution.fun, np.inf) > 2.e-8:
        raise ArithmeticError(f"Root solve failed: {solution.message}, residual={solution.fun}")
    u = solution.x
    # F(u,beta)=0. At a fixed point d beta / d u = -F_beta^{-1} F_u.
    M = jacobian(lambda b: residual(u, b), zero)
    dF = jacobian(stat, u)
    stability = -np.linalg.solve(M, dF)
    exponents = sorted(-np.linalg.eigvals(stability), key=lambda z: (-z.real, -z.imag))
    # A central-difference directional derivative independently checks the matrix.
    direction = np.arange(1, len(u)+1, dtype=float)*np.maximum(abs(u), 1.e-5)
    direction /= np.linalg.norm(direction)
    h = 3.e-7
    plus = stat(u + h*direction)
    minus = stat(u - h*direction)
    centered = (plus-minus)/(2*h)
    error = np.linalg.norm(centered-dF@direction, np.inf)/max(1., np.max(abs(centered)))
    linear_residual = np.linalg.norm(M@stability+dF, np.inf)/max(1., np.linalg.norm(dF, np.inf))
    if error > 2.e-4 or linear_residual > 1.e-8 or not np.all(np.isfinite(exponents)):
        raise ArithmeticError(f"Stability check failed: {error}, {linear_residual}")
    return {
        "coefficients": u.tolist(), "theta_Re_Im": [[float(z.real), float(z.imag)] for z in exponents],
        "n_relevant": sum(z.real > 0 for z in exponents).item(),
        "residual_inf": float(max(abs(solution.fun))),
        "condition_implicit_beta_matrix": float(np.linalg.cond(M)),
        "central_difference_directional_relative_error": float(error),
        "linear_solve_relative_residual": float(linear_residual),
    }


def polynomial_scan():
    results = {}
    scans = [
        ("FLNR_vacuum", flnr_residual, [[.26, -1.], [.165, -.64, .076], [.26, -.99, .035, -.45]]),
        ("AS_type_I_vacuum", lambda u,b: as_residual(u,b,VACUUM), [[.46, -1.24], [.70,-.75,.27]]),
        ("AS_type_I_SM", lambda u,b: as_residual(u,b,SM), [[-7.29,-5.83], [-6.77,-5.21,1.15]]),
    ]
    # The FLNR fixed point equation has many roots. Start on the branch identified
    # by its rounded (g*, Lambda*, 10 lambda_2) in their Table I, where N=K+1.
    # Reconstruct higher starting coefficients from the lower Taylor equations.
    # Every coordinate remains free in the subsequent simultaneous nonlinear solve.
    flnr_anchors = [
        (.96644,.12289,.1359), (.96864,.12346,.1353), (.95832,.12165,.07105),
        (.94876,.12023,-.01693), (.95887,.12210,.04406), (.97160,.12421,.1356),
        (.97187,.12429,.1354), (.97329,.12431,.1604), (.97056,.12386,.1420),
    ]
    for label, residual, branch_seeds in scans:
        series = []
        for degree in range(1, 13):
            seed = (branch_seeds[degree-1] if degree <= len(branch_seeds)
                    else series[-1]["coefficients"] + [0.])
            if label == "FLNR_vacuum" and degree >= 4:
                g, cosmo, ten_u2 = flnr_anchors[degree-4]
                seed = [2*cosmo/g, -1/g, ten_u2/10]
                for j in range(3, degree+1):
                    z = np.zeros(j+1)
                    a = residual(seed + [0.], z)[j-2]
                    b = residual(seed + [1.], z)[j-2] - a
                    seed.append(float(-a/b))
            row = fixed_point(residual, seed)
            row["K"] = degree
            row["seed"] = seed
            series.append(row)
        results[label] = series
    return results


def thresholds(denom):
    """BMS optimized U(n,p) and U-tilde(n,p,l) in Appendix C.

    Under the cutoff z+R0=1, so the second index m drops out. The two
    tilde numerators in the z integrals are 1-z and 1-z**2 (l=0 and 1).
    """
    if abs(denom) < 1e-13:
        raise ArithmeticError("BMS threshold pole")

    def U(n, p):
        return 1/(factorial(n)*denom**p)

    def T(n, p, ell):
        return (ell+1)/(n+ell+1)*U(n,p)

    return U, T


def bms_residual(u, beta, ns):
    """BMS Eq. (29), trace coefficients in Eqs. (C14) and (C16)."""
    g0, g1, g2, g3 = u
    b0, b1, b2, b3 = beta
    t1 = 2*g1 + b1
    flat, bflat = 2*g2-g3/3, 2*b2-b3/3
    ds = 6*g2 + g1 + 2*g0/3
    U,T = thresholds(ds)
    c1 = (24*g2 + 2*g1)*U(2,1) + 6*b2*T(2,1,1) + t1*T(2,1,0)
    c2 = (4*g2*(12*g2*U(2,2)-U(2,1)+U(1,1)+g1*U(2,2)) + g1/3*U(1,1)
          - b2*(2*T(2,1,0)-12*g2*T(2,2,1)-T(1,1,1))
          + t1*(2*g2*T(2,2,0)+T(1,1,0)/6))
    c3 = ((12*g2+g1)*2 + 6*b2 + t1)/ds
    c4 = (g2*(96*g2**2*U(2,3) - 8*g2*(U(2,2)-U(1,2)-g1*U(2,3))
              + 2/3*(g1*U(1,2)-U(1,1)))
          + b2*(24*g2**2*T(2,3,1)-2*g2*(2*T(2,2,0)-T(1,2,1))-T(1,1,0)/3)
          + g2*t1*(4*g2*T(2,3,0)+T(1,2,0)/3) + c3/80)

    dt = 2*g3 - g1 - g0
    U,T = thresholds(dt)
    t_c1 = (40*g3-10*g1)*U(2,1) + 10*b3*T(2,1,1)-5*t1*T(2,1,0)
    t_c2 = (10*flat*(4*g3*U(2,2)-U(2,1)-g1*U(2,2))
            + 5*g1*(4*g3*U(2,2)+2/3*U(1,1)-g1*U(2,2)) - 40/3*g3*U(1,1)
            + 5*b3*(2*flat*T(2,2,1)+g1*T(2,2,1)-2/3*T(1,1,1))
            - 5*t1*(flat*T(2,2,0)-T(1,1,0)/3+g1/2*T(2,2,0))
            - 5*bflat*T(2,1,0))
    t_c3 = (2*(4*g3-g1) + 2*b3-t1)/dt
    t_c4 = (5*flat*g1*(8*g3*U(2,3)-U(2,2)-2*g1*U(2,3)+2/3*U(1,2))
            + 10/3*flat*(U(1,1)-4*g3*U(1,2)) - 20/3*g1*g3*U(1,2)
            + 5*flat**2*(8*g3*U(2,3)-2*U(2,2)-2*g1*U(2,3))
            + 5*g1**2*(2*g3*U(2,3)+U(1,2)/3-g1/2*U(2,3))
            + 5*t1*(flat*(T(1,2,0)/3-g1*T(2,3,0)-flat*T(2,3,0))
                    + g1/6*T(1,2,0)-g1**2/4*T(2,3,0))
            + 5*b3*(flat*(2*flat*T(2,3,1)+2*g1*T(2,3,1)-2/3*T(1,2,1))
                    - g1/3*T(1,2,1)+g1**2/2*T(2,3,1))
            - 5*bflat*(flat*T(2,2,0)+g1/2*T(2,2,0)-T(1,1,0)/3)-29/48*t_c3)
    loop = (4*pi)**2
    return np.array([
        b0+4*g0 - (c1+t_c1+(ns-4))/(2*loop),
        b1+2*g1 - (c2+t_c2+(ns-7)/3-1/3)/(2*loop),
        b2-b3/6 - ((c4+t_c4)/2-1/18-1/18+2*(ns/160-1/15))/loop,
        b3 - (c3/360+5*t_c3/9+2*(11+ns)/360)/loop,
    ])


def bms_scan():
    out = {}
    # Initial estimates, and independent regression targets, from Tables III & IV.
    for ns, g, cosmo, g2, g3, ref in [
        (0, 1.960, .218, .008, -.0050, [8.40,2.51,1.69,-2.11]),
        (1, 2.279, .251, .010, -.0043, [7.86,2.67,1.39,-1.50]),
    ]:
        seed = [cosmo/(8*pi*g), -1/(16*pi*g), g2, g3]
        row = fixed_point(lambda x,b: bms_residual(x,b,ns), seed)
        u = row["coefficients"]
        row["Gk2"] = -1/(16*pi*u[1])
        row["Lambda_over_k2"] = -u[0]/(2*u[1])
        theta = np.array(row["theta_Re_Im"])
        if not np.allclose(theta[:,0], ref, atol=.025) or not np.allclose(theta[:,1],0):
            raise ArithmeticError(f"BMS published exponent cross-check failed: {theta}, {ref}")
        row["reference_theta_two_decimal"] = ref
        out[f"real_free_scalars_{ns}"] = row
    return out


def sm_quadratic_fold():
    """Exact elimination in the K=2 SM Taylor equations under AS interpolation."""
    h, c = sp.symbols("h c")
    Q = sp.Rational
    at, asc, av, av1 = -c/6, c/3, c/4, -c/4

    def quadratic(factors, pole):
        # [r²] prod(1 + a_i*r)/(1 + pole*r)
        pairs = sum(a*b for i, a in enumerate(factors) for b in factors[:i])
        return pairs - sum(factors)*pole + pole**2

    # At the fixed point f=g0+g1*r+g2*r². The canonical r² coefficient
    # vanishes. All trace terms at this order depend only on h=g2/g1.
    tensor = Q(5,2)*quadratic([at-Q(1,6),at-Q(1,12)],at+Q(1,6))
    tensor += Q(5,6)*quadratic([at-Q(2,3),at-Q(1,6)],2*h)
    sd = 2*h+Q(1,3)
    scalar = h/sd*quadratic([asc-Q(1,2),asc+Q(11,12)],2*h*asc/sd)
    bg = av-Q(1,4)
    ghost = -(72*bg**2-18*(1+8*av)*bg-19+18*av+72*av**2)/48
    # The averaged Dirac trace is affine in r, hence vanishes in this coefficient.
    matter = 2*Q(1,4)*Q(1,6) + 6*(3*quadratic([av1+Q(1,6),av1+Q(1,12)],
                                                av1+Q(1,4))+Q(1,24))
    rational = sp.factor(tensor+scalar+ghost+matter)
    P, denom = sp.fraction(rational)
    pole = -Q(1,6)
    disc = sp.factor(sp.discriminant(P,h))
    roots = sp.intervals(disc, eps=Q(1,10**10), inf=0, sup=1)
    interior = [(low,high) for (low,high),mult in roots if 0 < low <= high < 1 and mult == 1]
    if len(interior) != 1 or sp.factor(P.subs(h,pole)) != -12*c**2:
        raise ArithmeticError("Unexpected SM discriminant or denominator collision")
    counts = {}
    for c0 in [0, Q(2,5), Q(1,2), 1]:
        # At c=0 two spurious numerator roots cancel part of the denominator.
        num0, _ = sp.fraction(sp.cancel(rational.subs(c,c0)))
        intervals = sp.intervals(num0,eps=Q(1,10**7))
        counts[str(c0)] = {
            "roots_below_pole": sum(int(m) for (_,hi),m in intervals if hi < pole),
            "real_root_intervals": [[str(lo),str(hi),int(m)] for (lo,hi),m in intervals],
        }
    if [d["roots_below_pole"] for d in counts.values()] != [1,2,0,0]:
        raise ArithmeticError("Unexpected SM branch counts")
    # Independently compare the symbolic reduction to the original trace code.
    for ratio, coarse in [(-.22,0.),(-.20,.40),(-.13,.5)]:
        check = as_residual([0.,-5.,-5.*ratio],np.zeros(3),SM,coarse)[2]
        if abs(check+float(rational.subs({h:ratio,c:coarse}))) > 1e-10:
            raise ArithmeticError("Symbolic reduction disagrees with full projected flow")
    return {
        "h": "g2/g1, with g1 nonzero and h != -1/6",
        "P": str(P), "denominator": str(denom), "discriminant": str(disc),
        "P_at_pole": str(sp.factor(P.subs(h,pole))),
        "leading_h_coefficient": str(sp.Poly(P,h).LC()),
        "interior_collision_rational_bounds": [str(x) for x in interior[0]],
        "c_collision_midpoint": float(sum(interior[0])/2),
        "root_counts": counts,
        "consequence": "On 0<c<=1 the quintic has constant degree and cannot cross the "
                       "excluded pole. The only interior discriminant zero removes both "
                       "roots below the pole. The regular Type-I SM branch starts below it "
                       "and cannot continue as a real regular branch to Type II at K=2.",
    }


def gauge_probe(gravity):
    """Eichhorn-Versteegen (4.5)-(4.7) matched to AS SM background EH coefficients."""
    u0, u1 = gravity["coefficients"][:2]
    g, cosmo = -pi/u1, -u0/(2*u1)  # AS (56),(60)
    fg = g*(1-4*cosmo)/(4*pi*(1-2*cosmo)**2)
    b = np.array([41/6,-19/6,-7])   # SM hypercharge normalization
    gauge = np.array([np.sqrt(16*pi**2*fg/b[0]),0.,0.])
    beta = -fg*gauge + b*gauge**3/(16*pi**2)
    theta = fg-3*b*gauge**2/(16*pi**2)
    if max(abs(beta)) > 1e-12 or fg <= 0 or theta[0] >= 0:
        raise ArithmeticError("Gravity-dressed gauge fixed-point check failed")
    return {"gravity_input_K": gravity["K"], "Gk2": g, "Lambda_over_k2": cosmo,
            "fg": fg, "b_Y_2_3": b.tolist(), "g_Y_2_3": gauge.tolist(),
            "theta_gauge": theta.tolist(), "beta_residual_inf": float(max(abs(beta))),
            "n_relevant_triangular_model": int(gravity["n_relevant"]+sum(theta>0))}


def spectral_audit():
    x, m2, z = sp.symbols("x M2 Z", positive=True)
    propagator = 1/(z*x*(1+x/m2))
    residues = [sp.residue(propagator,x,t) for t in [0,-m2]]
    eta = sp.factor(2*sp.diff(sp.log(x*propagator),x)*x)
    kl_slope = sp.factor(sp.diff(x*propagator,x))
    if residues != [1/z,-1/z] or kl_slope.is_negative is not True:
        raise ArithmeticError("Kallen-Lehmann signed residue audit failed")
    # At fixed |q|>0 the positive-time Schwinger representation is the
    # difference of two rank-one kernels; distinct times yield a negative determinant.
    times = np.array([.25,1.25])
    q, mass_sq, wave_z = 1., 1., 1.
    omega = np.sqrt(q*q+mass_sq)
    a, b = np.exp(-q*times), np.exp(-omega*times)
    gram = (np.outer(a,a)/q-np.outer(b,b)/omega)/(2*wave_z)
    determinant = -(a[0]*b[1]-a[1]*b[0])**2/(4*wave_z**2*q*omega)
    if determinant >= 0 or abs(np.linalg.det(gram)-determinant) > 1.e-14:
        raise ArithmeticError("Schwinger two-time witness failed")
    return {
        "setting": "Flat-background, fixed-scale, local TT kinetic operator Z*x*(1+x/M2), "
                   "Z>0 and x=p_E^2; cosmological/tadpole term omitted. BMS Einstein-space "
                   "coordinates combine the topological Euler coupling with each marginal "
                   "curvature coupling (BMS Eq. 27); these do not fix the physical spin-2 mass.",
        "euclidean_propagator": str(propagator), "residues_at_0_and_minus_M2": list(map(str,residues)),
        "wick_convention": "x=-s-i0, rho(s)=Im D_E(-s-i0)/pi, s=(p0)^2-|q|^2",
        "rho": "[delta(s)-delta(s-M2)]/Z for finite M2>0",
        "opposite_sign": "For M2<0 the extra pole is at positive Euclidean x, a tachyonic pole. "
                         "For 1/M2=0 only the massless pole remains in this channel.",
        "eta_eff_2_dlog_xD_over_dlog_x": str(eta), "eta_IR": 0, "eta_UV": -2,
        "d_xD_dx": str(kl_slope),
        "KL_test": "For nonzero nonnegative unsubtracted rho, x*D(x) increases weakly "
                   "to its positive or infinite total mass by monotone convergence. "
                   "Falloff D(x)=o(1/x) contradicts these assumptions absent contact terms.",
        "reflection_witness": {"times":times.tolist(), "q":q, "M2":mass_sq, "Z":wave_z,
                               "eigenvalues":np.linalg.eigvalsh(gram).tolist(),
                               "determinant":float(determinant)},
        "scope": "eta_N=-2 follows for a nonzero four-dimensional Newton coupling at a "
                 "fixed point. It does not fix the fluctuation eta_h(p). An entire form "
                 "factor, momentum-dependent vertices and the k=0 limit can change "
                 "the pole spectrum. Identifying k^2 with p^2 is an extra approximation. "
                 "Complex poles, if present, cannot be positive physical-sheet KL atoms. "
                 "This audit implies neither a ghost nor its absence in the full theory.",
        "external_fluctuation_spectral_studies": [
            "https://arxiv.org/abs/2111.13232", "https://arxiv.org/abs/2507.22169"],
    }


def codello_percacci_quadratic():
    """Independent one-loop quadratic projection at fixed topology, CP (2006)."""
    import numpy as np
    from scipy.integrate import solve_ivp
    from scipy.optimize import brentq

    pi = np.pi
    loop = (4 * pi) ** 2

    def ratio_polynomial(omega):
        return 25 + omega * (1098 + 200 * omega)

    def q(omega):
        return (83 + 70 * omega + 8 * omega ** 2) / (18 * pi)

    def beta(t, state):
        g, cosmo, lam, omega = state
        om2 = omega ** 2
        dg = (2 * g - (3 + 26 * omega - 40 * om2) * lam * g / (12 * omega * loop)
              - q(omega) * g ** 2)
        dl_cosmo = (-2 * cosmo + (1 + 20 * om2) * lam ** 2 / (256 * pi * g * om2 * loop)
                    + (1 + 86 * omega + 40 * om2) * lam * cosmo / (12 * omega * loop)
                    - (1 + 10 * om2) * lam / (64 * pi ** 2 * omega)
                    + 2 * g / pi - q(omega) * g * cosmo)
        return np.array([dg, dl_cosmo, -133 * lam ** 2 / (10 * loop),
                         -ratio_polynomial(omega) * lam / (60 * loop)])

    attractive = brentq(ratio_polynomial, -0.1, 0.0)
    repulsive = brentq(ratio_polynomial, -6, -5)
    point = np.array([2 / q(attractive), 1 / (pi * q(attractive)), 0., attractive])
    jac = np.array([beta(0, point + 1j * 1e-20 * dx).imag / 1e-20
                    for dx in np.eye(4)]).T
    exponents = np.sort(-np.linalg.eigvals(jac))
    # Nonlinear attraction for positive lambda: delta omega ~ (log k)^(-p).
    ratio_power = (1098 + 400 * attractive) / (60 * (133 / 10))
    start = [0.85 * point[0], 0.8 * point[1], 0.04, 1.3 * attractive]
    times = np.array([0., 20., 100., 1000.])
    path = solve_ivp(beta, (times[0], times[-1]), start, method="Radau",
                     t_eval=times, rtol=2e-9, atol=1e-12)
    if not path.success or len(path.t) != len(times):
        raise RuntimeError(f"Quadratic-gravity trajectory failed: {path.message}")
    lam_exact = start[2] / (1 + 133 / (10 * loop) * start[2] * times)
    error = float(np.max(np.abs(path.y[2] - lam_exact)))
    residual = float(np.linalg.norm(beta(0, point), ord=np.inf))
    if (residual > 1e-10 or error > 1e-9 or
            not np.allclose(exponents, [0., 0., 2., 4.], atol=1e-9) or
            abs(path.y[3,-1] - attractive) >= abs(start[3] - attractive)):
        raise ArithmeticError("Quadratic fixed-point or marginal-running check failed")
    return {
        "source": "https://arxiv.org/pdf/hep-th/0607128",
        "projection": "Pure 4D one-loop optimized ERGE, Eqs. (1), (7a,b), (8a,b), (10). "
                      "Euler-density coupling drops out of these four equations at fixed topology.",
        "coordinates": ["k^2 G", "Lambda/k^2", "lambda (C^2 coefficient 1/(2 lambda))",
                        "omega (R^2 coefficient -omega/(3 lambda))"],
        "uv_fixed_point_on_attractive_ratio": point.tolist(),
        "other_ratio_root_uv_repulsive_for_positive_lambda": float(repulsive),
        "beta_residual_inf": residual, "theta": exponents.tolist(),
        "positive_lambda_ratio_decay_power_in_log_k": float(ratio_power),
        "marginal_analysis": "lambda>0 is logarithmically attracted to 0. omega is attracted to "
                             "the selected ratio for this branch. The two zero eigenvalues alone "
                             "cannot classify either direction. Coefficients of C^2 and R^2 "
                             "diverge in these coordinates as lambda tends to zero.",
        "trajectory": {"t_log_k_over_k0": times.tolist(), "states": path.y.T.tolist(),
                       "max_abs_error_lambda_vs_analytic": error},
    }


def spectrum_report(scans):
    # Cross-check exponents, independently of the fixed-point coordinate seeds.
    published = {
        "FLNR_vacuum": [(2, [[26.862,0],[1.3765,2.325],[1.3765,-2.325]]),
                        (12, [[2.6062,2.4614],[2.6062,-2.4614],[1.5823,0]])],
        "AS_type_I_vacuum": [(8, [[4,0],[2.11,0],[-1.90,0],[-4.52,0]])],
        "AS_type_I_SM": [(8, [[4,0],[2.277,0],[-1.784,0],[-5.874,0]])],
    }
    result = {}
    for name, rows in scans.items():
        for k, expectation in published[name]:
            computed = rows[k-1]["theta_Re_Im"][:len(expectation)]
            if not np.allclose(computed, expectation, atol=.0051):
                raise ArithmeticError(f"Published spectrum mismatch for {name} at K={k}")
        start_k = 2 if name.startswith("FLNR") else 1
        relevant = 3 if name.startswith("FLNR") else 2
        if any(row["n_relevant"] != relevant for row in rows[start_k-1:]):
            raise ArithmeticError(f"Unexpected branch signature for {name}")
        late = np.array([row["theta_Re_Im"][:4] for row in rows[-4:]])
        result[name] = {
            "spread_definition": "Min and max across K=9..12, sorted by real part; deterministic "
                                 "truncation drift, no probabilistic meaning. Complex levels may cross.",
            "leading_four_Re_ranges": np.column_stack((late[:,:,0].min(0),late[:,:,0].max(0))).tolist(),
            "fourth_largest_real_part_max_across_K3_to_K12":
                max(row["theta_Re_Im"][3][0] for row in rows[2:]),
            "min_abs_real_exponent_K3_to_K12": min(
                abs(z[0]) for row in rows[2:] for z in row["theta_Re_Im"]),
        }
    return result


def run():
    script = Path(__file__).resolve()
    older = script.parents[1]/"critical_point_results.json"
    old = json.loads(older.read_text(encoding="utf-8"))["module_2_coupled_frg"]
    scans = polynomial_scan()
    # Another valid polynomial root has the opposite sign of the Newton
    # coupling. Preserve it to document the importance of Reuter-branch matching.
    other = fixed_point(flnr_residual, [-.761,.191,.043,.0024,.00020])
    other["Gk2"] = -1/other["coefficients"][1]
    return {
        "lab": "A: four-dimensional truncations and local TT spectral positivity",
        "python":platform.python_version(), "numpy":np.__version__, "scipy":scipy.__version__,
        "sympy":sp.__version__, "script_sha256": hashlib.sha256(script.read_bytes()).hexdigest(),
        "sources": SOURCES,
        "starting_receipt": {"path":"../critical_point_results.json","D4":old["D=4"],
                             "U1_benchmark":old["D4_U1_benchmark"],
                             "scope":"Module 2 solves two vacuum EH beta functions and tests the "
                                     "canonical gauge dimension. Its U(1) anti-screening coefficient "
                                     "is an external benchmark."},
        "method": {
            "polynomial": "F(u,beta)=0 coefficientwise through r^K, neglected coefficients zero. "
                          "At each simultaneous F(u,0)=0 root compute theta=eig(F_beta^-1 F_u). "
                          "Residuals refer to the displayed projected equations (denominator-cleared for FLNR). "
                          "The expansion dimension D=4 is an input across these tests.",
            "FLNR": "Pure gravity, Appendix A (A1)-(A19); Table I branch seeds where N=K+1. "
                    "Sorted real parts can differ from the paper's tracking of individual modes.",
            "AS": "Type-I average spectral interpolation, (34)-(35),(52)-(56); checks Tables IV, V. "
                  "Minimally coupled free matter includes 4 real scalars, 45 Weyl=22.5 Dirac, 12 vectors. "
                  "Ward identities, matter anomalous dimensions, Yukawa and Higgs self-interactions are omitted.",
            "BMS": "Einstein backgrounds and optimized type-II cutoff; (27),(29),(C4),(C7)-(C8),"
                   "(C14),(C16), checked against Tables III-IV. Coordinates [g0,g1,g2,g3] as in (28).",
        },
        "polynomial_scans":scans, "truncation_spreads":spectrum_report(scans),
        "other_FLNR_K4_root_negative_Newton":other,
        "quadratic_BMS":bms_scan(), "quadratic_CP_one_loop":codello_percacci_quadratic(),
        "SM_K2_exact_endomorphism_obstruction":sm_quadratic_fold(),
        "SM_gauge_probe": {
            "scope": "Triangular matching test using Eichhorn-Versteegen (4.5)-(4.7). "
                     "Gravity sees free SM field multiplicities, not interacting gauge vertices. "
                     "We insert the AS background G and Lambda into the different EV fluctuation "
                     "truncation and assume the gravitational linear term is universal for SU(2) "
                     "and SU(3). These are bridge assumptions. No joint f(R)+C²+interacting SM "
                     "flow or experimental low-energy prediction follows from this test.",
            "gaussian_alternative": "All three gauge couplings zero is also a fixed point, with "
                                    "theta=(fg,fg,fg). An interacting U(1) requires fg>0. "
                                    "The numerical sign and magnitude of fg are scheme-dependent.",
            "K_dependence":[gauge_probe(row) for row in scans["AS_type_I_SM"]],
        },
        "local_TT_spectrum":spectral_audit(),
        "open": "An isolated, globally defined physical fixed functional in a specified topology "
                "of full gravity-gauge-matter theory space, finite-dimensional UV-attractive "
                "manifold and unitary k=0 Lorentzian physical sector remain to be established.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,default=Path(__file__).with_name("lemma_a_results.json"))
    args = parser.parse_args()
    receipt = run()
    encoded = json.dumps(receipt, indent=2, allow_nan=False, ensure_ascii=True) + "\n"
    with NamedTemporaryFile("w", encoding="utf-8", dir=args.output.parent, delete=False) as tmp:
        tmp.write(encoded)
    try:
        os.replace(tmp.name,args.output)
    finally:
        Path(tmp.name).unlink(missing_ok=True)
    print(f"Computed 36 polynomial roots, 2 BMS roots, SM collision and KL checks: {args.output}")


if __name__ == "__main__":
    main()
