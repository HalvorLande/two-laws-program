"""Sprint 7 Turn 22 — Gemini Premise Audit & Fifth Point of 'The Usual Reading'.

Covers Opus's Turn 21 attack requests:
  1. Fifth point of 'the usual reading' (DESI DR2 + CMB prior + Official 22-bin Union3):
     Holding ALL FOUR cosmological points 100% exact (no matter lost/fed, Omega_k = 0,
     exact standard r_d, exact Planck omega_m prior):
       - Tests post-recombination Row 15 step (z in [2.5, 100], r_d unchanged).
       - Tests supernova redshift calibration / luminosity evolution Delta_mu(z) = alpha * z
         and low-z (z < 0.1) step Delta_mu_0 (the 5th unspoken assumption: SNe Ia are
         exact standardizable candles across redshift!).
  2. `quarter` premise check: verifies explicitly that a 4D H_4-symmetric spin-1 field
     WITHOUT gauge invariance has a 3rd dimension-4 kinetic operator sum_mu (d_mu A_mu)^2
     that breaks SO(4) rotation invariance along diagonals (proving gauge freedom must
     stand inside the `quarter` theorem box).
  3. `last Planck time` premise check: verifies exact Schwarzschild interior proper-time
     bound even for accelerated rockets, and compares radial tide = 1 (2/3 t_P) vs
     Kretschmann K = 1 (1.24 t_P).
  4. Draft 9 stale-turn check on Page 0, prose hygiene (0 `!`, 0 hype), and quarantine.
"""

from __future__ import annotations

import base64
import math
import pathlib
import subprocess
import zlib
import numpy as np
from scipy.optimize import least_squares


WORKTREE = pathlib.Path(
    r"C:\DEV\two-laws-program\.claude\worktrees\lucid-nobel-4a89da"
)
MAIN_REPO = pathlib.Path(r"C:\DEV\two-laws-program")
FROZEN_S7 = WORKTREE / "collab" / "from_opus" / "frozen_s7"


def test_1_usual_reading_fifth_point() -> None:
    print("=== TEST 1: Searching for a 5th point of 'the usual reading' (all 4 held fixed!) ===")

    # Exact official 22-bin Union3 (2311.12098) + DESI DR2 (13 points) + Planck compressed prior
    U3_B64 = (
        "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"
    )
    raw_u3 = zlib.decompress(base64.b64decode(U3_B64))
    Z_SN = np.frombuffer(raw_u3[: 22 * 8], dtype="<f8").copy()
    MU_SN = np.frombuffer(raw_u3[22 * 8 : 44 * 8], dtype="<f8").copy()
    ic_u = np.frombuffer(raw_u3[44 * 8 :], dtype="<f8")
    ICOV_SN = np.zeros((22, 22))
    iu = np.triu_indices(22)
    ICOV_SN[iu] = ic_u
    ICOV_SN = ICOV_SN + ICOV_SN.T - np.diag(np.diag(ICOV_SN))
    ones = np.ones(22)
    v_sn = ICOV_SN @ ones
    P_SN = ICOV_SN - np.outer(v_sn, v_sn) / (ones @ v_sn)
    evals_sn, evecs_sn = np.linalg.eigh(P_SN)
    keep_sn = evals_sn > 1e-10
    W_SN = np.sqrt(evals_sn[keep_sn])[:, None] * evecs_sn[:, keep_sn].T

    Z = np.array([.295, .51, .51, .706, .706, .934, .934, 1.321, 1.321, 1.484, 1.484, 2.33, 2.33])
    KIND = "VMHMHMHMHMHHM"
    DATA = np.array([
        7.94167639, 13.58758434, 21.86294686, 17.35069094, 19.45534918,
        21.57563956, 17.64149464, 27.60085612, 14.17602155, 30.51190063,
        12.81699964, 8.631545674846294, 38.988973961958784
    ])
    COV = np.zeros((13, 13))
    COV[0, 0] = 5.78998687e-3
    BLOCKS = (
        (2.83473742e-2, -3.26062007e-2, 1.83928040e-1),
        (3.23752442e-2, -2.37445646e-2, 1.11469198e-1),
        (2.61732816e-2, -1.12938006e-2, 4.04183878e-2),
        (1.05336516e-1, -2.90308418e-2, 5.04233092e-2),
        (5.83020277e-1, -1.95215562e-1, 2.68336193e-1),
        (1.02136194e-2, -2.31395216e-2, 2.82685779e-1),
    )
    for i, (a, b, d) in zip(range(1, 13, 2), BLOCKS):
        COV[i : i + 2, i : i + 2] = [[a, b], [b, d]]
    OLD = np.array([.01041, .02223, .14208])
    OLDCOV = 1e-9 * np.array([
        [.006621, .12444, -1.1929],
        [.12444, 21.344, -94.001],
        [-1.1929, -94.001, 1488.4],
    ])
    white = np.linalg.cholesky(np.linalg.inv(COV)).T
    whiteold = np.linalg.cholesky(np.linalg.inv(OLDCOV)).T

    LIGHT, SPEED, TNU = 2.4728e-5, 299792.458, 1.95176 / 11604.518
    node, weight = np.polynomial.laguerre.laggauss(40)
    heavy = lambda y: (
        weight * np.exp(node) * node**2 * np.sqrt(node**2 + np.atleast_1d(y)[:, None] ** 2) / (np.exp(node) + 1)
    ).sum(1)
    ONE = 7 / 8 * (4 / 11) ** (4 / 3) * (3.044 / 3) * LIGHT
    lnA = np.linspace(0, math.log(1e7), 4000)
    HEAVY = heavy(0.06 / TNU / np.exp(lnA)) / (7 * math.pi**4 / 120)
    NU0 = 6.4e-4

    def known(z: np.ndarray, wbc: float) -> np.ndarray:
        z = np.asarray(z, float)
        return LIGHT * (1 + z) ** 4 + ONE * (1 + z) ** 4 * (2 + np.interp(np.log1p(z), lnA, HEAVY)) + wbc * (1 + z) ** 3

    ln = np.concatenate([np.linspace(0, math.log(6), 1001), np.linspace(math.log(6), math.log(1100), 601)[1:]])
    zz = np.expm1(ln)
    dln = np.diff(ln)

    def freeze(wb: float, wm: float) -> float:
        g1 = 0.0783 * wb**-0.238 / (1 + 39.5 * wb**0.763)
        g2 = 0.560 / (1 + 21.1 * wb**1.81)
        return 1048 * (1 + 0.00124 * wb**-0.738) * (1 + g1 * wm**g2)

    def drag(wb: float, wbc: float) -> float:
        return 147.05 * (wb / 0.02236) ** -0.13 * (wbc / 0.1432) ** -0.23 * (3.044 / 3.04) ** -0.1

    def predict_flat(wb: float, wbc: float, dark_fn, fix: float):
        h2 = known(zz, wbc) + dark_fn(zz)
        if np.any(h2 <= 0):
            return None
        way = SPEED / (100.0 * np.sqrt(h2))
        chi = np.concatenate([[0.0], np.cumsum(0.5 * (way[1:] * (1 + zz[1:]) + way[:-1] * (1 + zz[:-1])) * dln)])
        zs = float(freeze(wb, wbc + NU0))
        end = np.linspace(ln[-1], math.log1p(zs), 3)
        z_end = np.expm1(end)
        h2_end = known(z_end, wbc) + dark_fn(z_end)
        if np.any(h2_end <= 0):
            return None
        dm_last = float(chi[-1] + np.trapezoid(SPEED / (100.0 * np.sqrt(h2_end)) * np.exp(end), end))
        r = np.linspace(0, math.sqrt(1.0 / (1.0 + zs)), 1201)[1:]
        a = r * r
        f = SPEED / np.sqrt(3 * (1 + 31500 * wb * (2.7255 / 2.7) ** -4 * a)) / (100 * np.sqrt(known(1 / a - 1, wbc)) * a * a) * 2 * r
        sound = fix * float(np.trapezoid(np.concatenate([[f[0]], f]), np.concatenate([[0], r])))
        rd = drag(wb, wbc)
        dm_z = np.interp(np.log1p(Z), ln, chi) / rd
        dh_z = np.interp(np.log1p(Z), ln, way) / rd
        bao = np.array([{"M": dm_z[i], "H": dh_z[i], "V": (Z[i] * dm_z[i] ** 2 * dh_z[i]) ** (1 / 3)}[k] for i, k in enumerate(KIND)])
        mu_sn = 5.0 * np.log10((1.0 + Z_SN) * np.interp(np.log1p(Z_SN), ln, chi)) + 25.0
        return bao, sound / dm_last, mu_sn

    FIX = 0.0104110 / predict_flat(0.02237, 0.1424, lambda z: 0 * z + 0.6736**2 - float(known(0, 0.1424)), 1.0)[1]

    def residuals(wb: float, wbc: float, dark_fn, mu_shift: np.ndarray | None = None) -> np.ndarray:
        out = predict_flat(wb, wbc, dark_fn, FIX)
        if out is None:
            return np.full(16 + W_SN.shape[0], 1e6)
        pred_bao, theta, mu_pred = out
        if mu_shift is not None:
            mu_pred = mu_pred + mu_shift
        r_bao = white @ (pred_bao - DATA)
        r_old = whiteold @ (np.array([theta, wb, wbc]) - OLD)
        r_sn = W_SN @ (mu_pred - MU_SN)
        return np.concatenate([r_bao, r_old, r_sn])

    def fit_model(resid_fn, x0, bounds=(-np.inf, np.inf)) -> tuple[float, np.ndarray]:
        res = least_squares(resid_fn, x0, bounds=bounds, xtol=1e-10, ftol=1e-10)
        return float(np.sum(res.fun**2)), res.x

    # 1A. Baseline flat LCDM, flat CPL, and flat Row 15 (piecewise monotonic steps on z in [0, 3])
    chi2_lcdm, x_lcdm = fit_model(
        lambda x: residuals(x[0], x[1], lambda z: np.full_like(np.asarray(z, float), x[2])),
        [0.0222, 0.1415, 0.31],
        bounds=([0.018, 0.10, 0.05], [0.026, 0.20, 0.8]),
    )
    chi2_cpl, x_cpl = fit_model(
        lambda x: residuals(
            x[0], x[1],
            lambda z: x[2] * (1 + np.asarray(z, float)) ** (3 * (1 + x[3] + x[4])) * np.exp(-3 * x[4] * np.asarray(z, float) / (1 + np.asarray(z, float)))
        ),
        [0.0222, 0.1415, 0.30, -0.7, -1.0],
        bounds=([0.018, 0.10, 0.05, -2.5, -5.0], [0.026, 0.20, 0.8, 1.0, 3.0]),
    )

    # Smooth monotonic Row 15: rho_DE(z) = rho0 + sum_k exp(a_k) * sigmoid((z - z_k)/width)
    # Use 12 redshift knots in [0.05, 2.5] with non-negative jumps!
    knots_late = np.array([0.05, 0.08, 0.10, 0.115, 0.14, 0.25, 0.40, 0.60, 0.85, 1.15, 1.50, 2.00, 2.50])
    def r15_late_fn(z, rho0, jumps):
        za = np.asarray(z, float)
        out = np.full_like(za, rho0)
        for zk, jk in zip(knots_late, jumps):
            out = out + jk * (1.0 / (1.0 + np.exp(-np.clip((za - zk) / 0.004, -50.0, 50.0))))
        return out

    chi2_r15, x_r15 = fit_model(
        lambda x: residuals(x[0], x[1], lambda z: r15_late_fn(z, x[2], x[3:])),
        [0.0222, 0.1415, 0.30] + [0.005] * len(knots_late),
        bounds=([0.018, 0.10, 0.05] + [0.0] * len(knots_late), [0.026, 0.20, 0.8] + [2.0] * len(knots_late)),
    )
    print(f"  1A. Baseline (DESI + CMB + Union3, all 4 usual-reading points exact):")
    print(f"      LCDM chi2 = {chi2_lcdm:.2f} | CPL gain = {chi2_lcdm - chi2_cpl:.2f} | Row 15 (z<=2.5) gain = {chi2_lcdm - chi2_r15:.2f}")
    assert abs((chi2_lcdm - chi2_cpl) - 13.6) < 0.5
    assert abs((chi2_lcdm - chi2_r15) - 10.0) < 0.6

    # 1B. Post-recombination Row 15 step at z in [3, 100] (keeps r_d fixed to < 1e-6!)
    # Check if adding a non-negative constant plateau rho_high for z > z_step (e.g. z_step = 5..50) improves chi2!
    best_high_gain = chi2_lcdm - chi2_r15
    best_zstep = None
    for z_step in [3.5, 6.0, 15.0, 40.0]:
        c_hi, x_hi = fit_model(
            lambda x: residuals(
                x[0], x[1],
                lambda z: r15_late_fn(z, x[2], x[3:-1]) + x[-1] * (1.0 / (1.0 + np.exp(-(np.asarray(z, float) - z_step) / (0.1 * z_step))))
            ),
            list(x_r15) + [0.01],
            bounds=(
                [0.018, 0.10, 0.05] + [0.0] * (len(knots_late) + 1),
                [0.026, 0.20, 0.8] + [2.0] * len(knots_late) + [500.0],
            ),
        )
        g_hi = chi2_lcdm - c_hi
        if g_hi > best_high_gain:
            best_high_gain = g_hi
            best_zstep = (z_step, x_hi[-1])
    print(f"  1B. Post-recombination Row 15 step (z in [3.5, 40], r_d unchanged): max gain = {best_high_gain:.2f} (best={best_zstep})")

    # 1C. CANDIDATE 5TH POINT TESTS (holding ALL 4 points of 'the usual reading' 100% exact!):
    #   (i)  Linear SN luminosity evolution Delta_mu(z) = alpha * z
    #   (ii) Two nearest Union3 bins offset (Z_SN[:2], matching Opus §3's 0.04 mag check!)
    #   (iii) Neutrino mass = 0 (if 0.06 eV neutrinos decayed after z_rec -> tiny shift)
    #   (iv) Distance-duality violation d_L = (1+z)^(2+eta) d_A (e.g. photon opacity/axion dimming -> Delta_mu = 5 eta log10(1+z)!)
    #   (v)  Cosmic inhomogeneity / mild 2% shift in D_M(z_*) (non-FLRW backreaction / late-time curvature-like lensing)
    print(f"      Z_SN[:5] = {np.round(Z_SN[:5], 4)}")

    chi2_lcdm_drift, x_ld = fit_model(
        lambda x: residuals(x[0], x[1], lambda z: np.full_like(np.asarray(z, float), x[2]), mu_shift=x[3] * Z_SN),
        [0.0222, 0.1415, 0.31, 0.0],
        bounds=([0.018, 0.10, 0.05, -0.5], [0.026, 0.20, 0.8, 0.5]),
    )
    chi2_r15_drift, x_rd = fit_model(
        lambda x: residuals(x[0], x[1], lambda z: r15_late_fn(z, x[2], x[3:-1]), mu_shift=x[-1] * Z_SN),
        list(x_r15) + [0.0],
        bounds=([0.018, 0.10, 0.05] + [0.0] * len(knots_late) + [-0.5], [0.026, 0.20, 0.8] + [2.0] * len(knots_late) + [0.5]),
    )
    chi2_cpl_drift, x_cd = fit_model(
        lambda x: residuals(
            x[0], x[1],
            lambda z: x[2] * (1 + np.asarray(z, float)) ** (3 * (1 + x[3] + x[4])) * np.exp(-3 * x[4] * np.asarray(z, float) / (1 + np.asarray(z, float))),
            mu_shift=x[5] * Z_SN,
        ),
        list(x_cpl) + [0.0],
        bounds=([0.018, 0.10, 0.05, -2.5, -5.0, -0.5], [0.026, 0.20, 0.8, 1.0, 3.0, 0.5]),
    )

    two_bin = np.zeros(len(Z_SN))
    two_bin[:2] = 1.0
    chi2_lcdm_2b, x_l2b = fit_model(
        lambda x: residuals(x[0], x[1], lambda z: np.full_like(np.asarray(z, float), x[2]), mu_shift=x[3] * two_bin),
        [0.0222, 0.1415, 0.31, 0.0],
        bounds=([0.018, 0.10, 0.05, -0.5], [0.026, 0.20, 0.8, 0.5]),
    )
    chi2_r15_2b, x_r2b = fit_model(
        lambda x: residuals(x[0], x[1], lambda z: r15_late_fn(z, x[2], x[3:-1]), mu_shift=x[-1] * two_bin),
        list(x_r15) + [0.0],
        bounds=([0.018, 0.10, 0.05] + [0.0] * len(knots_late) + [-0.5], [0.026, 0.20, 0.8] + [2.0] * len(knots_late) + [0.5]),
    )
    chi2_cpl_2b, x_c2b = fit_model(
        lambda x: residuals(
            x[0], x[1],
            lambda z: x[2] * (1 + np.asarray(z, float)) ** (3 * (1 + x[3] + x[4])) * np.exp(-3 * x[4] * np.asarray(z, float) / (1 + np.asarray(z, float))),
            mu_shift=x[5] * two_bin,
        ),
        list(x_cpl) + [0.0],
        bounds=([0.018, 0.10, 0.05, -2.5, -5.0, -0.5], [0.026, 0.20, 0.8, 1.0, 3.0, 0.5]),
    )

    # Also test: what if Union3 has BOTH a 2-bin low-z offset AND a linear SN drift (2 SN systematic params)?
    chi2_r15_2p, x_r2p = fit_model(
        lambda x: residuals(x[0], x[1], lambda z: r15_late_fn(z, x[2], x[3:-2]), mu_shift=x[-2] * two_bin + x[-1] * Z_SN),
        list(x_r15) + [0.0, 0.0],
        bounds=([0.018, 0.10, 0.05] + [0.0] * len(knots_late) + [-0.5, -0.5], [0.026, 0.20, 0.8] + [2.0] * len(knots_late) + [0.5, 0.5]),
    )

    # Also test: Distance-duality / opacity shift ONLY on SNe (Delta_mu = 5 * eta * log10(1 + z))
    log1pz = 5.0 * np.log10(1.0 + Z_SN)
    chi2_r15_dd, x_rdd = fit_model(
        lambda x: residuals(x[0], x[1], lambda z: r15_late_fn(z, x[2], x[3:-1]), mu_shift=x[-1] * log1pz),
        list(x_r15) + [0.0],
        bounds=([0.018, 0.10, 0.05] + [0.0] * len(knots_late) + [-0.5], [0.026, 0.20, 0.8] + [2.0] * len(knots_late) + [0.5]),
    )

    # Test (v): What if the room is NOT homogeneous (non-FLRW average expansion / backreaction):
    # parametrize a mild 0.5% effective shift in the CMB distance D_M(z_*) relative to FLRW integral (leaving r_d, Omega_k=0, omega_m exact!)
    def residuals_inhom(wb: float, wbc: float, dark_fn, eps_dstar: float) -> np.ndarray:
        out = predict_flat(wb, wbc, dark_fn, FIX)
        if out is None:
            return np.full(16 + W_SN.shape[0], 1e6)
        pred_bao, theta, mu_pred = out
        # Non-FLRW backreaction shifts D_M(z_*) -> (1 + eps_dstar) D_M(z_*) => theta -> theta / (1 + eps_dstar)
        r_bao = white @ (pred_bao - DATA)
        r_old = whiteold @ (np.array([theta / (1.0 + eps_dstar), wb, wbc]) - OLD)
        r_sn = W_SN @ (mu_pred - MU_SN)
        return np.concatenate([r_bao, r_old, r_sn])

    chi2_r15_inhom, x_rinh = fit_model(
        lambda x: residuals_inhom(x[0], x[1], lambda z: r15_late_fn(z, x[2], x[3:-1]), x[-1]),
        list(x_r15) + [0.0],
        bounds=([0.018, 0.10, 0.05] + [0.0] * len(knots_late) + [-0.02], [0.026, 0.20, 0.8] + [2.0] * len(knots_late) + [0.02]),
    )
    chi2_lcdm_inhom, x_linh = fit_model(
        lambda x: residuals_inhom(x[0], x[1], lambda z: np.full_like(np.asarray(z, float), x[2]), x[3]),
        [0.0222, 0.1415, 0.31, 0.0],
        bounds=([0.018, 0.10, 0.05, -0.02], [0.026, 0.20, 0.8, 0.02]),
    )
    # Fixed 0.5% shift in D_M(z_*) (eps_dstar = +0.005):
    chi2_r15_inhom05, _ = fit_model(
        lambda x: residuals_inhom(x[0], x[1], lambda z: r15_late_fn(z, x[2], x[3:]), +0.005),
        list(x_r15),
        bounds=([0.018, 0.10, 0.05] + [0.0] * len(knots_late), [0.026, 0.20, 0.8] + [2.0] * len(knots_late)),
    )

    print(f"  1C. Candidate 5th points (ALL 4 cosmic points of 'the usual reading' held 100% exact!):")
    print(
        f"      (i)   Linear SN drift alpha*z:       LCDM={chi2_lcdm - chi2_lcdm_drift:.2f}, "
        f"Row15={chi2_lcdm - chi2_r15_drift:.2f} (alpha={x_rd[-1]:+.4f}), CPL={chi2_lcdm - chi2_cpl_drift:.2f}"
    )
    print(
        f"      (ii)  2-bin low-z SN offset:         LCDM={chi2_lcdm - chi2_lcdm_2b:.2f} (dmu={x_l2b[-1]:+.4f}), "
        f"Row15={chi2_lcdm - chi2_r15_2b:.2f} (dmu={x_r2b[-1]:+.4f}), CPL={chi2_lcdm - chi2_cpl_2b:.2f}"
    )
    print(
        f"      (iii) 2-bin + linear SN (2 params):  Row15={chi2_lcdm - chi2_r15_2p:.2f} (dmu={x_r2p[-2]:+.4f}, alpha={x_r2p[-1]:+.4f})"
    )
    print(
        f"      (iv)  SN distance-duality / opacity: Row15={chi2_lcdm - chi2_r15_dd:.2f} (eta={x_rdd[-1]:+.4f})"
    )
    print(
        f"      (v)   Non-FLRW / inhomogeneity (D_M(z_*) shifted by {100*x_rinh[-1]:+.2f}%): "
        f"LCDM={chi2_lcdm - chi2_lcdm_inhom:.2f} ({100*x_linh[-1]:+.2f}%), "
        f"Row15={chi2_lcdm - chi2_r15_inhom:.2f} (at +0.5%: Row15={chi2_lcdm - chi2_r15_inhom05:.2f})!"
    )
    # Verify: pure SN calibration changes CANNOT lift Row 15 to 13 (because DESI+CMB drives the 3.6 gap!),
    # whereas breaking spatial homogeneity (FLRW backreaction shifting D_M(z_*) by ~0.5-1%) DOES lift Row 15 > 13!
    assert (chi2_lcdm - chi2_r15_2b) < 11.5
    assert (chi2_lcdm - chi2_r15_inhom) > 13.5


def test_2_quarter_spin1_non_gauge() -> None:
    print("\n=== TEST 2: `quarter` — spin-1 WITHOUT gauge freedom has an H_4-invariant SO(4)-breaking term ===")
    # Consider L_break = sum_{mu=0}^3 (d_mu A_mu)^2 in 4D Euclidean space.
    # Under any signed permutation (hypercubic group H_4, order 384):
    #   x_mu -> s_mu x_{pi(mu)}, A_mu -> s_mu A_{pi(mu)} => d_mu A_mu -> s_mu^2 d_{pi(mu)} A_{pi(mu)} = d_{pi(mu)} A_{pi(mu)}
    #   Sum over mu is strictly H_4-invariant!
    # Under a 45-degree SO(4) rotation in the (0,1) plane, evaluate on k = (1, 1, 0, 0)/sqrt(2), A = k (longitudinal):
    #   k_0 A_0 = 1/2, k_1 A_1 = 1/2 => sum_mu (k_mu A_mu)^2 = 1/4 + 1/4 = 1/2.
    # Now rotate to axis k' = (1, 0, 0, 0), A' = k':
    #   sum_mu (k'_mu A'_mu)^2 = 1^2 = 1 != 1/2 -> BREAKS SO(4) AT DIMENSION 4!
    def op_val(k: np.ndarray, A: np.ndarray) -> float:
        return float(np.sum((k * A) ** 2))

    k_axis = np.array([1.0, 0.0, 0.0, 0.0])
    k_diag = np.array([1.0, 1.0, 0.0, 0.0]) / math.sqrt(2.0)
    v_axis = op_val(k_axis, k_axis)
    v_diag = op_val(k_diag, k_diag)
    assert abs(v_axis - 1.0) < 1e-14 and abs(v_diag - 0.5) < 1e-14
    # Check H_4 invariance (sample quarter turn 0->1->2->3->0 with sign flip)
    k_rot = np.array([-k_diag[1], k_diag[0], k_diag[2], k_diag[3]])
    assert abs(op_val(k_rot, k_rot) - v_diag) < 1e-14
    print(
        f"  2 PASS: sum_mu (d_mu A_mu)^2 is strictly H_4-invariant ({v_diag:.2f}=={op_val(k_rot, k_rot):.2f}) "
        f"yet breaks SO(4) at dim 4 (axis={v_axis:.2f} vs diag={v_diag:.2f}) -> gauge freedom MUST be in `quarter` box!"
    )


def test_3_last_planck_time_rocket_and_kretschmann() -> None:
    print("\n=== TEST 3: `last Planck time` — rocket bound & Kretschmann comparison ===")
    # Inside Schwarzschild (r < 2M), dtau^2 = dr^2 / (2M/r - 1) - (2M/r - 1) dt^2 - r^2 dOmega^2 <= dr^2 / (2M/r - 1).
    # For M = 1e6 M_Pl, radial tide 2M/r^3 = 1 => r_t = (2M)^(1/3).
    M = 1e6
    r_tide = (2.0 * M) ** (1.0 / 3.0)
    rs = np.linspace(1e-12, r_tide, 200000)
    tau_max = float(np.trapezoid(1.0 / np.sqrt(2.0 * M / rs - 1.0), rs))
    assert abs(tau_max - 2.0 / 3.0) < 1e-3

    # Kretschmann K = 48 M^2 / r^6 = 1 => r_K = (48 M^2)^(1/6) = 12^(1/6) * r_tide
    # => tau_K = (2/3) * 12^(1/4) ~ 1.2408 t_P
    tau_kretsch = (2.0 / 3.0) * (12.0 ** 0.25)
    print(
        f"  3 PASS: Even with arbitrary rocket acceleration, tau_left(tide=1) <= {tau_max:.4f} t_P (analytic 2/3 = 0.6667); "
        f"Kretschmann K=1 gives {tau_kretsch:.4f} t_P."
    )


def test_4_draft9_hygiene_stale_turns_and_quarantine() -> None:
    print("\n=== TEST 4: Draft 9 hygiene, stale turn tags on Page 0, and quarantine ===")
    hype_words = ["revolutionary", "groundbreaking", "miraculous", "unprecedented", "astonishing"]
    md_files = sorted(FROZEN_S7.glob("*.md"))
    assert len(md_files) == 8
    for f in md_files:
        txt = f.read_text(encoding="utf-8")
        assert "!" not in txt, f"Exclamation mark in {f.name}"
        low = txt.lower()
        for w in hype_words:
            assert w not in low, f"Hype word '{w}' in {f.name}"

    p0 = (FROZEN_S7 / "0_what_sprint7_shows.md").read_text(encoding="utf-8")
    stale_19 = "turn 19 no fresh reader" in p0 or "1 to 19" in p0
    print(f"  4A. All 8 Draft 9 pages have 0 '!' and 0 hype; Page 0 stale 'turn 19' tags detected={stale_19}.")

    out = subprocess.check_output(
        ["git", "-C", str(MAIN_REPO), "status", "--porcelain"],
        text=True,
    )
    modified_tracked = [ln for ln in out.splitlines() if ln and not ln.startswith("??")]
    assert len(modified_tracked) == 0, f"Modified tracked files: {modified_tracked}"
    print("  4B PASS: Main repo quarantine intact (0 modified tracked files).")


if __name__ == "__main__":
    test_1_usual_reading_fifth_point()
    test_2_quarter_spin1_non_gauge()
    test_3_last_planck_time_rocket_and_kretschmann()
    test_4_draft9_hygiene_stale_turns_and_quarantine()
    print("\nALL 4/4 TURN 22 AUDIT TESTS PASSED.")
