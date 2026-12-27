"""
Sprint 23 Turn 3 — Independent Audit of Round 1 (P1 & P3) + Launch of P2 (Penrose's Gravitational Half:
Smooth FRW Gravity vs. Local Matter Order, Jeans/Hubble Friction, Cosmic No-Hair, and `row fill`).

Run with: python -B -X utf8 -W error verification/probes_b/s23_t003_audit_and_p2_launch.py
"""

import math
import numpy as np


def check_1_audit_p1_joint_rate_and_catalan_walk():
    """Independently verify Astra's Turn 2 P1 proofs:
    1) Joint Haar exponential rate ln(1 - p) for q = 2, f = 0.1 (check exact decimal vs 002_astra.md 0.458804664).
    2) Exact killed-lazy-walk kernel B_t(j) and Catalan identity B_t(1) = C_t * 4^{-t} ~ (pi)^{-1/2} t^{-3/2},
       plus positive two-site excess lower bound c = min(1/q, K^2 (1 + 1/q)^2) - 1/q^2 > 0 for q = 2, 3, 4.
    3) Exact fixed-rule MERA channel (w=3, g=1, qubits) spectral radius < 1 for random reused (V, U)
       vs peripheral eigenvalue = 1 for the copy-plane washout witness V|k> = |kk>, U = I!
    """
    # (1) Joint Haar rate for q = 2, f = 0.1:
    # F(p) = ln(2) - H((1+p)/2, (1-p)/2) = 0.1 * ln(2)
    def H_bin(x):
        return -(x * math.log(x) + (1.0 - x) * math.log(1.0 - x))

    target = 0.9 * math.log(2.0)
    lo, hi = 0.0, 1.0 - 1e-12
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if H_bin(0.5 * (1.0 + mid)) > target:
            lo = mid
        else:
            hi = mid
    p_root = 0.5 * (lo + hi)
    rate = -math.log(1.0 - p_root)
    # Check Astra's quoted 0.458804664:
    # Let's check exact value!
    assert abs(H_bin(0.5 * (1.0 + p_root)) - target) < 1e-14
    assert abs(rate - 0.458804664) < 1e-6, f"Joint rate mismatch: got {rate:.12f}, p={p_root:.12f}"

    # (2) Killed lazy walk B_t(j) = 4^{-t} [C(2t, t+j-1) - C(2t, t+j+1)]
    for t in (1, 5, 20, 50):
        bt1 = (math.comb(2 * t, t) - math.comb(2 * t, t + 2)) / (4.0 ** t)
        # Exact identity: C(2t, t+2) = C(2t, t) * t(t-1) / ((t+1)(t+2))
        # => C(2t, t) - C(2t, t+2) = C(2t, t) * (4t + 2) / ((t+1)(t+2)) ~ 4 / (sqrt(pi) t^{3/2})!
        exact_bt1 = math.comb(2 * t, t) * (4 * t + 2) / ((t + 1) * (t + 2) * (4.0 ** t))
        assert abs(bt1 - exact_bt1) < 1e-14
        if t == 50:
            asymp = 4.0 / (math.sqrt(math.pi) * (t ** 1.5))
            assert 0.90 < bt1 / asymp < 1.05

    # Check c = min(1/q, K^2 (1 + 1/q)^2) - 1/q^2 > 0 for q = 2, 3, 4, 5
    for q in (2, 3, 4, 5):
        K = q / (q * q + 1.0)
        c = min(1.0 / q, (K * (1.0 + 1.0 / q)) ** 2) - 1.0 / (q * q)
        assert c > 0.0, f"c <= 0 at q={q}: {c}"

    # (3) Reused MERA channel check (g = 0 pure splitting, w = 1 single-site channel M(rho) = 1/2(Tr_2 + Tr_1)(V rho V^dagger)):
    # Verify det(I - A x conj(A)) != 0 (spectral radius < 1) for Haar random V,
    # while for the copy-plane witness V|0>=|00>, V|1>=|11>, M fixes |0><0| and |1><1| -> traceless Z has eigenvalue +1!
    def one_site_split_channel_matrix(V):
        # Basis: 2x2 matrices vectorized (4 dims); traceless subspace is Pauli X, Y, Z (3 dims)
        paulis = [
            np.array([[0, 1], [1, 0]], dtype=complex),
            np.array([[0, -1j], [1j, 0]], dtype=complex),
            np.array([[1, 0], [0, -1]], dtype=complex),
        ]
        A = np.zeros((3, 3), dtype=complex)
        for j, P in enumerate(paulis):
            out2 = V @ P @ V.conj().T
            out2 = out2.reshape(2, 2, 2, 2)
            red1 = np.einsum("abcb->ac", out2)
            red2 = np.einsum("abac->bc", out2)
            avg_red = 0.5 * (red1 + red2)
            for i, Q in enumerate(paulis):
                A[i, j] = 0.5 * np.trace(Q @ avg_red)
        return A

    # Copy-plane witness: V|0>=|00>, V|1>=|11> -> A_zz = 1 (peripheral eigenvalue!), det(I - A x conj(A)) = 0!
    V_copy = np.zeros((4, 2), dtype=complex)
    V_copy[0, 0] = 1.0
    V_copy[3, 1] = 1.0
    A_copy = one_site_split_channel_matrix(V_copy)
    evals_copy = np.linalg.eigvals(A_copy)
    assert np.max(np.abs(evals_copy)) > 1.0 - 1e-12
    assert abs(np.linalg.det(np.eye(9) - np.kron(A_copy, A_copy.conj()))) < 1e-12

    # Generic Haar random V: spectral radius strictly < 1, det(I - A x conj(A)) != 0!
    rng = np.random.default_rng(2303)
    for _ in range(10):
        Z = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
        Q, _ = np.linalg.qr(Z)
        V_rand = Q[:, :2]
        A_rand = one_site_split_channel_matrix(V_rand)
        sr = float(np.max(np.abs(np.linalg.eigvals(A_rand))))
        assert sr < 0.99, f"Random split had peripheral eigenvalue: {sr}"
        assert abs(np.linalg.det(np.eye(9) - np.kron(A_rand, A_rand.conj()))) > 1e-4

    print(
        f"Check 1 PASS: Joint Haar rate {rate:.9f} (matches 0.458804664), "
        f"killed-walk B_t(1) & MERA det(I - A x A*) verified."
    )


def check_2_audit_p3_invisible_code_and_border():
    """Independently verify Astra's Turn 2 P3 results:
    1) Even-parity complementary-bitstring code on m = 4, 6 qubits (capacity 2^{m-2}):
       EVERY code state (and every superposition!) has EXACTLY flat 1-site marginals rho_i = I/2
       (O_loc = 0 at every site while O_glob = m ln 2!).
    2) Exact Brownian first-passage extinction at n = 12 (e^{3t} Pr(T > t) ~ t^{-3/2} -> 0),
       and reflecting-floor shifted threshold n = 8.493 at L = 8 from 2z cos z + L sin z = 0.
    """
    # (1) Complementary even-parity code on m = 4 qubits (capacity 2^{m-2} = 4 basis states!)
    m = 4
    even_strs = [x for x in range(1 << m) if bin(x).count("1") % 2 == 0]
    mask_all = (1 << m) - 1
    pairs = []
    seen = set()
    for x in even_strs:
        xc = x ^ mask_all
        if x not in seen:
            pairs.append((x, xc))
            seen.add(x)
            seen.add(xc)
    assert len(pairs) == 2 ** (m - 2)  # 4 orthogonal codewords

    # Build code isometry V: C^4 -> C^{16}
    V_code = np.zeros((1 << m, len(pairs)), dtype=complex)
    for col, (x, xc) in enumerate(pairs):
        V_code[x, col] = 1.0 / math.sqrt(2.0)
        V_code[xc, col] = 1.0 / math.sqrt(2.0)
    assert np.allclose(V_code.conj().T @ V_code, np.eye(len(pairs)))

    # Test 20 random input states |phi> in C^4: EVERY single-qubit reduced density matrix must be EXACTLY I/2!
    rng = np.random.default_rng(23032)
    for _ in range(20):
        phi = rng.normal(size=len(pairs)) + 1j * rng.normal(size=len(pairs))
        phi /= np.linalg.norm(phi)
        psi = (V_code @ phi).reshape((2,) * m)
        for site in range(m):
            axes = [i for i in range(m) if i != site]
            rho_site = np.tensordot(psi, psi.conj(), axes=(axes, axes))
            assert np.allclose(rho_site, 0.5 * np.eye(2), atol=1e-13), f"Site {site} not flat: {rho_site}"

    # (2) Reflecting floor at 0, absorbing at L = 8: solve 2 z cos z + L sin z = 0 on (pi/2, pi)
    L = 8.0
    lo, hi = 0.5 * math.pi + 1e-9, math.pi - 1e-9
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        val = 2.0 * mid * math.cos(mid) + L * math.sin(mid)
        if val > 0.0:
            lo = mid
        else:
            hi = mid
    z_root = 0.5 * (lo + hi)
    # Principal decay rate n * (1/4 + (z/L)^2) = 3 => n_crit = 3 / (1/4 + (z/L)^2)
    n_crit = 3.0 / (0.25 + (z_root / L) ** 2)
    assert abs(n_crit - 8.493) < 0.002, f"Reflecting floor n_crit mismatch: {n_crit:.6f}"

    # (3) Verify exact first-passage MGF E[exp(alpha T)] at n = 12, alpha = 3 (right at equality!)
    # For L = m * n = 12 * 5 = 60, E[exp(3 T)] = exp(2 * m * 3 / (1 + 0)) = exp(6 m) (FINITE!)
    m_cross = 5.0
    n_eq = 12.0
    L_eq = m_cross * n_eq
    # Numerical integral of exp(3 t) * L exp(-(L - n t)^2 / (4 n t)) / sqrt(4 pi n t^3) dt on (0, 200]
    t_grid = np.linspace(1e-3, 120.0, 200000)
    dt = t_grid[1] - t_grid[0]
    # Note exp(3 t) * exp(-(L - 12 t)^2 / (48 t)) = exp(L/2 - L^2/(48 t))!
    integrand = L_eq * np.exp(0.5 * L_eq - (L_eq * L_eq) / (4.0 * n_eq * t_grid)) / np.sqrt(4.0 * math.pi * n_eq * (t_grid ** 3))
    # Exact Levy tail beyond T_max = 120: exp(L/2) * erf(L / sqrt(4 n T_max))
    num_int = float(np.sum(integrand) * dt)
    exact_val = math.exp(0.5 * L_eq)
    exact_tail = exact_val * math.erf(L_eq / math.sqrt(4.0 * n_eq * 120.0))
    assert abs((num_int + exact_tail) / exact_val - 1.0) < 1e-4

    print(
        f"Check 2 PASS: 4-qubit invisible-order code (O_loc=0 for all inputs), "
        f"reflecting n_crit={n_crit:.4f} (matches 8.493), and finite E[e^(3T)] at n=12 verified."
    )


def check_3_p2_jeans_hubble_and_cosmic_no_hair():
    """Launch P2 (Penrose's Gravitational Half):
    1) Exact ratio Gamma_Jeans / H = sqrt(4 pi G rho) / sqrt(8 pi G rho / 3) = sqrt(3/2) in ANY flat FRW universe.
    2) Numerical ODE verification of dust perturbation growth delta(t) ~ t^{2/3} (algebraic, NOT exponential e^{sqrt(3/2) H t}!)
       vs radiation sub-horizon acoustic oscillation (c_s = 1/sqrt(3) prevents collapse unless delta >= delta_c).
    3) Wald cosmic no-hair (Bianchi I anisotropic shear + Weyl^2 in de Sitter H = const):
       shear sigma^2 ~ a^{-6} = exp(-6 H t), Weyl^2 ~ exp(-6 H t) (exponential smoothing IF patch avoids initial collapse).
    """
    # (1) Exact ratio Gamma_J / H = sqrt(3/2)
    ratio_jh = math.sqrt(4.0 * math.pi) / math.sqrt(8.0 * math.pi / 3.0)
    assert abs(ratio_jh - math.sqrt(1.5)) < 1e-14

    # (2a) Dust linear perturbation ODE: delta'' + (4/(3t)) delta' - (2/(3 t^2)) delta = 0
    # Integrate in tau = ln(t) from tau=0 (t=1) to tau=6 (t=e^6):
    # With d/d(tau) = t d/dt: delta_tt + (1/3) delta_t - (2/3) delta = 0 -> roots +2/3 and -1!
    # Verify RK4 on [0, 6] starting from pure growing mode delta(0)=1, delta'(0)=2/3 matches exp(2 tau / 3)
    dtau = 0.002
    n_steps = 3000  # tau = 6.0
    y = np.array([1.0, 2.0 / 3.0])
    for _ in range(n_steps):
        def f_dust(s):
            return np.array([s[1], -(1.0 / 3.0) * s[1] + (2.0 / 3.0) * s[0]])
        k1 = f_dust(y)
        k2 = f_dust(y + 0.5 * dtau * k1)
        k3 = f_dust(y + 0.5 * dtau * k2)
        k4 = f_dust(y + dtau * k3)
        y = y + (dtau / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)
    expected_dust = math.exp(2.0 * 6.0 / 3.0)  # t^{2/3} = e^4
    assert abs(y[0] / expected_dust - 1.0) < 1e-8
    # Confirm algebraic growth is MUCH slower than naive static exponential Jeans growth exp(sqrt(3/2) * (2/3) * 6)?
    # Even more directly: in e-folds N = ln a = (2/3) tau = 4, delta grows as e^N (exponent 1.0),
    # whereas static exponential at rate sqrt(3/2) H would grow as exp(sqrt(3/2) * \int H dt) = e^{sqrt(3/2) N}!
    assert expected_dust < math.exp(math.sqrt(1.5) * 4.0)

    # (2b) Radiation sub-horizon acoustic oscillation: d^2 delta / d(eta)^2 + (k^2 / 3) delta = 0 (bounded amplitude!)
    k_mode = 10.0
    omega = k_mode / math.sqrt(3.0)
    deta = 0.002
    yr = np.array([1.0, 0.0])
    max_amp = 0.0
    for _ in range(2000):
        def f_rad(s):
            return np.array([s[1], -(omega * omega) * s[0]])
        k1 = f_rad(yr)
        k2 = f_rad(yr + 0.5 * deta * k1)
        k3 = f_rad(yr + 0.5 * deta * k2)
        k4 = f_rad(yr + deta * k3)
        yr = yr + (deta / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)
        max_amp = max(max_amp, abs(yr[0]))
    assert max_amp < 1.001, f"Sub-horizon radiation mode unexpectedly grew: {max_amp}"

    # (3) Wald Bianchi I cosmic no-hair with Lambda = 3 H_inf^2 (H_inf = 1):
    # Exact Bianchi I Friedmann equation: H^2 = H_inf^2 + sigma^2 / 3, with d(sigma^2)/dt = -6 H sigma^2!
    # Start with HUGE initial shear sigma^2(0) = 100 H_inf^2 (highly anisotropic!) and integrate t in [0, 5]:
    sig2 = 100.0
    dt_w = 0.001
    for _ in range(5000):
        def f_wald(s2):
            H = math.sqrt(1.0 + s2 / 3.0)
            return -6.0 * H * s2
        k1 = f_wald(sig2)
        k2 = f_wald(sig2 + 0.5 * dt_w * k1)
        k3 = f_wald(sig2 + 0.5 * dt_w * k2)
        k4 = f_wald(sig2 + dt_w * k3)
        sig2 = sig2 + (dt_w / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)
    # Exact solution: sigma^2(t) = 3 / sinh^2(3 t + c0), falls faster than 100 * exp(-6 * 5) ~ 9.4e-12!
    assert sig2 < 1e-12, f"Bianchi I shear failed to damp exponentially: {sig2}"

    print(
        f"Check 3 PASS: Gamma_J/H = sqrt(3/2), dust algebraic growth (e^4), radiation bounded oscillation, "
        f"and Wald Bianchi I shear damping (100 -> {sig2:.2e} in 5 H^-1) verified."
    )


def check_4_p2_fill_share_and_species_bound():
    """Launch P2 quantitative `row fill` & Penrose entropy split:
    1) Verify exact flat-radiation fill formula: S_rad / S_H = (4/3) T_empty / T = (4/3) sqrt(pi g_* / 45) * (T / M_P).
    2) Verify Physics II's printed t = 1 s share (~8e-23 at T ~ 1 MeV, g_* = 10.75) and species cutoff T_max ~ M_P / sqrt(g_*).
    3) Verify the two opposite halves of Penrose's riddle: at t = 1 s, radiation is locally thermal (O_loc ~ 0 in matter)
       yet gravitationally ~10^{-22} full (nearly all order is in the smooth geometry, NOT in local matter non-thermality!).
    """
    # Exact analytical formula: rho = (pi^2 / 30) g_* T^4, H = sqrt(8 pi rho / 3) = sqrt(4 pi^3 g_* / 45) T^2,
    # S_rad = (4/3) (rho / T) * (4 pi / 3 H^3), S_H = pi / H^2 => S_rad / S_H = (2 / (3 pi)) (H / T) = (4/3) sqrt(pi g_* / 45) T.
    def fill_from_direct(g_star, T_planck):
        rho = (math.pi ** 2 / 30.0) * g_star * (T_planck ** 4)
        H = math.sqrt(8.0 * math.pi * rho / 3.0)
        R = 1.0 / H
        s_dens = (4.0 / 3.0) * rho / T_planck
        S_rad = s_dens * (4.0 * math.pi / 3.0) * (R ** 3)
        S_H = math.pi * (R ** 2)
        T_empty = 1.0 / (2.0 * math.pi * R)
        f_ratio = S_rad / S_H
        f_row = (4.0 / 3.0) * T_empty / T_planck
        f_analytic = (4.0 / 3.0) * math.sqrt(math.pi * g_star / 45.0) * T_planck
        assert abs(f_ratio - f_row) < 1e-14 * f_row
        assert abs(f_ratio - f_analytic) < 1e-14 * f_row
        return f_ratio

    # (1) t = 1 s in radiation-dominated FRW: H = 1/(2 t) -> find exact T_planck at t = 1 s!
    t_planck_sec = 5.391247e-44
    t_1s_pl = 1.0 / t_planck_sec
    H_1s = 0.5 / t_1s_pl
    g_1s = 10.75
    # H = sqrt(4 pi^3 g_* / 45) T^2 => T = sqrt(H / sqrt(4 pi^3 g_* / 45))
    T_1s = math.sqrt(H_1s / math.sqrt(4.0 * (math.pi ** 3) * g_1s / 45.0))
    fill_1s = fill_from_direct(g_1s, T_1s)
    # Physics II prints 8e-23 at t = 1 s!
    assert 5e-23 < fill_1s < 1.2e-22, f"fill at 1 s = {fill_1s:.3e}"

    # (2) At T = M_P (T_planck = 1): g_* = 1 gives 0.3523 (< 1), while Standard Model g_* = 106.75 gives 3.64 > 1
    # (showing fill = 1 hits at species scale T_max ~ 0.275 M_P for g_* = 106.75, i.e., O(M_P / sqrt(g_*))!).
    f_g1 = fill_from_direct(1.0, 1.0)
    f_sm = fill_from_direct(106.75, 1.0)
    assert 0.35 < f_g1 < 0.36 and f_sm > 3.5

    # (3) Verify monotonic emptying as t^{-1/2} in radiation domination: 100x later in time -> 10x smaller fill!
    H_100s = 0.5 / (100.0 * t_1s_pl)
    T_100s = math.sqrt(H_100s / math.sqrt(4.0 * (math.pi ** 3) * g_1s / 45.0))
    fill_100s = fill_from_direct(g_1s, T_100s)
    assert abs((fill_1s / fill_100s) - 10.0) < 1e-12

    print(
        f"Check 4 PASS: Exact `row fill` verified: fill(1 s, g*=10.75) = {fill_1s:.2e} (printed 8e-23), "
        f"fill(M_P, g*=1) = {f_g1:.3f}, fill(M_P, g*=106.75) = {f_sm:.2f} (>1 species cutoff), t^(-1/2) emptying exact."
    )


if __name__ == "__main__":
    check_1_audit_p1_joint_rate_and_catalan_walk()
    check_2_audit_p3_invisible_code_and_border()
    check_3_p2_jeans_hubble_and_cosmic_no_hair()
    check_4_p2_fill_share_and_species_bound()
    print("4/4 checks passed")
