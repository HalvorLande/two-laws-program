"""
Sprint 23 Turn 6 — Independent Audit of Round 2 (P2 & P3):
  1) P3 W26: Verify Astra's exact deterministic Rule(50581, 41589, 74994299, 9135345) exits on the root line at step 1177
     (X=124, share=16, n=16 ln 2 ~ 11.09 >> mean border) while twins at s_262, s_328 land exactly on s_236, s_243
     (27- and 86-step reproducing loops, exponential growth rate lambda = 1.013763654...);
  2) P2 W21: Verify bare-energy white-floor counterexample h_i = Z_i + g X_i X_{i+1} on |0...0> gives exact flat
     S_0(k) = g^2 at EVERY k, plus exact 6/L^4 sharp-cube vs Theta(L^-5) Gaussian window variance for cubic link divergence;
  3) P2 LRS Bianchi IX vacuum escape from arbitrarily small initial volume v_0 = (a^2 b)^{1/3} -> 0 (a=2, b=1e-4, Lambda=3)
     with exact Hamiltonian constraint conservation;
  4) P2 W22 static-box mixture crossover at fill=1 (x* = 0.977016 beats pure heat; critical energy fraction 0.985763).

Run with: python -B -X utf8 -W error verification/probes_b/s23_t006_audit_p2_and_p3_loops.py
"""

import math
import numpy as np


def check_1_p3_deterministic_exponential_survival():
    """Independently verify Astra's W26 reproducing-loop counterexample on Opus's exact T4 Rule family."""
    A, B, A2, B2 = 50581, 41589, 74994299, 9135345
    share, X = 16, 124

    def swap(x, k):
        if x > 2:
            if k & 3 == 3:
                return x + 1, (k >> 2) << 3
            if k & 7 == 0:
                return x - 1, ((k >> 3) << 2) | 3
            return x, k
        return {(0, 0): (1, 0), (1, 0): (0, 0), (1, 1): (2, 0), (2, 0): (1, 1), (2, 3): (3, 0)}.get((x, k), (x, k))

    def stir(x, k, a, b):
        k = (k * a + b) & ((1 << x) - 1)
        return k ^ (k >> (x // 2 + 1))

    def parts(x, k):
        return x > 12 and (k & 3) in (1, 2) and ((k >> 3) & 1023) < share

    def forth(x, k):
        x, k = swap(x, k)
        return x, stir(x, k, A, B)

    def twin(x, k):
        return x, stir(x, k ^ (k >> 1), A2, B2)

    # Trace ONLY the single continuing root line from (0, 0) until x >= X
    states = [(0, 0)]
    x, k = 0, 0
    while x < X and len(states) <= 2000:
        x, k = forth(x, k)
        states.append((x, k))
    exit_step = len(states) - 1
    assert exit_step == 1177, f"Expected exit at 1177, got {exit_step}"

    # Verify twins at s_262 and s_328 exist and land EXACTLY on s_236 and s_243
    assert parts(*states[262]) and twin(*states[262]) == states[236]
    assert parts(*states[328]) and twin(*states[328]) == states[243]
    # From s_243, s_262 is reached in 19 steps -> twin goes to s_236 (step +1 = 20) -> 7 steps to s_243 = 27 steps!
    # From s_243, s_328 is reached in 85 steps -> twin goes to s_243 (step +1 = 86)!
    # Check directly that states[236] advances to states[243] in 7 steps:
    cur = states[236]
    for _ in range(7):
        cur = forth(*cur)
    assert cur == states[243]
    L1 = (262 - 243) + 1 + 7  # 27
    L2 = (328 - 243) + 1      # 86
    assert L1 == 27 and L2 == 86

    # Solve renewal equation lam^{-27} + lam^{-86} = 1
    lo, hi = 1.0, 1.1
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if mid ** (-L1) + mid ** (-L2) > 1.0:
            lo = mid
        else:
            hi = mid
    lam = 0.5 * (lo + hi)
    assert abs(lam - 1.013763654) < 1e-8, f"lam={lam:.12f}"

    print(f"Check 1 PASS: W26 fixed-rule root exits at {exit_step} yet spawns 27/86 reproducing loops (lambda={lam:.9f}).")


def check_2_p2_bare_energy_white_floor_and_window():
    """Independently verify Astra's W21 bare-energy white-floor counterexample and cubic divergence window scalings."""
    # (1) Periodic N-site spin chain in |0...0> with h_i = Z_i + g X_i X_{i+1}:
    # <h_i> = 1, centered dh_i |0...0> = g |...1_i 1_{i+1}...>.
    # For N >= 3, states |1_i 1_{i+1}> are mutually orthogonal across all i = 0..N-1!
    # So <0| dh_i dh_j |0> = g^2 delta_{ij} => exact Fourier spectrum S_0(k) = g^2 for EVERY k!
    N = 10
    g = 0.73
    dim = 1 << N
    psi0 = np.zeros(dim, dtype=float)
    psi0[0] = 1.0

    # Apply centered dh_i = (Z_i - 1) + g X_i X_{i+1} directly to |0...0>: (Z_i - 1)|0...0> = 0,
    # leaving g |1_i 1_{i+1}>! Compute exact N x N covariance matrix C_{ij} = <dh_i dh_j>.
    dh_vecs = np.zeros((N, dim), dtype=float)
    for i in range(N):
        j = (i + 1) % N
        idx = (1 << i) | (1 << j)
        dh_vecs[i, idx] = g
    cov = dh_vecs @ dh_vecs.T
    assert np.allclose(cov, (g * g) * np.eye(N), atol=1e-14)
    # Fourier power spectrum S_0(k) = (1/N) sum_{a,b} exp(-i k (a-b)) C_{ab} = g^2 for all k_m = 2 pi m / N!
    for m in range(N):
        k = 2.0 * math.pi * m / N
        phase = np.exp(-1j * k * np.arange(N))
        Sk = float(np.real(phase.conj() @ cov @ phase) / N)
        assert abs(Sk - g * g) < 1e-13

    # (2) 3D cubic lattice independent unit-variance link fluxes -> divergence rho(x) = sum_a (J_a(x) - J_a(x - e_a)):
    # Exact variance of average over sharp LxLxL cube:
    # Interior links cancel identically; 6 L^2 boundary faces each contribute variance 1; divide by L^6 -> 6 / L^4!
    # Smooth Gaussian filter W(x) ~ exp(-|x|^2 / (2 L^2)) normalized to sum=1:
    # By Parseval, var = (1/(2pi)^3) \int_{[-pi,pi]^3} (sum_a 4 sin^2(k_a/2)) exp(-L^2 |k|^2) d^3k
    # ~ (1/(2pi)^3) \int |k|^2 exp(-L^2 |k|^2) d^3k = 3 / (16 pi^{3/2} L^5) = Theta(L^-5)!
    # Check exact discrete Fourier sum on a fine 3D grid for L = 4 and L = 8: ratio should be close to 2^5 = 32!
    M = 64
    ks = 2.0 * math.pi * np.fft.fftfreq(M)
    kx, ky, kz = np.meshgrid(ks, ks, ks, indexing="ij")
    D2 = 4.0 * (np.sin(0.5 * kx) ** 2 + np.sin(0.5 * ky) ** 2 + np.sin(0.5 * kz) ** 2)
    k2 = kx * kx + ky * ky + kz * kz
    var_g4 = float(np.mean(D2 * np.exp(-(4.0 ** 2) * k2)))
    var_g8 = float(np.mean(D2 * np.exp(-(8.0 ** 2) * k2)))
    ratio_g = var_g4 / var_g8
    assert 31.0 < ratio_g < 33.0, f"Gaussian window ratio expected ~32 (L^-5), got {ratio_g}"

    # Sharp cube exact variance check via discrete Dirichlet kernel on M=64:
    # |W_cube(k)|^2 = prod_a [sin(L k_a / 2) / (L sin(k_a / 2))]^2
    def sharp_cube_var(L):
        def dir_sq(k):
            out = np.ones_like(k)
            nz = np.abs(k) > 1e-12
            out[nz] = (np.sin(0.5 * L * k[nz]) / (L * np.sin(0.5 * k[nz]))) ** 2
            return out
        W2 = dir_sq(kx) * dir_sq(ky) * dir_sq(kz)
        return float(np.mean(D2 * W2))

    v_c4 = sharp_cube_var(4)
    v_c8 = sharp_cube_var(8)
    assert abs(v_c4 - 6.0 / (4.0 ** 4)) < 1e-12
    assert abs(v_c8 - 6.0 / (8.0 ** 4)) < 1e-12

    print(f"Check 2 PASS: Bare-energy flat white spectrum S_0(k)=g^2, sharp cube 6/L^4, and Gaussian L^-5 (ratio={ratio_g:.2f}) verified.")


def check_3_p2_bianchi_ix_vacuum_escape_tiny_volume():
    """Independently verify Astra's LRS Bianchi IX vacuum escape from arbitrarily small initial volume
    (a(0) = 2.0, b(0) = 1e-4 -> v_0 = 0.0737 << 1, Lambda = 3) with exact Hamiltonian constraint conservation!
    """
    a0 = 2.0
    b0 = 1e-4
    r0 = b0 / a0
    # Constraint: p^2 + 2 p q + (4 - r^2) / a^2 = 3. At p = q: 3 p^2 = 3 - (4 - r^2)/a^2
    p0 = math.sqrt(1.0 - (4.0 - r0 * r0) / (3.0 * a0 * a0))
    q0 = p0
    y = np.array([a0, b0, p0, q0])

    def rhs(s):
        a, b, p, q = s
        r = b / a
        da = p * a
        db = q * b
        dp = 3.0 - (2.0 * p + q) * p - (4.0 - 2.0 * r * r) / (a * a)
        dq = 3.0 - (2.0 * p + q) * q - (2.0 * r * r) / (a * a)
        return np.array([da, db, dp, dq])

    def constraint_err(s):
        a, b, p, q = s
        r = b / a
        return abs(p * p + 2.0 * p * q + (4.0 - r * r) / (a * a) - 3.0)

    assert constraint_err(y) < 1e-14
    dt = 0.002
    max_cerr = 0.0
    max_r = r0
    for _ in range(3000):  # t = 6.0
        k1 = rhs(y)
        k2 = rhs(y + 0.5 * dt * k1)
        k3 = rhs(y + 0.5 * dt * k2)
        k4 = rhs(y + dt * k3)
        y = y + (dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)
        max_cerr = max(max_cerr, constraint_err(y))
        max_r = max(max_r, y[1] / y[0])
        assert y[2] >= 0.499, f"Bootstrap p >= 1/2 failed: p={y[2]}"

    a_end, b_end, p_end, q_end = y
    v0 = (a0 * a0 * b0) ** (1.0 / 3.0)
    v_end = (a_end * a_end * b_end) ** (1.0 / 3.0)
    assert max_cerr < 1e-10, f"Constraint drift: {max_cerr}"
    assert max_r < 1.0 and abs(p_end - 1.0) < 1e-3 and abs(q_end - 1.0) < 1e-3
    assert v_end > 20.0 * v0

    print(
        f"Check 3 PASS: LRS IX vacuum escapes from tiny v_0={v0:.4f} to v(6)={v_end:.1f} "
        f"(p={p_end:.5f}, q={q_end:.5f}, max r={max_r:.4f}, constraint err={max_cerr:.2e})."
    )


def check_4_p2_static_box_mixture_crossover():
    """Independently verify Astra's W22 static-box mixture gain f(x; c) = x^2 + c[(1-x)^{3/4} - 1]
    at c = fill = 1 (beats pure heat at x* = 0.977016) and critical energy fraction 0.985763.
    """
    # Derivative f'(x) = 2 x - (3/4) c (1 - x)^{-1/4} = 0 => (1 - x)^{1/4} = 3 c / (8 x)
    def max_gain_for_c(c):
        # Solve 2 x (1 - x)^{1/4} = 3 c / 4 on (0.8, 1.0) where the local maximum lives!
        # Note g(x) = 2 x (1-x)^{1/4} peaks at x = 4/5 = 0.8 (value 2 * 0.8 * 0.2^{1/4} = 1.0699844...).
        # For c < 4/3 * 1.0699844 = 1.4266, there is a unique local maximum on (0.8, 1).
        lo, hi = 0.8, 1.0 - 1e-14
        for _ in range(100):
            mid = 0.5 * (lo + hi)
            if 2.0 * mid * ((1.0 - mid) ** 0.25) > 0.75 * c:
                lo = mid
            else:
                hi = mid
        x_star = 0.5 * (lo + hi)
        val = x_star * x_star + c * (((1.0 - x_star) ** 0.75) - 1.0)
        return x_star, val

    # At c = fill = 1: exact stationary maximum is x_1 = 0.978422 (gain = 0.013610 > 0),
    # and the transition point x_crit = 0.977016 also beats pure heat at c = 1 (gain = 0.01358 > 0)!
    x1, g1 = max_gain_for_c(1.0)
    assert abs(x1 - 0.978422) < 1e-5 and g1 > 0.013, f"At fill=1: x1={x1:.6f}, gain={g1:.6f}"

    # Find transition c_crit where max_gain_for_c(c) = 0:
    # For a sub-region at fixed T (fixed density rho), E_sub = eta * E_room => S_rad ~ eta, S_BH ~ eta^2,
    # so c(eta) = fill / eta => eta_crit = 1 / c_crit (and Hawking's E*T = 1 / (3 pi c_crit) = 0.104591)!
    lo, hi = 1.0, 1.1
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        _, gv = max_gain_for_c(mid)
        if gv > 0.0:
            lo = mid
        else:
            hi = mid
    c_crit = 0.5 * (lo + hi)
    x_crit, _ = max_gain_for_c(c_crit)
    eta_crit = 1.0 / c_crit
    et_hawking = 1.0 / (3.0 * math.pi * c_crit)
    assert abs(x_crit - 0.977016) < 1e-5, f"x_crit={x_crit:.6f}"
    assert abs(eta_crit - 0.985763) < 1e-5, f"c_crit={c_crit:.6f}, eta_crit={eta_crit:.6f}"
    assert abs(et_hawking - 0.104591) < 1e-5, f"ET={et_hawking:.6f}"

    print(
        f"Check 4 PASS: Static-box mixture at fill=1 peaks at x1={x1:.6f} (gain={g1:.5f}); "
        f"transition at x_crit={x_crit:.6f}, c_crit={c_crit:.6f}, eta_crit={eta_crit:.6f}, E*T={et_hawking:.6f}."
    )


if __name__ == "__main__":
    check_1_p3_deterministic_exponential_survival()
    check_2_p2_bare_energy_white_floor_and_window()
    check_3_p2_bianchi_ix_vacuum_escape_tiny_volume()
    check_4_p2_static_box_mixture_crossover()
    print("4/4 checks passed")
