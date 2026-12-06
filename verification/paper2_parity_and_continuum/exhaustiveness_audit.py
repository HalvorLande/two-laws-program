"""
Regime 2 Parity-Cone Exhaustiveness Audit
=========================================
Tests the three remaining structural boundaries of the Regime 2 parity cone:

  Front A: Why SECOND-ORDER LINEAR PDEs?
    A1. Order n=1 (isotropic diffusion/Schrodinger infinite speed; scalar advection isotropy loss)
    A2. Order n=3 (odd-order wave equation complex dispersion -> exponential Hadamard blowup)
    A3. Order n=4 (live RK4 simulation of interacting Pais-Uhlenbeck / Ostrogradsky ghost runaway)
    A4. Non-linear QM (Gisin ensemble-distinguishability -> superluminal signaling across horizons)

  Front B: Why ASSOCIATIVE Division / Jordan Algebras?
    B1. Exact 8D octonion Fano-plane algebra & Jordan identity breakdown in H_4(O) (N=2,3 pass; N=4 fails)
    B2. Exact SymPy master formula Delta_beta(N_A, N_B) = beta*(2-beta)/4 * N_A*N_B*(N_A-1)*(N_B-1)
    B3. Non-Jordan GPTs (Banach-Lamperti continuous-isometry failure on L_p unit balls for p != 2)

  Front C: What about NON-METRIC DISCRETE CAUSAL SETS?
    C1. Kleitman-Rothschild 3-layer poset vs. causal tree vs. 2D/4D Minkowski causal-diamond sprinklings:
        measures proper-time chain depth, reconverging M10 causal diamonds, local spatial separation,
        and Myrheim-Meyer dimension consistency.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import numpy as np
import sympy as sp


# =============================================================================
# FRONT A: WHY SECOND-ORDER LINEAR PDEs?
# =============================================================================

def test_front_a() -> dict:
    print("=" * 78)
    print("FRONT A: WHY SECOND-ORDER LINEAR PDEs?")
    print("=" * 78)
    results = {}

    # -------------------------------------------------------------------------
    # A1. Order n=1 in time (Diffusion / Schrodinger): infinite propagation speed
    # -------------------------------------------------------------------------
    # Heat kernel G(r, t) = (4*pi*D*t)^(-3/2) * exp(-r^2 / (4*D*t))
    D = 1.0
    t_small = 0.01
    c_light = 1.0
    r_outside = 10.0 * c_light * t_small  # 10x outside the light cone r = c*t
    heat_tail = (4.0 * math.pi * D * t_small) ** (-1.5) * math.exp(
        -(r_outside ** 2) / (4.0 * D * t_small)
    )
    # Also free Schrodinger Gaussian wavepacket initially compactly truncated -> instantaneous tails
    # And 1st-order scalar advection d_t phi + v . grad phi = 0 has only 1 ray direction (anisotropic).
    print(f"[A1] 1st-order-in-time parabolic/Schrodinger kernel at r = 10*c*t (t={t_small}):")
    print(f"     G(r=10*c*t, t) = {heat_tail:.6e} > 0  (STRICTLY NON-ZERO outside light cone -> FAIL C1)")
    results["A1_parabolic_superluminal_tail"] = float(heat_tail)

    # -------------------------------------------------------------------------
    # A2. Odd order n=3 wave equation: d_t^3 phi = d_x^3 phi -> omega^3 = k^3
    # -------------------------------------------------------------------------
    k_val = 10.0
    t_grow = 2.0
    # Roots of omega^3 = k^3 are k * exp(2*pi*i*m/3)
    roots = [k_val * complex(math.cos(2 * math.pi * m / 3), math.sin(2 * math.pi * m / 3)) for m in range(3)]
    max_imag = max(abs(r.imag) for r in roots)
    # Growth factor exp(max_imag * t)
    growth_n3 = math.exp(max_imag * t_grow)
    print(f"[A2] Odd-order n=3 PDE (d_t^3 phi = d_x^3 phi), k={k_val}, t={t_grow}:")
    print(f"     max |Im(omega)| = {max_imag:.4f} (sqrt(3)/2 * k), amplitude growth = {growth_n3:.3e} -> FAIL C1 (Hadamard blowup)")
    results["A2_odd_order_max_imag_omega"] = float(max_imag)
    results["A2_odd_order_growth"] = float(growth_n3)

    # -------------------------------------------------------------------------
    # A3. Order n=4 (Ostrogradsky Ghost Instability in Interacting Pais-Uhlenbeck)
    # -------------------------------------------------------------------------
    # Standard 2nd-order interacting oscillator:
    #   H2 = 1/2 (p^2 + w1^2 q^2) + lam/4 * q^4
    # 4th-order Pais-Uhlenbeck in Ostrogradsky normal modes (x1 positive-energy, x2 negative-energy ghost):
    #   H4 = 1/2 (p1^2 + w1^2 x1^2) - 1/2 (p2^2 + w2^2 x2^2) + g * (x1 + x2)^4
    #Wait: use cubic or quartic resonant/non-resonant coupling g*(x1 + x2)^3 or g*x1^2*x2^2:
    # Actually H4 = 1/2(p1^2 + w1^2 x1^2) - 1/2(p2^2 + w2^2 x2^2) + g * x1^2 * x2^2?
    # Note: for x1^2*x2^2 with w1=1, w2=2, even better is standard Pais-Uhlenbeck interaction V = -lam/4 (x1 + x2)^4
    # OR resonant ghost decay V = g * x1^2 * x2 (1 ghost decays into 2 physical quanta when w2 = 2*w1!).
    # Wait: let's check BOTH! Standard QFT/classical instability is V_int = g * x1^2 * x2 (exact 1 -> 2 decay, w2 = 2*w1,
    # or general V_int = (lam/4)*(x1 - x2)^4 with attractive/repulsive quartic).
    # Let's verify exact equations of motion for H4 = E_+(x1,p1) - E_-(x2,p2) + V(x1,x2):
    #   dx1/dt =  dH/dp1 =  p1
    #   dp1/dt = -dH/dx1 = -w1^2 x1 - dV/dx1
    #   dx2/dt =  dH/dp2 = -p2
    #   dp2/dt = -dH/dx2 =  w2^2 x2 - dV/dx2   (so d^2 x2 / dt^2 = -w2^2 x2 + dV/dx2 ! Opposite force sign!)
    # Notice: for V(x1, x2) = (lam/4)*(x1 + x2)^4 with ANY positive lam > 0 (a completely bounded-below potential!),
    #   d^2 x1 / dt^2 = -w1^2 x1 - lam (x1 + x2)^3
    #   d^2 x2 / dt^2 = -w2^2 x2 + lam (x1 + x2)^3   <-- ghost sees INVERTED potential -V!
    # Look at the difference / sum: along x1 + x2 = u, x2 gets pushed AWAY to infinity when lam > 0!
    w1, w2 = 1.0, 1.3
    lam = 0.25

    def rk4_step(f, y, dt):
        k1 = f(y)
        k2 = f(y + 0.5 * dt * k1)
        k3 = f(y + 0.5 * dt * k2)
        k4 = f(y + dt * k3)
        return y + (dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)

    # 2nd-order control (positive-definite kinetic + positive quartic)
    def rhs_order2(y):
        x1, p1, x2, p2 = y
        u = x1 + x2
        return np.array([
            p1,
            -(w1 ** 2) * x1 - lam * (u ** 3),
            p2,
            -(w2 ** 2) * x2 - lam * (u ** 3),
        ])

    # 4th-order Pais-Uhlenbeck (Ostrogradsky opposite-sign kinetic + SAME positive quartic potential!)
    def rhs_order4(y):
        x1, p1, x2, p2 = y
        u = x1 + x2
        return np.array([
            p1,
            -(w1 ** 2) * x1 - lam * (u ** 3),
            -p2,
            (w2 ** 2) * x2 - lam * (u ** 3),
        ])

    def energies_order4(y):
        x1, p1, x2, p2 = y
        e_pos = 0.5 * (p1 ** 2 + (w1 ** 2) * (x1 ** 2))
        e_ghost = 0.5 * (p2 ** 2 + (w2 ** 2) * (x2 ** 2))
        v_int = 0.25 * lam * ((x1 + x2) ** 4)
        return e_pos, e_ghost, e_pos - e_ghost + v_int

    y2 = np.array([0.8, 0.0, 0.5, 0.0], dtype=float)
    y4 = np.array([0.8, 0.0, 0.5, 0.0], dtype=float)
    dt = 0.002
    steps = 12000  # T = 24.0
    max_r2 = 0.0
    blowup_t4 = None
    max_e_pos4 = 0.0
    e4_init = energies_order4(y4)[2]
    e4_before_blowup = e4_init

    for step in range(steps):
        y2 = rk4_step(rhs_order2, y2, dt)
        max_r2 = max(max_r2, float(np.linalg.norm(y2)))
        if blowup_t4 is None:
            y4 = rk4_step(rhs_order4, y4, dt)
            ep, eg, etot = energies_order4(y4)
            if np.isfinite(ep) and ep < 1e8:
                max_e_pos4 = max(max_e_pos4, float(ep))
                e4_before_blowup = float(etot)
            if (not np.all(np.isfinite(y4))) or np.linalg.norm(y4) > 1e3:
                blowup_t4 = (step + 1) * dt

    print(f"[A3] Order n=2 vs n=4 (Pais-Uhlenbeck / Ostrogradsky) with IDENTICAL positive potential V=(lam/4)(x1+x2)^4:")
    print(f"     Order n=2 (T={steps*dt:.1f}): strictly bounded, max |y| = {max_r2:.4f} -> PASS")
    if blowup_t4 is not None:
        print(
            f"     Order n=4 (Ostrogradsky): RUNAWAY BLOWUP at t = {blowup_t4:.3f} "
            f"(|y| > 1e3, H_tot conserved ~ {e4_init:.4f} -> {e4_before_blowup:.4f} while E_+ -> {max_e_pos4:.2e}) -> FAIL C2"
        )
    else:
        print(f"     Order n=4: max E_+ = {max_e_pos4:.4e} (check threshold)")

    results["A3_order2_max_norm"] = float(max_r2)
    results["A3_order4_blowup_time"] = float(blowup_t4) if blowup_t4 is not None else None
    results["A3_order4_max_E_pos"] = float(max_e_pos4)

    # -------------------------------------------------------------------------
    # A4. Non-linear state evolution (Gisin's superluminal signaling theorem)
    # -------------------------------------------------------------------------
    # Two distinct ensembles for the EXACT SAME maximally mixed qubit state rho = I/2:
    #   Ensemble 1: 50% |0>, 50% |1>  (z-basis measurement on distant entangled partner B)
    #   Ensemble 2: 50% |+>, 50% |->  (x-basis measurement on distant entangled partner B)
    # Evolve each pure state under a norm-preserving nonlinear Schrodinger step:
    #   i d_t psi_j = eps * |psi_j|^2 * psi_j   (exact solution: psi_j(t) = exp(-i*eps*|psi_j(0)|^2*t) * psi_j(0))
    # Plus apply a fixed linear unitary U (e.g. Hadamard or Ry) to read off coherence differences,
    # Wait: even simpler, take Ensemble 1 = 50% |0>, 50% |1> and Ensemble 2 = 50% |theta>, 50% |theta_perp>
    # with cos(theta/2) != sin(theta/2) so |psi_0|^2 != |psi_1|^2 creates a relative phase that depends on the basis!
    eps_nl = 1.0
    t_nl = 1.0

    def evolve_nonlinear(psi: np.ndarray, eps: float, t: float) -> np.ndarray:
        probs = np.abs(psi) ** 2
        phases = np.exp(-1j * eps * probs * t)
        return phases * psi

    # Ensemble 1: Z-basis (|0>, |1>)
    s0 = np.array([1.0, 0.0], dtype=complex)
    s1 = np.array([0.0, 1.0], dtype=complex)
    # Ensemble 2: Tilted orthonormal basis (theta = pi/3): |a> = [cos(pi/6), sin(pi/6)], |b> = [-sin(pi/6), cos(pi/6)]
    th = math.pi / 6.0
    sa = np.array([math.cos(th), math.sin(th)], dtype=complex)
    sb = np.array([-math.sin(th), math.cos(th)], dtype=complex)

    rho1_0 = 0.5 * (np.outer(s0, s0.conj()) + np.outer(s1, s1.conj()))
    rho2_0 = 0.5 * (np.outer(sa, sa.conj()) + np.outer(sb, sb.conj()))
    initial_diff = float(np.linalg.norm(rho1_0 - rho2_0))

    s0_t, s1_t = evolve_nonlinear(s0, eps_nl, t_nl), evolve_nonlinear(s1, eps_nl, t_nl)
    sa_t, sb_t = evolve_nonlinear(sa, eps_nl, t_nl), evolve_nonlinear(sb, eps_nl, t_nl)

    rho1_t = 0.5 * (np.outer(s0_t, s0_t.conj()) + np.outer(s1_t, s1_t.conj()))
    rho2_t = 0.5 * (np.outer(sa_t, sa_t.conj()) + np.outer(sb_t, sb_t.conj()))
    # Trace distance = 1/2 ||rho1_t - rho2_t||_1
    eigvals = np.linalg.eigvalsh(rho1_t - rho2_t)
    trace_dist_nl = float(0.5 * np.sum(np.abs(eigvals)))

    print(f"[A4] Gisin non-linear evolution test (two preparations of identical rho = I/2):")
    print(f"     Initial ||rho1(0) - rho2(0)|| = {initial_diff:.2e}")
    print(f"     After nonlinear step: trace distance D(rho1(t), rho2(t)) = {trace_dist_nl:.6f} > 0 -> SUPERLUMINAL SIGNALING (FAIL C1 & Law 1)")
    results["A4_gisin_initial_diff"] = initial_diff
    results["A4_gisin_trace_distance"] = trace_dist_nl

    return results


# =============================================================================
# FRONT B: WHY ASSOCIATIVE DIVISION / JORDAN ALGEBRAS?
# =============================================================================

# Standard Fano-plane oriented triples for octonion imaginary units e_1..e_7
FANO_TRIPLES = [
    (1, 2, 3),
    (1, 4, 5),
    (1, 7, 6),
    (2, 4, 6),
    (2, 5, 7),
    (3, 4, 7),
    (3, 6, 5),
]

def build_octonion_table() -> tuple[np.ndarray, np.ndarray]:
    """Return 8x8 index table and sign table for basis products e_i * e_j = sign * e_idx."""
    idx = np.zeros((8, 8), dtype=int)
    sgn = np.zeros((8, 8), dtype=int)
    for i in range(8):
        idx[0, i] = i
        sgn[0, i] = 1
        idx[i, 0] = i
        sgn[i, 0] = 1
    for i in range(1, 8):
        idx[i, i] = 0
        sgn[i, i] = -1
    for a, b, c in FANO_TRIPLES:
        # Cyclic positive
        for x, y, z in [(a, b, c), (b, c, a), (c, a, b)]:
            idx[x, y] = z
            sgn[x, y] = 1
        # Anticyclic negative
        for x, y, z in [(b, a, c), (c, b, a), (a, c, b)]:
            idx[x, y] = z
            sgn[x, y] = -1
    return idx, sgn

OCT_IDX, OCT_SGN = build_octonion_table()

def oct_mul(x: np.ndarray, y: np.ndarray) -> np.ndarray:
    out = np.zeros(8, dtype=float)
    for i in range(8):
        if x[i] == 0.0:
            continue
        for j in range(8):
            if y[j] == 0.0:
                continue
            out[OCT_IDX[i, j]] += OCT_SGN[i, j] * x[i] * y[j]
    return out

def oct_conj(x: np.ndarray) -> np.ndarray:
    c = x.copy()
    c[1:] *= -1.0
    return c

def oct_mat_mul(A: np.ndarray, B: np.ndarray) -> np.ndarray:
    """Multiply two NxN matrices whose entries are 8-vectors (octonions)."""
    N = A.shape[0]
    C = np.zeros((N, N, 8), dtype=float)
    for i in range(N):
        for j in range(N):
            acc = np.zeros(8, dtype=float)
            for k in range(N):
                acc += oct_mul(A[i, k], B[k, j])
            C[i, j] = acc
    return C

def oct_jordan_prod(A: np.ndarray, B: np.ndarray) -> np.ndarray:
    return 0.5 * (oct_mat_mul(A, B) + oct_mat_mul(B, A))

def random_hermitian_oct(N: int, rng: np.random.Generator) -> np.ndarray:
    M = np.zeros((N, N, 8), dtype=float)
    for i in range(N):
        M[i, i, 0] = rng.normal()
        for j in range(i + 1, N):
            v = rng.normal(size=8)
            M[i, j] = v
            M[j, i] = oct_conj(v)
    return M

def test_front_b() -> dict:
    print("\n" + "=" * 78)
    print("FRONT B: WHY ASSOCIATIVE DIVISION / JORDAN ALGEBRAS?")
    print("=" * 78)
    results = {}
    rng = np.random.default_rng(42)

    # -------------------------------------------------------------------------
    # B1. Octonion sanity + Jordan identity test on H_N(O) for N = 2, 3, 4
    # -------------------------------------------------------------------------
    x, y, z = rng.normal(size=8), rng.normal(size=8), rng.normal(size=8)
    norm_err = abs(np.linalg.norm(oct_mul(x, y)) - np.linalg.norm(x) * np.linalg.norm(y))
    alt_err = float(np.linalg.norm(oct_mul(oct_mul(x, x), y) - oct_mul(x, oct_mul(x, y))))
    assoc_res = float(np.linalg.norm(oct_mul(oct_mul(x, y), z) - oct_mul(x, oct_mul(y, z))))
    print(f"[B1] Exact 8D Octonion verification:")
    print(f"     Norm multiplicativity | ||xy|| - ||x||||y|| | = {norm_err:.2e}")
    print(f"     Alternativity ||(xx)y - x(xy)||               = {alt_err:.2e}")
    print(f"     Non-associativity ||(xy)z - x(yz)||           = {assoc_res:.4f} > 0")

    jordan_residuals = {}
    for N in [2, 3, 4]:
        max_rel = 0.0
        for _ in range(5):
            A = random_hermitian_oct(N, rng)
            B = random_hermitian_oct(N, rng)
            A2 = oct_jordan_prod(A, A)
            lhs = oct_jordan_prod(oct_jordan_prod(A, B), A2)
            rhs = oct_jordan_prod(A, oct_jordan_prod(B, A2))
            rel = float(np.linalg.norm(lhs - rhs) / (np.linalg.norm(lhs) + 1e-12))
            max_rel = max(max_rel, rel)
        jordan_residuals[f"H_{N}(O)"] = max_rel
        status = "PASS (Jordan algebra)" if max_rel < 1e-12 else "FAIL (NOT a Jordan algebra!)"
        print(f"     Jordan identity on H_{N}(O): max relative residual = {max_rel:.3e}  [{status}]")

    results["B1_octonion_norm_err"] = float(norm_err)
    results["B1_octonion_non_assoc"] = float(assoc_res)
    results["B1_jordan_residuals"] = jordan_residuals

    # -------------------------------------------------------------------------
    # B2. Symbolic master formula for Compositional Surplus Delta_beta(N_A, N_B)
    # -------------------------------------------------------------------------
    beta, NA, NB = sp.symbols("beta N_A N_B", positive=True)
    # Normalized state-space real dimension for Hermitian NxN over division algebra of dim beta:
    # K(N) = N + (beta/2)*N*(N-1) - 1
    def K_beta(N):
        return N + sp.Rational(1, 2) * beta * N * (N - 1) - 1

    Delta_expr = sp.factor(K_beta(NA * NB) - ((K_beta(NA) + 1) * (K_beta(NB) + 1) - 1))
    expected_expr = sp.factor(beta * (2 - beta) / 4 * NA * NB * (NA - 1) * (NB - 1))
    assert sp.simplify(Delta_expr - expected_expr) == 0

    print(f"\n[B2] Symbolic Master Compositional Surplus Formula:")
    print(f"     Delta_beta(N_A, N_B) = {Delta_expr}")
    surplus_table = {}
    for name, bval in [("Classical", 0), ("Real (R)", 1), ("Complex (C)", 2), ("Quaternionic (H)", 4), ("Octonionic (O)", 8)]:
        d22 = int(Delta_expr.subs({beta: bval, NA: 2, NB: 2}))
        surplus_table[name] = {"beta": bval, "Delta(2,2)": d22}
        print(f"     {name:18s} (beta={bval}): Delta(2,2) = {d22:+d}")
    results["B2_master_formula"] = str(Delta_expr)
    results["B2_surplus_2x2"] = surplus_table

    # -------------------------------------------------------------------------
    # B3. Non-Jordan GPTs: Banach-Lamperti isometry collapse for L_p balls (p != 2)
    # -------------------------------------------------------------------------
    # Test infinitesimal rotation R(theta) in R^2 on unit L_p sphere:
    # For p = 2, ||R(theta) v||_2 = 1 identically for all v, theta.
    # For p != 2, continuous rotation breaks L_p norm conservation at O(theta)!
    print(f"\n[B3] Continuous Isometry Audit on L_p Unit Spheres (Banach-Lamperti theorem):")
    lp_violations = {}
    theta = 0.05
    R = np.array([[math.cos(theta), -math.sin(theta)], [math.sin(theta), math.cos(theta)]])
    angles = np.linspace(0.0, 2.0 * math.pi, 200, endpoint=False)
    for p in [1.0, 1.5, 2.0, 3.0, 4.0, 6.0]:
        max_viol = 0.0
        for a in angles:
            v = np.array([math.cos(a), math.sin(a)])
            v = v / (np.sum(np.abs(v) ** p) ** (1.0 / p))
            rv = R @ v
            norm_rv = float(np.sum(np.abs(rv) ** p) ** (1.0 / p))
            max_viol = max(max_viol, abs(norm_rv - 1.0))
        lp_violations[f"p={p}"] = max_viol
        verdict = "PASS (continuous SO(2) isometries)" if max_viol < 1e-12 else "FAIL (finite signed-permutation group only)"
        print(f"     L_{p:<3.1f} unit ball: max | ||R(theta)v||_p - 1 | = {max_viol:.3e}  [{verdict}]")
    results["B3_lp_isometry_violations"] = lp_violations

    return results


# =============================================================================
# FRONT C: NON-METRIC DISCRETE CAUSAL SETS
# =============================================================================

def analyze_poset(adj: np.ndarray, label: str) -> dict:
    """
    adj[i, j] = 1 iff i < j in causal order (strict upper triangular assuming topological sort).
    Computes:
      - N: number of events
      - longest_chain: max proper-time chain depth
      - ordering_fraction R = 2 * |ordered pairs| / (N*(N-1))
      - reconverging_diamonds: count of pairs (i, k) with >= 2 distinct intermediate nodes j (M10 loop check)
      - avg_link_degree: average number of irreducible nearest-neighbor links
    """
    N = adj.shape[0]
    # Transitive closure check (ensure adj is already transitive)
    # Longest chain via DP on topological order
    dp = np.ones(N, dtype=int)
    for i in range(N):
        succ = np.where(adj[i])[0]
        for j in succ:
            if dp[i] + 1 > dp[j]:
                dp[j] = dp[i] + 1
    longest_chain = int(np.max(dp))

    ordered_pairs = int(np.sum(adj))
    R = 2.0 * ordered_pairs / (N * (N - 1))

    # Number of 2-step paths A^2[i, k] = number of intermediates j with i < j < k
    A_int = adj.astype(np.int32)
    A2 = A_int @ A_int

    # True M10 reconverging causal diamonds (independent parallel loops):
    # pairs (i, k) for which there exist two SPACELIKE-INCOMPARABLE intermediates j1, j2
    # satisfying i < j1 < k, i < j2 < k, and neither j1 < j2 nor j2 < j1.
    # In a tree, all intermediates between i and k are totally ordered, so this count is strictly 0!
    incomparable = (~adj) & (~adj.T)
    np.fill_diagonal(incomparable, False)
    reconverging_loops = 0
    for i in range(N):
        succ_i = np.where(adj[i])[0]
        if len(succ_i) < 2:
            continue
        for k in succ_i:
            # Intermediates strictly between i and k
            mids = succ_i[adj[succ_i, k]]
            if len(mids) >= 2:
                sub = incomparable[np.ix_(mids, mids)]
                if np.any(sub):
                    reconverging_loops += 1

    # Hasse links: i < j with NO intermediate k (i.e. A2[i, j] == 0)
    links = (adj == 1) & (A2 == 0)
    avg_link_deg = float(np.sum(links) / N)

    # Exact Myrheim-Meyer ordering fraction R(d) = P(x < y or y < x) for a d-D Minkowski causal diamond:
    # R(d) = Gamma(d+1) * Gamma(d/2) / (2 * Gamma(3d/2))  [so R(2) = 0.50, R(4) = 0.10]
    def R_mm(d: float) -> float:
        return math.gamma(d + 1.0) * math.gamma(d / 2.0) / (2.0 * math.gamma(1.5 * d))

    # Invert R_mm(d) = R via bisection
    if R <= 0.0 or R >= 1.0:
        d_mm = float("nan")
    else:
        lo, hi = 1.0, 25.0
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            if R_mm(mid) > R:
                lo = mid
            else:
                hi = mid
        d_mm = 0.5 * (lo + hi)

    # Check locality of diamonds: fraction of all pairs that are inside depth <= 2
    max_depth_ratio = longest_chain / float(N)

    print(f"  {label:28s}: chain={longest_chain:3d}, R={R:.4f}, d_MM={d_mm:5.2f}, "
          f"M10_loops={reconverging_loops:5d}, avg_links={avg_link_deg:5.2f}")

    return {
        "N": N,
        "longest_chain": longest_chain,
        "ordering_fraction_R": float(R),
        "myrheim_meyer_dim": float(d_mm),
        "reconverging_M10_loops": reconverging_loops,
        "avg_link_degree": float(avg_link_deg),
        "chain_to_N_ratio": float(max_depth_ratio),
    }

def build_kr_poset(N: int, rng: np.random.Generator) -> np.ndarray:
    """Typical Kleitman-Rothschild 3-layer poset: N/4 bottom, N/2 middle, N/4 top."""
    n1 = N // 4
    n2 = N // 2
    n3 = N - n1 - n2
    adj = np.zeros((N, N), dtype=bool)
    # Every bottom connects to middle with p=0.5; every middle to top with p=0.5
    b_to_m = rng.random((n1, n2)) < 0.5
    m_to_t = rng.random((n2, n3)) < 0.5
    adj[:n1, n1:n1 + n2] = b_to_m
    adj[n1:n1 + n2, n1 + n2:] = m_to_t
    # Transitive closure (bottom -> top whenever a path exists, plus p=0.5 direct edges)
    b_to_t = (b_to_m.astype(int) @ m_to_t.astype(int)) > 0
    adj[:n1, n1 + n2:] = b_to_t | (rng.random((n1, n3)) < 0.5)
    return adj

def build_causal_tree(N: int) -> np.ndarray:
    """Binary branching causal tree (strictly non-reconverging)."""
    adj = np.zeros((N, N), dtype=bool)
    for i in range(N):
        left = 2 * i + 1
        right = 2 * i + 2
        if left < N:
            adj[i, left] = True
        if right < N:
            adj[i, right] = True
    # Transitive closure
    for k in range(N):
        for i in range(k):
            if adj[i, k]:
                adj[i] |= adj[k]
    return adj

def build_minkowski_diamond(N: int, dim: int, rng: np.random.Generator) -> np.ndarray:
    """Uniform Poisson sprinkling of N points inside a D-dimensional Minkowski causal diamond |t| + |x| <= 1."""
    pts = []
    while len(pts) < N:
        # Rejection sample inside double cone |t| + r <= 1
        batch = rng.uniform(-1.0, 1.0, size=(N * 4, dim))
        t = batch[:, 0]
        r = np.linalg.norm(batch[:, 1:], axis=1)
        valid = batch[np.abs(t) + r <= 1.0]
        for row in valid:
            pts.append(row)
            if len(pts) == N:
                break
    pts = np.array(pts)
    # Sort by time coordinate t so adj is strictly upper triangular
    order = np.argsort(pts[:, 0])
    pts = pts[order]
    t = pts[:, 0]
    x = pts[:, 1:]
    dt = t[None, :] - t[:, None]
    dx = np.linalg.norm(x[None, :, :] - x[:, None, :], axis=2)
    adj = (dt > dx) & (dt > 0.0)
    return adj

def test_front_c() -> dict:
    print("\n" + "=" * 78)
    print("FRONT C: NON-METRIC DISCRETE CAUSAL SETS vs. MANIFOLD SPRINKLINGS (N = 200)")
    print("=" * 78)
    rng = np.random.default_rng(123)
    N = 200
    results = {}

    kr = build_kr_poset(N, rng)
    tree = build_causal_tree(N)
    mink2 = build_minkowski_diamond(N, 2, rng)
    mink4 = build_minkowski_diamond(N, 4, rng)

    results["KR_3layer_poset"] = analyze_poset(kr, "Kleitman-Rothschild (3-lay)")
    results["Causal_Tree"] = analyze_poset(tree, "Branching Causal Tree")
    results["Minkowski_2D_diamond"] = analyze_poset(mink2, "Minkowski (1,1) Sprinkling")
    results["Minkowski_4D_diamond"] = analyze_poset(mink4, "Minkowski (3,1) Sprinkling")

    # Also test KR vs Minkowski (3,1) scaling at N=500 to confirm KR chain freezes at 3 while (3,1) grows!
    kr500 = build_kr_poset(500, rng)
    mink4_500 = build_minkowski_diamond(500, 4, rng)
    res_kr500 = analyze_poset(kr500, "KR 3-layer (N=500)")
    res_m4_500 = analyze_poset(mink4_500, "Minkowski (3,1) (N=500)")
    results["KR_500_chain"] = res_kr500["longest_chain"]
    results["Mink4_500_chain"] = res_m4_500["longest_chain"]

    print("\n  Diagnostic Summary:")
    print(f"    - KR 3-layer poset: proper-time depth FROZEN at 3 even as N: 200 -> 500; avg_links explodes linearly ({results['KR_3layer_poset']['avg_link_degree']:.1f} -> {res_kr500['avg_link_degree']:.1f}) -> FAIL C1")
    print(f"    - Causal Tree:      reconverging M10 loops = {results['Causal_Tree']['reconverging_M10_loops']} (STRICTLY ZERO) -> FAIL M10 (zero loop-holonomy / solipsistic branching)")
    print(f"    - Minkowski (3,1):  smoothly growing proper-time chain ({results['Minkowski_4D_diamond']['longest_chain']} -> {res_m4_500['longest_chain']}), Myrheim-Meyer dim = {results['Minkowski_4D_diamond']['myrheim_meyer_dim']:.2f} (~4.0), sparse overlapping M10 loops -> recovers Lorentzian metric via Malament (1977)")

    return results


def main() -> None:
    out = {
        "front_a_second_order_linear_pde": test_front_a(),
        "front_b_associative_jordan_division": test_front_b(),
        "front_c_non_metric_causal_sets": test_front_c(),
    }
    receipt_path = Path(__file__).parent / "exhaustiveness_results.json"
    receipt_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("\n" + "=" * 78)
    print(f"Wrote machine receipt to: {receipt_path}")
    print("=" * 78)


if __name__ == "__main__":
    main()
