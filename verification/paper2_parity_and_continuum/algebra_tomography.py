"""
Stage 2 (Battlefront II): Regime 2 Parity-Selection — Open-Cone Amplitude
Algebra (Classical, R, C, H, L_p GPTs) & Finite-Capacity Ledger Game.

Tests all candidate state-space algebras strictly on pre-physical Theorem 2
criteria:

  Attack Vector 3 (Constructive Primeness P_H + Local Horizon Tomography + Born p=2):
    3A. Exact compositional surplus Delta_surplus(N_A, N_B) across Classical,
        Real (R), Complex (C), and Quaternionic (H) state spaces, verified
        both algebraically and by explicit density-matrix rank & hidden-state
        construction (exhibiting the exact real hidden state Y (x) Y in R!).
    3B. Born exponent audit across L_p-norm state spaces (p = 1, 1.5, 2, 3, 4, 6):
        (i)  Continuous reversible symmetry preservation under exp(theta * A);
        (ii) Sorkin 2nd-order (I_2) vs. 3rd-order (I_3) interference test
             (pairwise coherence / depth d=2 closure).

  Attack Vector 4 (No-Cloning & Finite-Capacity Public-Ledger Game):
    4A. Wootters-Zurek no-cloning & optimal universal cloning fidelity ceiling
        F_opt(N) = (N+3) / (2*(N+1)) as a direct theorem of C-unitarity.
    4B. Finite-capacity public-ledger saturation game (using C_2(K) from
        public_ledger_capacity/DERIVATION.md) comparing:
          - Classical copy-flooding vs. anti-duplication;
          - Classical irreversible trial-and-error vs. quantum uncommitted
            amplitude amplification (Grover) before turnstile sealing.
        Reports honestly both the positive quadratic advantage AND the exact
        caveat that AV4 is corroborating rather than standalone without AV3.
"""

import math
import numpy as np
import sympy as sp


# ===========================================================================
# ATTACK VECTOR 3A: COMPOSITIONAL SURPLUS & LOCAL HORIZON TOMOGRAPHY
# ===========================================================================

def test_3a_compositional_surplus():
    print("=" * 86)
    print("ATTACK VECTOR 3A: CONSTRUCTIVE PRIMENESS & LOCAL HORIZON TOMOGRAPHY (Classical, R, C, H)")
    print("=" * 86)

    NA, NB = sp.symbols("N_A N_B", integer=True, positive=True)

    # K(N) = real dimension of normalized state space (trace-1 Hermitian matrices over K)
    # Local tomography dimension: K_loc(NA, NB) = (K(NA) + 1)*(K(NB) + 1) - 1
    # Surplus Delta(NA, NB) = K(NA * NB) - K_loc(NA, NB)
    #   Delta > 0 => unpaid global hidden parameters invisible to local horizons!
    #   Delta < 0 => overconstrained (fails associative independent horizon composition!)
    #   Delta == 0 => exact zero-surplus local tomographic closure!
    algebras = [
        ("Classical simplex",     lambda N: N - 1,                 "Discrete (S_N only)"),
        ("Real QM (R)",           lambda N: N * (N + 1) // 2 - 1,  "Continuous SO(N)"),
        ("Complex QM (C)",        lambda N: N**2 - 1,              "Continuous SU(N)"),
        ("Quaternionic QM (H)",   lambda N: N * (2 * N - 1) - 1,   "Continuous Sp(N)"),
    ]

    print(f"{'Algebra':<22} | {'K(2)':>4} | {'K(4)':>4} | {'K_loc(2,2)':>10} | {'Delta(2,2)':>10} | {'Pure-state paths':<20} | {'Verdict'}")
    print("-" * 104)

    for name, K_fn, sym_str in algebras:
        k2 = K_fn(2)
        k4 = K_fn(4)
        k_loc = (k2 + 1) * (k2 + 1) - 1
        delta22 = k4 - k_loc
        # Symbolic general formula
        if name == "Real QM (R)":
            K_sym = lambda N: N * (N + 1) / 2 - 1
        else:
            K_sym = K_fn
        delta_sym = sp.factor(K_sym(NA * NB) - ((K_sym(NA) + 1) * (K_sym(NB) + 1) - 1))

        if name == "Classical simplex":
            verdict = "FAIL (no continuous parity paths)"
        elif delta22 > 0:
            verdict = "FAIL (unpaid hidden global surplus!)"
        elif delta22 < 0:
            verdict = "FAIL (overconstrained composition!)"
        else:
            verdict = "PASS (exact zero-surplus closure!)"

        print(f"{name:<22} | {k2:4d} | {k4:4d} | {k_loc:10d} | {delta22:+10d} | {sym_str:<20} | {verdict}")
        print(f"    General symbolic surplus Delta(N_A, N_B) = {delta_sym}")

    # Explicit numerical matrix verification for 2-qubit Real QM vs Complex QM:
    print("\n--- Explicit Matrix Rank & Hidden-State Verification (N_A = N_B = 2) ---")
    I2 = np.eye(2, dtype=complex)
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    Z = np.array([[1, 0], [0, -1]], dtype=complex)

    # Local real symmetric observables on 1 qubit: {I, X, Z} (dim = 3)
    real_local_ops = [np.kron(A, B).real for A in (I2, X, Z) for B in (I2, X, Z)]
    # Flatten each 4x4 symmetric matrix to its 10 independent upper-triangular entries
    tri_idx = np.triu_indices(4)
    M_real = np.array([op[tri_idx] for op in real_local_ops])
    rank_real = np.linalg.matrix_rank(M_real)

    # Construct the explicit hidden global state perturbation delta_rho = (1/4) * (Y (x) Y)
    YY = np.kron(Y, Y)
    assert np.max(np.abs(YY.imag)) == 0.0, "Y (x) Y must be strictly real!"
    assert np.max(np.abs(YY - YY.T)) == 0.0, "Y (x) Y must be strictly symmetric!"
    max_local_overlap = max(abs(np.trace(op @ YY.real)) for op in real_local_ops)

    # Compare with local complex Hermitian observables: {I, X, Y, Z} (x) {I, X, Y, Z} (16 ops)
    cplx_local_ops = [np.kron(A, B) for A in (I2, X, Y, Z) for B in (I2, X, Y, Z)]
    # Map each 4x4 Hermitian matrix to its 16 real coordinates (diag + Re/Im off-diag)
    def herm_to_r16(H):
        vec = list(np.diag(H).real)
        for i in range(4):
            for j in range(i + 1, 4):
                vec.append(H[i, j].real)
                vec.append(H[i, j].imag)
        return np.array(vec)

    M_cplx = np.array([herm_to_r16(op) for op in cplx_local_ops])
    rank_cplx = np.linalg.matrix_rank(M_cplx)

    print(f"Real QM (4x4 real symmetric, dim = 10):    rank of local tensor basis = {rank_real}/10  (missing 1 global DOF!)")
    print(f"  Explicit hidden real state delta_rho = (1/4)(Y (x) Y): max |Tr(O_loc * delta_rho)| = {max_local_overlap:.1e}")
    print(f"Complex QM (4x4 Hermitian, dim = 16):      rank of local tensor basis = {rank_cplx}/16  (100% locally tomographic!)")
    print()


# ===========================================================================
# ATTACK VECTOR 3B: BORN EXPONENT p AUDIT (L_p SYMMETRY & SORKIN I_3)
# ===========================================================================

def test_3b_born_exponent():
    print("=" * 86)
    print("ATTACK VECTOR 3B: BORN EXPONENT p AUDIT (Continuous Symmetry & Sorkin 3-Slit I_3)")
    print("=" * 86)

    rng = np.random.default_rng(2026)
    p_values = [1.0, 1.5, 2.0, 3.0, 4.0, 6.0]

    # (i) Continuous reversible symmetry test on C^3:
    # Draw random skew-Hermitian generator A, form U(theta) = exp(theta * A) for theta = 0.37,
    # normalize random states psi in L_p norm (sum |psi_i|^p = 1), and test whether
    # sum |(U psi)_i|^p == 1! (By Mazur-Ulam / Banach-Lamperti, ONLY p=2 allows continuous non-trivial rotations!)
    H_rand = rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))
    A = 0.5 * (H_rand - H_rand.conj().T)  # skew-Hermitian
    # Compute U = exp(0.37 * A) via eigendecomposition
    evals, evecs = np.linalg.eigh(1j * A)  # Hermitian
    U = evecs @ np.diag(np.exp(-1j * 0.37 * evals)) @ evecs.conj().T

    # Random complex 3-slit amplitudes (500 trials)
    psi_batch = rng.standard_normal((500, 3)) + 1j * rng.standard_normal((500, 3))

    print(f"{'p':>4} | {'Max | ||U psi||_p^p - 1 |':>25} | {'Max |I_2| (2-slit)':>18} | {'Max |I_3| (3-slit)':>18} | {'Verdict'}")
    print("-" * 96)

    for p in p_values:
        # (i) Probability-conservation violation under continuous unitary U
        norms_p = np.sum(np.abs(psi_batch) ** p, axis=1)
        psi_normed = psi_batch / (norms_p[:, None] ** (1.0 / p))
        U_psi = psi_normed @ U.T
        new_norms_p = np.sum(np.abs(U_psi) ** p, axis=1)
        max_sym_viol = float(np.max(np.abs(new_norms_p - 1.0)))

        # (ii) Sorkin 2nd-order and 3rd-order interference on normalized complex triples:
        # W_p(S) = |sum_{j in S} psi_j|^p
        a, b, c = psi_normed[:, 0], psi_normed[:, 1], psi_normed[:, 2]
        W_a = np.abs(a) ** p
        W_b = np.abs(b) ** p
        W_c = np.abs(c) ** p
        W_ab = np.abs(a + b) ** p
        W_ac = np.abs(a + c) ** p
        W_bc = np.abs(b + c) ** p
        W_abc = np.abs(a + b + c) ** p

        I_2 = W_ab - W_a - W_b
        I_3 = W_abc - W_ab - W_ac - W_bc + W_a + W_b + W_c

        max_I2 = float(np.max(np.abs(I_2)))
        max_I3 = float(np.max(np.abs(I_3)))

        if max_sym_viol < 1e-12 and max_I3 < 1e-12 and max_I2 > 1e-3:
            verdict = "PASS (exact U(N) + pairwise d=2!)"
        else:
            verdict = "FAIL (breaks U(N) & emits I_3 != 0)"
        print(f"{p:4.1f} | {max_sym_viol:25.3e} | {max_I2:18.3e} | {max_I3:18.3e} | {verdict}")

    print()


# ===========================================================================
# ATTACK VECTOR 4: NO-CLONING & FINITE-CAPACITY PUBLIC-LEDGER GAME
# ===========================================================================

def test_4a_wootters_zurek_ceiling():
    print("=" * 86)
    print("ATTACK VECTOR 4A: NO-CLONING AS A THEOREM OF C-UNITARITY (Optimal Cloning Ceiling)")
    print("=" * 86)
    print("Once AV3 forces C-linear unitary evolution U, exact cloning of non-orthogonal states")
    print("|psi>, |phi> requires <psi|phi> = <psi|phi>^2 => <psi|phi> in {0, 1} (IMPOSSIBLE!).")
    print("Exact Buzek-Hillery / Werner optimal universal 1->2 cloning fidelity F_opt(N) = (N+3)/(2(N+1)):\n")
    for N in [2, 4, 8, 16, 64, 1024]:
        f_opt = (N + 3.0) / (2.0 * (N + 1.0))
        print(f"  Hilbert dimension N = {N:4d}:  F_opt(1->2) = {f_opt:.5f}  (classical exact copy = 1.00000)")
    print()


def test_4b_finite_capacity_ledger_game():
    """
    Honest finite-capacity public-ledger simulation using the exact annealed
    Renyi-2 capacity law from public_ledger_capacity/DERIVATION.md:
        C_2(K) = K - log_2(1 + 2^{K - K_cap})

    Tests TWO concrete operational regimes under a fixed horizon ledger capacity K_cap = 8 bits:
      (1) Copy-Flooding Stress Test: What happens to retained NOVEL bits in a finite
          ledger of capacity K_cap = 8 bits when cheap copies (r copies per novel item)
          are admitted alongside novel states without an anti-duplication gate?
      (2) Uncommitted Search Cost (Irreversible Trial Seals Paid): Finding 1 coherent
          target among M = 2^m admissible candidates in A(H):
          - Classical copyable/non-interfering trial-and-error: must commit ~M/2
            irreversible public trial records (overflowing K_cap = 8 once M > 512!).
          - Quantum uncommitted amplitude amplification (Grover in C-Hilbert A(H)):
            amplifies target probability to ~1 in floor(pi/4 * sqrt(M)) uncommitted
            unitary steps, paying ONLY 1 irreversible public seal into K_cap!
    """
    print("=" * 86)
    print("ATTACK VECTOR 4B: FINITE-CAPACITY PUBLIC-LEDGER GAME (K_cap = 8 bits)")
    print("=" * 86)

    K_cap = 8.0  # D_cap = 256 effective distinguishable public records

    # (1) Copy-flooding test:
    # Suppose 64 genuinely distinct novel events occur (K_novel = 6 bits <= K_cap = 8 bits).
    # In a copyable system without anti-duplication, each event spawns R_copy copies on the ledger,
    # inflating total proposed records to K_total = K_novel + log2(R_copy).
    # Using the exact HUZ/DERIVATION.md annealed capacity C_2(K) = K - log2(1 + 2^{K - K_cap}),
    # the fraction of total ledger bandwidth consumed by redundant copies reduces effective
    # novel decoding fidelity cleanly!
    print("--- (1) Copy-Flooding Stress Test (64 distinct novel events, K_cap = 8 bits) ---")
    K_novel = 6.0  # 64 distinct novel states
    print(f"  {'Copies/event':>12} | {'K_total (bits)':>14} | {'C_2(K_total)':>12} | {'Marginal dC2/dK':>15} | {'Novel rank bound 2^(K_cap-K_tot)':>32}")
    print("  " + "-" * 94)
    for r_copy in [1, 2, 4, 8, 16, 64]:
        K_tot = K_novel + math.log2(r_copy)
        C2 = K_tot - math.log2(1.0 + 2.0 ** (K_tot - K_cap))
        dC2 = 1.0 / (1.0 + 2.0 ** (K_tot - K_cap))
        rank_bound = min(1.0, 2.0 ** (K_cap - K_tot))
        print(f"  {r_copy:12d} | {K_tot:14.2f} | {C2:12.4f} | {dC2:15.4f} | {rank_bound:32.4f}")

    # (2) Exact Grover Amplitude Amplification Simulation inside A(H) before Turnstile Sealing
    print("\n--- (2) Irreversible Public Seals Required to Locate 1 Coherent Target Among M Candidates ---")
    print(f"  {'M = 2^m':>10} | {'Classical E[seals]':>18} | {'Quantum (uncommitted steps -> 1 seal)':>38} | {'Quantum P_succ':>14}")
    print("  " + "-" * 88)
    for m_bits in [4, 6, 8, 10, 12]:
        M = 2 ** m_bits
        # Exact Grover state-vector evolution in C^M (zero approximation!)
        psi = np.ones(M, dtype=complex) / math.sqrt(M)
        target = 0
        n_iter = int(math.floor((math.pi / 4.0) * math.sqrt(M)))
        for _ in range(n_iter):
            # Oracle phase flip on target
            psi[target] = -psi[target]
            # Diffusion operator 2|s><s| - I
            mean_amp = np.mean(psi)
            psi = 2.0 * mean_amp - psi
        p_succ = float(abs(psi[target]) ** 2)
        classical_seals = (M + 1) / 2.0
        print(f"  {M:10d} | {classical_seals:18.1f} | {n_iter:6d} unitary steps -> 1 public seal | {p_succ:14.6f}")

    print("\n--- HONEST EPISTEMIC CAVEAT ON ATTACK VECTOR 4 ---")
    print("  * What AV4 proves: Under finite K_cap, unchecked cloning floods public decoding capacity,")
    print("    and coherent C-amplitude interference inside A(H) reduces irreversible public trial")
    print("    seals from O(M) to 1 (using O(sqrt(M)) uncommitted unitary steps).")
    print("  * What AV4 does NOT prove alone: A classical world with an explicit anti-duplication")
    print("    accounting rule could block copy-flooding without being quantum. Therefore, AV3")
    print("    (Zero-Surplus Local Tomography + Continuous Reversibility => C-Hilbert p=2 =>")
    print("    Wootters-Zurek No-Cloning) is the rigorous mathematical proof, while AV4 provides")
    print("    a genuine corroborating finite-capacity operational advantage.")
    print()


if __name__ == "__main__":
    test_3a_compositional_surplus()
    test_3b_born_exponent()
    test_4a_wootters_zurek_ceiling()
    test_4b_finite_capacity_ledger_game()
