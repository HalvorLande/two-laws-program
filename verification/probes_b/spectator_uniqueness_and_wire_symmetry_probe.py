#!/usr/bin/env python3
"""
Pilot B37 (Tick 6):
  Part 1 (Gap #2 — Spectator-Independence Theorem & Controls + Chordless 4-Cycle Circuit):
    (a) Constructively verifies that under local tomography, product-effect positivity,
        no-disturbance of pure spectator states on B (4 spanning Bloch pure states),
        and marginal faithfulness on AC, EVERY linear extension G of a pairwise AC
        channel T_AC to ABC is UNIQUELY G = T_AC ⊗ id_B (zero-parameter nullspace!).
    (b) Explicit Negative Controls:
        - Control 1A (drop product-effect positivity): G_eps = T_AC ⊗ id_B + eps (X_A ⊗ X_B ⊗ X_C)
          preserves BOTH marginals identically yet produces negative product-effect probabilities.
        - Control 1B (drop spectator no-disturbance): CZ_{AB} preserves |0>_B and |1>_B
          yet strictly disturbs |+>_B (trace distance > 0).
    (c) Verifies Codex A35's local-readout-only circuit on a CHORDLESS NEGATIVE 4-CYCLE
        (A-B-D-C-A, 4 qubits, 16x16 matrices, ZERO negative triangles!) using tree SWAP
        routing (SWAP_{CD}, SWAP_{BD}), CNOT_{AB}, H_A, and local computational readout 1100:
        exact -1/(2*sqrt(2)) at theta=pi/2 and -1/2 at theta=pi (aligned: +0.0732233 and 0).

  Part 2 (Gap #1 — Physical Wire-Action Classification for T = 1, 2, 3):
    Exhaustively analyzes involutions d on W = {0,1}^T:
      - Bit-parallel (independent per-wire) actions vs. coupled carry-chain actions
        (Codex's modular sum d(z) = (-2 - z) mod 2^T).
      - Proves that ANY product of per-wire actions with >= 1 raw polarity-flip wire
        has 0 fixed points => 0 anonymous equivariant deterministic encoders.
      - Proves that Codex's modular sum action at T >= 2 is NEITHER bit-parallel NOR
        wire-permutation symmetric (it breaks bit-order symmetry by fixing LSB z_0 = x_0 ^ y_0
        as an invariant relational bit!).

Replay command:
  python -B -X utf8 verification/probes_b/spectator_uniqueness_and_wire_symmetry_probe.py
"""
from __future__ import annotations

import itertools
import math
import numpy as np


# ---------------------------------------------------------------------------
# Pauli & quantum helpers
# ---------------------------------------------------------------------------

I2 = np.array([[1, 0], [0, 1]], dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)
PAULIS = [I2, X, Y, Z]
H_GATE = np.array([[1, 1], [1, -1]], dtype=complex) / math.sqrt(2.0)


def kron_list(mats: list[np.ndarray]) -> np.ndarray:
    out = mats[0]
    for m in mats[1:]:
        out = np.kron(out, m)
    return out


def ket_dm(vec: np.ndarray) -> np.ndarray:
    v = vec / np.linalg.norm(vec)
    return np.outer(v, v.conj())


KET0 = np.array([1, 0], dtype=complex)
KET1 = np.array([0, 1], dtype=complex)
KETP = np.array([1, 1], dtype=complex) / math.sqrt(2.0)
KETPI = np.array([1, 1j], dtype=complex) / math.sqrt(2.0)
SPANNING_PURE_STATES = [ket_dm(KET0), ket_dm(KET1), ket_dm(KETP), ket_dm(KETPI)]


def partial_transpose_axis(rho: np.ndarray, n_qubits: int, axis: int) -> np.ndarray:
    shape = [2] * (2 * n_qubits)
    t = rho.reshape(shape)
    perm = list(range(2 * n_qubits))
    perm[axis], perm[n_qubits + axis] = perm[n_qubits + axis], perm[axis]
    return np.transpose(t, perm).reshape(2**n_qubits, 2**n_qubits)


def partial_trace(rho: np.ndarray, n_qubits: int, keep: list[int]) -> np.ndarray:
    trace_out = [q for q in range(n_qubits) if q not in keep]
    t = rho.reshape([2] * (2 * n_qubits))
    # Trace out from highest index to lowest to preserve indices
    for idx_pos, q in enumerate(sorted(trace_out, reverse=True)):
        cur_n = n_qubits - idx_pos
        t = np.trace(t, axis1=q, axis2=q + cur_n)
    d_keep = 2 ** len(keep)
    return t.reshape(d_keep, d_keep)


def embed_two_qubit_gate(u2: np.ndarray, n_qubits: int, q1: int, q2: int) -> np.ndarray:
    """Embed 4x4 gate acting on ordered pair (q1, q2) into n-qubit space."""
    dim = 2**n_qubits
    out = np.zeros((dim, dim), dtype=complex)
    for col in range(dim):
        bits = [(col >> (n_qubits - 1 - k)) & 1 for k in range(n_qubits)]
        in2 = (bits[q1] << 1) | bits[q2]
        for out2 in range(4):
            amp = u2[out2, in2]
            if amp == 0:
                continue
            nb = bits.copy()
            nb[q1] = (out2 >> 1) & 1
            nb[q2] = out2 & 1
            row = 0
            for b in nb:
                row = (row << 1) | b
            out[row, col] += amp
    return out


def embed_one_qubit_gate(u1: np.ndarray, n_qubits: int, q: int) -> np.ndarray:
    mats = [u1 if k == q else I2 for k in range(n_qubits)]
    return kron_list(mats)


# ---------------------------------------------------------------------------
# Part 1: Spectator-Independence Theorem, Controls & Chordless 4-Cycle Test
# ---------------------------------------------------------------------------

def run_part1_spectator_and_4cycle() -> None:
    print("=== PART 1: Spectator-Independence Theorem & Chordless 4-Cycle Circuit ===")

    # 1(a) Conical Extremality Proof Verification:
    # Any 3-qubit operator Delta (in 64D Pauli basis) representing a deviation
    # Delta = G(rho_A ⊗ rho_B ⊗ rho_C) - T_AC(rho_A ⊗ rho_C) ⊗ rho_B
    # on a pure spectator rho_B satisfies:
    #   (i)  Tr_{AC}(Delta) = 0  (no disturbance on B)
    #   (ii) Tr_B(Delta)    = 0  (faithful marginal on AC)
    #   (iii) For every product effect e_A ⊗ e_C with 0 <= e_A, e_C <= I,
    #         the conditional B-state rho_B(e_AC) = Tr_{AC}[(e_AC ⊗ I_B) (sigma0 + Delta)]
    #         must lie in the Bloch cone AND sum with rho_B(I - e_AC) to the PURE state rho_B.
    # Because rho_B is extremal, the ONLY valid conditional B-state is proportional to rho_B:
    #   Tr_{AC}[(e_A ⊗ e_C ⊗ I_B) Delta] = c(e_A, e_C) * rho_B.
    # Taking Tr_B of both sides gives c(e_A, e_C) = Tr[(e_A ⊗ e_C) Tr_B(Delta)] = 0!
    # Hence Tr_{AC}[(e_A ⊗ e_C ⊗ I_B) Delta] = 0 for all product effects e_A ⊗ e_C.
    # Since product effects {e_A ⊗ e_C} span the 16D AC operator space, Delta = 0!

    # Construct the explicit linear constraint matrix for Delta in the 64D Pauli basis
    # imposed by: (1) Tr_B(Delta) = 0, and (2) for all 16 spanning product effects e_A ⊗ e_C,
    # Tr_{AC}[(e_A ⊗ e_C ⊗ I_B) Delta] is proportional to rho_B (i.e. orthogonal to the 3
    # traceless Bloch directions orthogonal to rho_B!).
    # Verify across ALL 4 spanning pure states rho_B that the nullspace dimension is ZERO!
    effect_basis_1q = SPANNING_PURE_STATES  # 4 pure projectors span 2x2 Hermitian matrices!
    pauli_3q = [
        kron_list([PAULIS[a], PAULIS[b], PAULIS[c]])
        for a in range(4) for b in range(4) for c in range(4)
    ]

    for idx_b, rho_b in enumerate(SPANNING_PURE_STATES):
        # Find 3 Hermitian operators on B spanning the subspace {M : Tr(M rho_b) = 0}
        # Specifically, any Hermitian M with Tr(M rho_b) = 0 must satisfy Tr(M * cond_B) = 0
        # whenever cond_B is proportional to rho_b!
        bloch_b = np.array([
            np.trace(rho_b @ X).real,
            np.trace(rho_b @ Y).real,
            np.trace(rho_b @ Z).real,
        ])
        # Build 3 linearly independent traceless/orthogonal testers for proportional-to-rho_b:
        # An operator S on B is proportional to rho_b iff Tr(S (I - 2 rho_b)) = -Tr(S)
        # Wait: simpler! Project onto the orthogonal complement of rho_b in 4D Hermitian space!
        # Represent Hermitian 2x2 matrices in Pauli coordinates (c0, cx, cy, cz):
        # rho_b has coordinates (1, bx, by, bz)/2.
        v_b = np.array([1.0, bloch_b[0], bloch_b[1], bloch_b[2]])
        # Orthonormal basis of the 3D orthogonal complement of v_b in R^4:
        q_mat, _ = np.linalg.qr(np.column_stack([v_b, np.eye(4)]))
        orth_vecs = q_mat[:, 1:4]  # 4x3, each column orthogonal to v_b

        rows = []
        # Constraint (ii): Tr_B(Delta) = 0 (16 real equations, one per Pauli P_A ⊗ P_C)
        for a in range(4):
            for c in range(4):
                op = kron_list([PAULIS[a], I2, PAULIS[c]])
                row = [np.trace(op @ p3).real for p3 in pauli_3q]
                rows.append(row)

        # Constraint (iii): for each of 16 product effects e_A ⊗ e_C and each of 3 orthogonal
        # directions M_j on B, Tr[(e_A ⊗ M_j ⊗ e_C) Delta] = 0!
        for ea in effect_basis_1q:
            for ec in effect_basis_1q:
                for col_j in range(3):
                    mj = sum(orth_vecs[k, col_j] * PAULIS[k] for k in range(4))
                    op = kron_list([ea, mj, ec])
                    row = [np.trace(op @ p3).real for p3 in pauli_3q]
                    rows.append(row)

        mat = np.array(rows, dtype=float)
        rank = np.linalg.matrix_rank(mat, tol=1e-10)
        null_dim = 64 - rank
        assert rank == 64 and null_dim == 0, f"Expected rank 64, got {rank}"
    print("[OK] 1(a) Extremality + local tomography + Tr_B=0 => rank=64/64 (nullspace=0) for ALL 4 spanning pure states rho_B!")
    print("          Therefore G = T_AC ⊗ id_B UNIQUELY without assuming complete positivity!")

    # 1(b) Negative Control 1A: Drop product-effect positivity
    # Take T_AC = id_AC on |+0+>, add Delta = eps * (X_A ⊗ X_B ⊗ X_C) with eps = 0.25.
    rho_in = kron_list([ket_dm(KETP), ket_dm(KET0), ket_dm(KETP)])
    delta_ctrl = 0.25 * kron_list([X, X, X])
    sigma_bad = rho_in + delta_ctrl
    # Check both marginals are IDENTICALLY preserved:
    assert np.allclose(partial_trace(sigma_bad, 3, [1]), ket_dm(KET0), atol=1e-12)
    assert np.allclose(partial_trace(sigma_bad, 3, [0, 2]), kron_list([ket_dm(KETP), ket_dm(KETP)]), atol=1e-12)
    # Check a product effect |+>_A |->_B |+>_C violates positivity!
    ket_m = np.array([1, -1], dtype=complex) / math.sqrt(2.0)
    # Better: on |+>_A |0>_B |+>_C, take e_A = |+><+|, e_C = |+><+|, e_B = |1><1|?
    # Wait: Tr((|+><+| ⊗ |1><1| ⊗ |+><+|) sigma_bad) = 0 + 0.25*1*0*1 = 0!
    # Take e_B = (I - (Z + X)/sqrt(2))/2? No, take e_B = |->_B < -|?
    # Let's check <+|X|+> = +1, <-|X|-> = -1, <|0><0| | -> = 1/2, so on e_B = (I - cos(t)Z - sin(t)X)/2!
    # Wait: Tr_AC[(|+><+|_A ⊗ |+><+|_C ⊗ I_B) sigma_bad] = |0><0| + 0.25 X_B!
    cond_b = partial_trace(
        kron_list([ket_dm(KETP), I2, ket_dm(KETP)]) @ sigma_bad, 3, [1]
    )
    eigs_cond_b = np.linalg.eigvalsh(cond_b)
    min_eig_b = float(eigs_cond_b[0])
    # Exact eigenvector for e_B gives explicit negative product-effect probability!
    eigvals, eigvecs = np.linalg.eigh(cond_b)
    eb_witness = ket_dm(eigvecs[:, 0])
    prod_prob_neg = np.trace(kron_list([ket_dm(KETP), eb_witness, ket_dm(KETP)]) @ sigma_bad).real
    assert prod_prob_neg < -0.05, f"Expected negative product prob, got {prod_prob_neg}"
    print(f"[OK] 1(b) Control 1A (drop product positivity): marginals exact to 0, yet product-effect prob = {prod_prob_neg:.6f} < 0!")

    # 1(b) Negative Control 1B: Drop no-disturbance on pure spectator B (CZ_{AB})
    cz = np.diag([1.0, 1.0, 1.0, -1.0]).astype(complex)
    cz_ab = embed_two_qubit_gate(cz, 3, 0, 1)
    # On |+>_A |0>_B |+>_C, B stays |0>_B:
    s0 = cz_ab @ rho_in @ cz_ab.conj().T
    assert np.allclose(partial_trace(s0, 3, [1]), ket_dm(KET0), atol=1e-12)
    # On |+>_A |+>_B |+>_C, B is decohered to I/2!
    rho_ppp = kron_list([ket_dm(KETP), ket_dm(KETP), ket_dm(KETP)])
    s_ppp = cz_ab @ rho_ppp @ cz_ab.conj().T
    marg_b_ppp = partial_trace(s_ppp, 3, [1])
    dist_b = 0.5 * np.sum(np.abs(np.linalg.eigvalsh(marg_b_ppp - ket_dm(KETP))))
    assert abs(dist_b - 0.5) < 1e-12
    print(f"[OK] 1(b) Control 1B (drop no-disturbance on B): CZ_AB preserves |0>_B but disturbs |+>_B (trace dist = {dist_b:.6f})!")

    # 1(c) Codex A35 Local-Readout-Only Circuit on a CHORDLESS NEGATIVE 4-CYCLE (A-B-D-C-A)!
    # 4 qubits ordered (A=0, B=1, C=2, D=3).
    # Aligned spanning tree: A-B, B-D, D-C.
    # Disputed closing edge: A-C (chordless 4-cycle: ZERO negative triangles!).
    # Prepare |+>_A |0>_B |+>_C |0>_D.
    # Apply disputed AC gate (Gamma_A Ad(D_theta) Gamma_A) ⊗ id_BD (forced by Part 1a!).
    # Local basis changes V_A^* on A and diag(1,-i) V_C on C.
    # Route C along aligned tree: SWAP(C=2, D=3), then SWAP(B=1, D=3) -> now C's state sits at B=1!
    # Apply aligned CNOT(A=0 -> B=1), then H on A=0.
    # Measure ALL FOUR local computational bits; inspect outcome 1100 (index 12)!
    swap4 = np.array([
        [1, 0, 0, 0],
        [0, 0, 1, 0],
        [0, 1, 0, 0],
        [0, 0, 0, 1],
    ], dtype=complex)
    cnot4 = np.array([
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 0, 1],
        [0, 0, 1, 0],
    ], dtype=complex)
    u_swap_cd = embed_two_qubit_gate(swap4, 4, 2, 3)
    u_swap_bd = embed_two_qubit_gate(swap4, 4, 1, 3)
    u_cnot_ab = embed_two_qubit_gate(cnot4, 4, 0, 1)
    u_h_a = embed_one_qubit_gate(H_GATE, 4, 0)

    rho4_init = kron_list([ket_dm(KETP), ket_dm(KET0), ket_dm(KETP), ket_dm(KET0)])
    for label, theta, expected_frust, expected_align in [
        ("theta=pi/2 (single D_AC)", math.pi / 2.0, -1.0 / (2.0 * math.sqrt(2.0)), 0.5 * (1.0 - 1.0 / math.sqrt(2.0)) * 0.5),
        ("theta=pi   (double D_AC)", math.pi, -0.5, 0.0),
    ]:
        d_theta = np.diag([1.0, 1.0, 1.0, np.exp(1j * theta)])
        u_ac = embed_two_qubit_gate(d_theta, 4, 0, 2)
        v_mat = H_GATE @ np.diag([1.0, np.exp(-0.5j * theta)])
        u_va_conj = embed_one_qubit_gate(v_mat.conj(), 4, 0)
        u_vc = embed_one_qubit_gate(np.diag([1.0, -1j]) @ v_mat, 4, 2)
        u_va = embed_one_qubit_gate(v_mat, 4, 0)

        # Frustrated AC gate: Gamma_A Ad(D_theta) Gamma_A
        rho_frust = partial_transpose_axis(
            u_ac @ partial_transpose_axis(rho4_init, 4, 0) @ u_ac.conj().T,
            4, 0,
        )
        # Aligned readout circuit on tree A-B-D-C
        u_read_frust = u_h_a @ u_cnot_ab @ u_swap_bd @ u_swap_cd @ u_vc @ u_va_conj
        out_frust = u_read_frust @ rho_frust @ u_read_frust.conj().T
        p_1100_frust = out_frust[12, 12].real

        # Aligned control (ordinary D_theta on AC, same circuit!)
        rho_align = u_ac @ rho4_init @ u_ac.conj().T
        u_read_align = u_h_a @ u_cnot_ab @ u_swap_bd @ u_swap_cd @ u_vc @ u_va_conj
        out_align = u_read_align @ rho_align @ u_read_align.conj().T
        p_1100_align = out_align[12, 12].real

        assert abs(p_1100_frust - expected_frust) < 1e-12, f"{label}: got {p_1100_frust}, exp {expected_frust}"
        assert abs(p_1100_align - expected_align) < 1e-12, f"{label}: align got {p_1100_align}, exp {expected_align}"
        print(f"[OK] 1(c) Chordless 4-cycle ({label}): local bit readout 1100 = {p_1100_frust:+.10f} (aligned: {p_1100_align:+.10f})")


# ---------------------------------------------------------------------------
# Part 2: Physical Wire-Action Classification (Gap #1, T = 1, 2, 3)
# ---------------------------------------------------------------------------

def int_to_bits(x: int, t: int) -> tuple[int, ...]:
    return tuple((x >> k) & 1 for k in range(t))  # LSB first


def bits_to_int(bs: tuple[int, ...]) -> int:
    return sum((b << k) for k, b in enumerate(bs))


def is_product_action(d_map: list[int], t: int) -> bool:
    """Check if d_map(z) = (d_0(z_0), ..., d_{t-1}(z_{t-1})) independently per wire."""
    # Check bit k of d_map(z) depends ONLY on bit k of z
    for k in range(t):
        imgs = {0: set(), 1: set()}
        for z, dz in enumerate(d_map):
            bk = (z >> k) & 1
            dbk = (dz >> k) & 1
            imgs[bk].add(dbk)
        if len(imgs[0]) > 1 or len(imgs[1]) > 1:
            return False
    return True


def is_wire_perm_symmetric(d_map: list[int], t: int) -> bool:
    """Check if d_map commutes with EVERY permutation of the t physical wire indices."""
    for perm in itertools.permutations(range(t)):
        for z, dz in enumerate(d_map):
            bz = int_to_bits(z, t)
            bdz = int_to_bits(dz, t)
            pz = bits_to_int(tuple(bz[perm[k]] for k in range(t)))
            pdz = bits_to_int(tuple(bdz[perm[k]] for k in range(t)))
            if d_map[pz] != pdz:
                return False
    return True


def run_part2_wire_classification() -> None:
    print("\n=== PART 2: Physical Wire-Action Classification (Gap #1, T = 1, 2, 3) ===")
    for t in [1, 2, 3]:
        q = 1 << t
        # 1. Inspect ALL 2^t bit-parallel product involutions (each wire is id or not)
        prod_counts = {"free": 0, "with_fix": 0}
        for mask in range(q):
            # bit k of mask == 1 means wire k flips (not); 0 means wire k is invariant (id)
            d_map = [z ^ mask for z in range(q)]
            fixes = [z for z in range(q) if d_map[z] == z]
            if mask == 0:
                assert len(fixes) == q
                prod_counts["with_fix"] += 1
            else:
                assert len(fixes) == 0, f"Raw bit mask {mask} unexpectedly had fixed points!"
                prod_counts["free"] += 1
        assert prod_counts["free"] == q - 1 and prod_counts["with_fix"] == 1

        # 2. Inspect Codex's modular sum wire action d_mod(z) = (-2 - z) mod 2^t
        d_mod = [(-2 - z) % q for z in range(q)]
        assert all(d_mod[d_mod[z]] == z for z in range(q)), "d_mod must be an involution"
        mod_fixes = [z for z in range(q) if d_mod[z] == z]
        mod_is_prod = is_product_action(d_mod, t)
        mod_is_perm = is_wire_perm_symmetric(d_mod, t)

        # Verify modular sum encodes anonymously, covariantly, and decodably
        for x in range(q):
            for y in range(q):
                z = (x + y) % q
                assert z == (y + x) % q
                nx, ny = (q - 1) - x, (q - 1) - y
                assert ((nx + ny) % q) == d_mod[z]
                assert (z - x) % q == y

        if t == 1:
            # At T=1, d_mod = id (1-bit XOR), 100% invariant!
            assert mod_is_prod and mod_is_perm and len(mod_fixes) == 2
        else:
            # At T >= 2, d_mod is NEITHER bit-parallel NOR wire-permutation symmetric!
            assert not mod_is_prod, f"Expected d_mod non-product at T={t}"
            assert not mod_is_perm, f"Expected d_mod breaks wire permutation at T={t}"
            assert len(mod_fixes) == 2
            # Verify LSB z_0 = (x_0 ^ y_0) is ALWAYS invariant under d_mod!
            assert all(((d_mod[z] & 1) == (z & 1)) for z in range(q))

        print(
            f"[OK] T={t} (q={q}): bit-parallel involutions -> {prod_counts['free']}/{q} FREE (0 fix), "
            f"1/{q} all-id; d_mod(-2-z): fixes={mod_fixes}, is_product={mod_is_prod}, "
            f"wire_perm_sym={mod_is_perm}, LSB_invariant=True"
        )

    print("\nALL PILOT B37 ASSERTIONS PASSED CLEANLY!")


if __name__ == "__main__":
    run_part1_spectator_and_4cycle()
    run_part2_wire_classification()
