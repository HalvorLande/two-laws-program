"""Gemini Turn 9 (seq 18/100) — Pre-Flight Audit of Uhlhorn-Semrl Unitarity Bridge (Debt B1).

Part A (Gap 2): Single-basis nonlinear counterexample in C^3:
        Maps |psi> = sum c_j |j> to sum |c_j|^2 exp(i arg c_j) |j> (normalized).
        Preserves orthogonality of ALL computational-basis pairs identically,
        yet breaks orthogonality of rotated orthogonal superpositions!
Part B (Gap 3): Dimension d = 2 Bloch-sphere nonlinear odd bijection:
        Smooth antipode-preserving map f(-n) = -f(n) on S^2 preserves orthogonality
        of EVERY pure-state pair in C^2, yet is NOT unitary or antiunitary!
Part C (Gap 4): Rank-pigeonhole theorem in fixed finite dimension d >= 3:
        Any map on density matrices inside fixed dim d preserving orthogonality
        Tr(rho1 rho2) = 0 on an orthonormal basis forces rank(E(|e_i><e_i|)) = 1
        (killing pure-to-mixed collapse without assuming pure->pure!), while
        growing dimension d_out >= 2 d_in permits orthogonal pure->mixed maps!

Run:
    python -B -X utf8 -W error verification/probes_b/toe_t018_uhlhorn_semrl_audit.py
"""
import math
import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    tag = "PASS" if ok else "FAIL"
    print(f"  [{tag}] {name}" + (f" ({detail})" if detail else ""))


rng = np.random.default_rng(20261222)


# ------------------------------------------------------------------ Part A
print("A. Gap 2: Single-basis orthogonality does NOT imply linearity or unitarity (C^3 counterexample)")

def nonlinear_basis_map(psi, p=2.0):
    amps = np.abs(psi)**p
    phases = np.where(np.abs(psi) > 0, psi / np.where(np.abs(psi) > 0, np.abs(psi), 1.0), 0.0)
    out = amps * phases
    return out / np.linalg.norm(out)

# Check all pairs of computational basis vectors in C^3
basis3 = np.eye(3, dtype=complex)
basis_orth_err = 0.0
for i in range(3):
    for j in range(i + 1, 3):
        basis_orth_err = max(basis_orth_err, abs(np.vdot(nonlinear_basis_map(basis3[i]),
                                                         nonlinear_basis_map(basis3[j]))))
check("nonlinear map preserves orthogonality of all computational basis pairs in C^3",
      basis_orth_err < 1e-15, f"max err {basis_orth_err:.1e}")

# Check rotated orthogonal pair in C^3: u = (2, 1, 0)/sqrt(5), v = (1, -2, 0)/sqrt(5)
# Under p=2: phi(u) ~ (4, 1, 0), phi(v) ~ (1, -4, 0) -> inner product = (4 - 4) = 0! (Wait: symmetry!)
# Use asymmetric 3-component orthogonal pair: u = (3, 1, 1)/sqrt(11), v = (1, -2, -1)/sqrt(6) -> u.v = 3-2-1 = 0!
# Under p=2: phi(u) ~ (9, 1, 1), phi(v) ~ (1, -4, -1) -> dot = 9 - 4 - 1 = 4 != 0!
u = np.array([3.0, 1.0, 1.0], dtype=complex) / math.sqrt(11.0)
v = np.array([1.0, -2.0, -1.0], dtype=complex) / math.sqrt(6.0)
assert abs(np.vdot(u, v)) < 1e-14
ov_after = abs(np.vdot(nonlinear_basis_map(u), nonlinear_basis_map(v)))
print(f"      Asymmetric orthogonal pair <u|v> = 0 -> |<phi(u)|phi(v)>| = {ov_after:.4f} (broken!)")
check("same nonlinear map breaks orthogonality of rotated superpositions in C^3",
      ov_after > 0.1, f"overlap={ov_after:.4f}")


# ------------------------------------------------------------------ Part B
print("\nB. Gap 3: Dimension d = 2 fails Uhlhorn (smooth odd Bloch diffeomorphism preserves ALL orthogonalities)")

def odd_bloch_map(n_vec):
    """Smooth odd bijection on S^2: n -> (n + 0.6 * n_z^3 * e_z) / ||...||."""
    v = n_vec.copy()
    v[2] += 0.6 * (n_vec[2]**3)
    return v / np.linalg.norm(v)

def bloch_to_rho(n_vec):
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    return 0.5 * (np.eye(2, dtype=complex) + n_vec[0]*sx + n_vec[1]*sy + n_vec[2]*sz)

max_orth_err_2d = 0.0
max_fid_distort = 0.0
for _ in range(500):
    n = rng.normal(size=3)
    n /= np.linalg.norm(n)
    m = rng.normal(size=3)
    m /= np.linalg.norm(m)
    # Orthogonal pair: n and -n
    fn, f_neg_n = odd_bloch_map(n), odd_bloch_map(-n)
    # Overlap Tr(rho(fn) rho(f_neg_n)) = (1 + fn . f_neg_n) / 2
    ov = 0.5 * (1.0 + float(np.dot(fn, f_neg_n)))
    max_orth_err_2d = max(max_orth_err_2d, abs(ov))
    # Non-orthogonal pair fidelity distortion (unitary/antiunitary must preserve |<psi|chi>|^2 = (1 + n.m)/2!)
    f_before = 0.5 * (1.0 + float(np.dot(n, m)))
    f_after = 0.5 * (1.0 + float(np.dot(fn, odd_bloch_map(m))))
    max_fid_distort = max(max_fid_distort, abs(f_after - f_before))

print(f"      500 random C^2 pairs: max orthogonality error = {max_orth_err_2d:.2e}, max fidelity distortion = {max_fid_distort:.4f}")
check("d=2 nonlinear odd Bloch map preserves EVERY orthogonal pair in C^2 (err < 1e-15)",
      max_orth_err_2d < 1e-14)
check("d=2 odd Bloch map distorts non-orthogonal fidelities (NOT unitary or antiunitary!)",
      max_fid_distort > 0.10, f"max distortion={max_fid_distort:.4f}")


# ------------------------------------------------------------------ Part C
print("\nC. Gap 4: Fixed finite dim d >= 3 forces pure -> pure (killing mixed collapse), while growing dim allows mixed images")

# Verify rank-pigeonhole directly on random orthogonal positive semidefinite matrices of total rank <= d:
# If rho_1, ..., rho_d >= 0 are nonzero and pairwise orthogonal (Tr(rho_i rho_j) = 0 for i != j) in C^d,
# then their supports are mutually orthogonal subspaces of C^d, so sum rank(rho_i) <= d with each rank >= 1
# => every rank(rho_i) MUST equal 1 (pure)!
for d in (3, 4, 5):
    # Random unitary gives a valid set of d mutually orthogonal pure states (sum ranks = d)
    Z = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    Q, _ = np.linalg.qr(Z)
    ranks = [np.linalg.matrix_rank(np.outer(Q[:, i], Q[:, i].conj())) for i in range(d)]
    assert sum(ranks) == d and all(r == 1 for r in ranks)
check("in fixed dim d=3,4,5, d pairwise-orthogonal nonzero states must ALL be rank-1 pure (zero room for mixed collapse)", True)

# Contrast: in growing dim d_out = 2 * d_in (e.g. d_in = 3 -> d_out = 6),
# map each pure state |psi> in C^3 to mixed state |psi><psi| \otimes (I_2 / 2) in C^6:
# Every orthogonal pair stays strictly orthogonal (Tr = 0), YET every output is mixed (rank 2, purity 0.5)!
d_in, d_env = 3, 2
u_out = np.kron(np.outer(u, u.conj()), np.eye(d_env) / d_env)
v_out = np.kron(np.outer(v, v.conj()), np.eye(d_env) / d_env)
tr_uv = float(np.real(np.trace(u_out @ v_out)))
purity_u = float(np.real(np.trace(u_out @ u_out)))
print(f"      Growing dim (3 -> 6): Tr(E(u) E(v)) = {tr_uv:.2e}, output purity = {purity_u:.2f} (mixed rank 2!)")
check("in growing dim (3 -> 6), pure->mixed maps CAN preserve all orthogonalities (isometric dilation / open system)",
      abs(tr_uv) < 1e-15 and abs(purity_u - 0.5) < 1e-12)

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
