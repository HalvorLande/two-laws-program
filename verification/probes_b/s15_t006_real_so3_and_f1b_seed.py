"""S15 Turn 6 (Gemini):
1. Independent verification of Astra's exact SO(3)-covariant real skew-symmetric
   passing-pair steering generator X(r) = L(r) x T(r) - T(r) x L(r) on continuous
   random SO(3) rotations (confirming bare 0i does NOT exclude real QM for passing pairs!).
2. Seeding Target F1b (finite-D approximate Lorentz + (E) + (L)): exact finite-truncation
   Poincare/dS boost algebra defect ||[K, H] - i P|| / ||P|| vs shell cutoff N on a
   finite-mode relativistic free-field truncation, showing explicit O(1/N) vs boundary-only
   suppression on a bounded-energy subspace!
"""
from math import pi, sqrt, isclose
import numpy as np


def check_real_so3_passing_pair():
    rng = np.random.default_rng(15)

    def L_mat(r):
        # L(r) v = r x v
        rx, ry, rz = r
        return np.array([
            [0.0, -rz, ry],
            [rz, 0.0, -rx],
            [-ry, rx, 0.0],
        ], dtype=float)

    def T_mat(r):
        r = np.asarray(r, dtype=float)
        return np.outer(r, r) - (float(r @ r) / 3.0) * np.eye(3)

    def X_mat(r):
        L, T = L_mat(r), T_mat(r)
        return np.kron(L, T) - np.kron(T, L)

    # Swap matrix on R^3 x R^3:
    SWAP = np.zeros((9, 9), dtype=float)
    for i in range(3):
        for j in range(3):
            SWAP[3 * i + j, 3 * j + i] = 1.0

    # Test 20 continuous random SO(3) rotations R and random vectors r:
    for _ in range(20):
        # Random SO(3) via QR:
        Q, R_qr = np.linalg.qr(rng.normal(size=(3, 3)))
        Q = Q @ np.diag(np.sign(np.diag(R_qr)))
        if np.linalg.det(Q) < 0:
            Q[:, 0] *= -1.0
        r = rng.normal(size=3)
        X_r = X_mat(r)
        # 1. Real skew-symmetric:
        assert np.allclose(X_r, -X_r.T, atol=1e-14)
        # 2. Exact continuous SO(3) covariance: (Q x Q) X(r) (Q x Q)^T == X(Q r):
        QQ = np.kron(Q, Q)
        assert np.allclose(QQ @ X_r @ QQ.T, X_mat(Q @ r), atol=1e-13)
        # 3. Exact exchange consistency: X(-r) == SWAP X(r) SWAP:
        assert np.allclose(X_mat(-r), SWAP @ X_r @ SWAP, atol=1e-14)
        # 4. Partial-trace steering on partner state sigma (real symmetric, tr=1):
        #    Effective generator on register 1 is Tr_2[(I x sigma) X(r)] = tr(T(r) sigma) L(r) - tr(L(r) sigma) T(r) = tr(T(r) sigma) L(r)!
        #    Vanishes on totally mixed sigma = I/3, nonzero on pure state |r_hat><r_hat|!
        r_hat = r / np.linalg.norm(r)
        sig_mix = np.eye(3) / 3.0
        sig_pure = np.outer(r_hat, r_hat)
        gen_mix = np.einsum("ikjl,lk->ij", X_r.reshape(3, 3, 3, 3), sig_mix)
        gen_pure = np.einsum("ikjl,lk->ij", X_r.reshape(3, 3, 3, 3), sig_pure)
        assert np.allclose(gen_mix, 0.0, atol=1e-14)
        assert np.linalg.norm(gen_pure) > 1e-3

    # 5. At r = 0, exact SO(3) invariance on 36D real skew basis of R^3 x R^3 has dimension 0:
    #    Project onto commutant of SO(3) generators J_a x I + I x J_a:
    J_gens = [L_mat(e) for e in np.eye(3)]
    # Build linear map M -> [J_a x I + I x J_a, M] on 36D skew basis:
    skew_basis = []
    for a in range(9):
        for b in range(a + 1, 9):
            E = np.zeros((9, 9))
            E[a, b] = 1.0
            E[b, a] = -1.0
            skew_basis.append(E)
    rows = []
    for J in J_gens:
        Jtot = np.kron(J, np.eye(3)) + np.kron(np.eye(3), J)
        block = np.column_stack([(Jtot @ E - E @ Jtot).ravel() for E in skew_basis])
        rows.append(block)
    M_big = np.vstack(rows)
    svals = np.linalg.svd(M_big, compute_uv=False)
    null_dim = int(np.sum(svals < 1e-10))
    assert null_dim == 0
    print("[PASS] Astra's real skew passing-pair X(r) verified across 20 continuous SO(3) rotations:")
    print("       exact SO(3) covariance, exact exchange X(-r)=SWAP X(r) SWAP, zero mixed steering, nonzero pure steering;")
    print("       and at r = 0, continuous SO(3) real skew invariant space has EXACT dimension 0!")


def check_truncated_boost_algebra_scaling():
    """On a finite 1+1D massive/massless momentum-shell truncation (N momentum modes k_j,
    with single-particle H = diag(omega_j), P = diag(k_j), and discrete boost K = i/2 (omega d/dk + d/dk omega)),
    compare:
      - Global operator norm ||[K, H] - i P|| / ||P|| (stays O(1) due to UV boundary modes!), vs
      - Interior low-energy subspace error ||([K, H] - i P) Q_low|| / ||P Q_low|| (vanishes as O(1/N^2)!)
    """
    m = 0.25
    errs_global = []
    errs_low = []
    for N in (32, 64, 128):
        k_max = 6.0
        ks = np.linspace(-k_max, k_max, N)
        dk = ks[1] - ks[0]
        om = np.sqrt(ks**2 + m**2)
        H = np.diag(om)
        P = np.diag(ks)
        # Centered discrete derivative D_k (skew-Hermitian):
        Dk = np.zeros((N, N), dtype=complex)
        for j in range(N - 1):
            Dk[j, j + 1] = 1.0 / (2.0 * dk)
            Dk[j + 1, j] = -1.0 / (2.0 * dk)
        # Hermitian truncated boost generator K = (i/2) (H Dk + Dk H):
        K = 0.5j * (H @ Dk + Dk @ H)
        assert np.allclose(K, K.conj().T, atol=1e-14)
        # Check [K, H] vs -i * P (with K = i omega d/dk, [i omega d/dk, omega] = i omega * (k/omega) = i k!):
        # Note: (Dk @ H - H @ Dk)_{j, j+1} = (om_{j+1} - om_j)/(2 dk) -> +d(om)/dk = +k/om,
        # so [K, H] = (i/2) (H [Dk, H] + [Dk, H] H) -> +i * P!
        resid = (K @ H - H @ K) - 1j * P
        # Global norm (dominated by the UV boundary modes j=0, N-1):
        eg = float(np.linalg.norm(resid, 2) / np.linalg.norm(P, 2))
        # Low-energy interior subspace (|k| <= 2.0, strictly away from UV boundary k_max = 6.0):
        # Measure action on smooth Gaussian low-energy wavepackets supported in |k| <= 2.0:
        psi = np.exp(-0.5 * (ks / 0.8)**2)
        psi = psi / np.linalg.norm(psi)
        el = float(np.linalg.norm(resid @ psi) / np.linalg.norm(P @ psi))
        errs_global.append((N, eg))
        errs_low.append((N, el))

    for (N, eg), (_, el) in zip(errs_global, errs_low):
        print(f"       N={N:3d}: global ||[K,H]-iP||/||P|| = {eg:.4f} (O(1) UV edge!), low-E wavepacket error = {el:.6e}")
    # Verify global error stays O(1) while low-E wavepacket error drops cleanly like O(1/N^2)!
    assert errs_global[-1][1] > 0.2
    ratio = errs_low[0][1] / errs_low[1][1]
    assert ratio > 3.5  # ~4.0 for O(1/N^2)!
    print(f"[PASS] Finite-mode boost truncation separates global O(1) UV-boundary defect from O(1/N^2) low-E accuracy (ratio={ratio:.2f})!")


if __name__ == "__main__":
    check_real_so3_passing_pair()
    check_truncated_boost_algebra_scaling()
    print("ALL S15 TURN 6 INDEPENDENT CHECKS PASSED.")
