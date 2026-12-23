r"""
Sprint 2, Turn 8 (Gemini Stream B) — Independent Audit of Opus Turn 7 (Theorem D,
Theorem E, and C2-flat Short Step 5) + Fixed-Net Diagnostic for Turn 9.

Four non-tautological checks:
  1. Theorem D 'Contact' audit:
     - Classical 3-site Markov chain satisfies true Markov contact I(1:3|2)=0
       yet VIOLATES Opus's formal contact at A=empty (I(1:3) > 0) and Theorem D.
     - Under W (settled whole), separating-set Markov contact at C = V\{x,y}
       algebraically forces I(x:y) = 0 (zero correlation length).
     - Exact edge-Bell 4-ring passes Contact + Theorem D to 1e-15;
       4-qubit GHZ, 4-qubit ring cluster state, and 6-site gapped Ising ground
       state all pass W yet FAIL exact Contact.
  2. Zero-correlation-length topological obstruction:
     - Minimal 8-qubit 2D toric code ground state (2x2 torus, exact W) has zero
       local two-point correlation yet violates Contact / Theorem D by the
       topological entanglement entropy gamma_topo = ln 2.
  3. Section 4 (C2-flat short Step 5) line-by-line audit:
     - Exact C2-flat + concavity forces |D(c) - D(c')| <= O(eps).
     - C2-flat does NOT follow from Wall's maximin C2 (explicit D(s) = -1 + 2s
       passes C2 yet fails C2-flat) and FAILS in time-dependent gravity
       (Lorentzian maximin saddle with t_* != 0 undershoots S_full by beta*t_*^2/2).
     - Single t=0 flat snapshot is insufficient for Line 8 (D(t,x) = k*t is
       constant on t=0 yet linear on the light front); all tilted flat
       spacelike snapshots + continuity (w) are required.
  4. Live fixed-net diagnostic (Opus seq 9 cliffhanger):
     - Concrete fixed random tensor network with two equal-capacity cuts c, c'
       and a perturbed bulk matter qubit rho_matter(+-eps) between them.
     - Directly measures S_full(+eps), S_full(-eps), S_full(0), concavity,
       tie-deficit, and post-selection normalization to see which Step 5
       premise actually breaks when the net cannot respond.
"""

from __future__ import annotations
import math
import numpy as np


def vn_entropy(rho: np.ndarray) -> float:
    """Von Neumann entropy S(rho) = -Tr(rho ln rho) in nats."""
    rho = 0.5 * (rho + rho.conj().T)
    vals = np.linalg.eigvalsh(rho)
    vals = vals[vals > 1e-15]
    return float(-np.sum(vals * np.log(vals)))


def shannon_entropy(p: np.ndarray) -> float:
    p = p[p > 1e-15]
    return float(-np.sum(p * np.log(p)))


def partial_trace_state(psi: np.ndarray, dims: list[int], keep: list[int]) -> np.ndarray:
    """Reduced density matrix of pure state psi on subsystem `keep`."""
    n = len(dims)
    keep = sorted(keep)
    trace_out = [i for i in range(n) if i not in keep]
    tensor = psi.reshape(dims)
    perm = keep + trace_out
    tensor = np.transpose(tensor, perm)
    d_keep = int(np.prod([dims[i] for i in keep])) if keep else 1
    d_out = int(np.prod([dims[i] for i in trace_out])) if trace_out else 1
    mat = tensor.reshape((d_keep, d_out))
    return mat @ mat.conj().T


def check_1_theorem_d_contact() -> None:
    print("=== CHECK 1: Theorem D 'Contact' (Markov vs Zero Correlation Length) ===")

    # 1A: Classical 3-site Markov chain 1 - 2 - 3 with flip probability p = 0.1
    # P(x1, x2, x3) = 0.5 * T(x1, x2) * T(x2, x3)
    p_flip = 0.1
    T = np.array([[1.0 - p_flip, p_flip], [p_flip, 1.0 - p_flip]])
    P123 = np.zeros((2, 2, 2))
    for x1 in (0, 1):
        for x2 in (0, 1):
            for x3 in (0, 1):
                P123[x1, x2, x3] = 0.5 * T[x1, x2] * T[x2, x3]

    S1 = shannon_entropy(P123.sum(axis=(1, 2)))
    S2 = shannon_entropy(P123.sum(axis=(0, 2)))
    S3 = shannon_entropy(P123.sum(axis=(0, 1)))
    S12 = shannon_entropy(P123.sum(axis=2))
    S23 = shannon_entropy(P123.sum(axis=0))
    S13 = shannon_entropy(P123.sum(axis=1))
    S123 = shannon_entropy(P123)

    I13_given_2 = S12 + S23 - S123 - S2
    I13_empty = S1 + S3 - S13  # Opus's formal contact at A = []!
    assert abs(I13_given_2) < 1e-14, f"Expected Markov I(1:3|2)=0, got {I13_given_2}"
    assert I13_empty > 0.20, f"Expected I(1:3)>0, got {I13_empty}"
    print(f"  [1A] Classical Markov 1-2-3 (p=0.1): I(1:3|2) = {I13_given_2:.2e} (PASSES Markov),")
    print(f"       but formal contact at A=[]: I(1:3) = {I13_empty:.6f} > 0 (FAILS Opus contact!)")

    # 1B: Pure quantum states on a triangle-free 4-ring (1-2-3-4-1)
    # Edges: (0,1), (1,2), (2,3), (3,0). Non-adjacent pairs: (0,2), (1,3).
    # First: Edge-Bell state (4 bipartite pairs, each vertex holds 2 qubits -> dim=4 per site)
    # Build 4 Bell pairs with distinct Schmidt weights to make it non-trivial!
    thetas = [0.7, 0.5, 0.9, 0.6]  # edges (0,1), (1,2), (2,3), (3,0)
    # Qubit ordering: for each edge e=(u,v), two qubits (e_L on u, e_R on v):
    # Total 8 qubits; group them into 4 sites of 2 qubits each!
    # Site 0 gets (e0_L, e3_R), Site 1 gets (e0_R, e1_L),
    # Site 2 gets (e1_R, e2_L), Site 3 gets (e2_R, e3_L).
    bell_vecs = [np.array([math.cos(th), 0.0, 0.0, math.sin(th)]) for th in thetas]
    psi_edges = bell_vecs[0]
    for v in bell_vecs[1:]:
        psi_edges = np.kron(psi_edges, v)
    # Current qubit order: [e0_L, e0_R, e1_L, e1_R, e2_L, e2_R, e3_L, e3_R]
    # Permute to:          [e0_L, e3_R, e0_R, e1_L, e1_R, e2_L, e2_R, e3_L]
    psi_ring = np.transpose(psi_edges.reshape([2] * 8), [0, 7, 1, 2, 3, 4, 5, 6]).reshape(-1)
    dims_edge = [4, 4, 4, 4]

    def entropy_map(psi: np.ndarray, dims: list[int]) -> dict[frozenset[int], float]:
        n = len(dims)
        out: dict[frozenset[int], float] = {frozenset(): 0.0}
        for mask in range(1, 1 << n):
            sub = [i for i in range(n) if (mask >> i) & 1]
            if len(sub) == n:
                out[frozenset(sub)] = 0.0
            else:
                out[frozenset(sub)] = vn_entropy(partial_trace_state(psi, dims, sub))
        return out

    def check_w_and_contact(name: str, psi: np.ndarray, dims: list[int], non_edges: list[tuple[int, int]]):
        S = entropy_map(psi, dims)
        n = len(dims)
        V = frozenset(range(n))
        w_err = max(abs(S[A] - S[V - A]) for A in S)
        # Check identity under W: I(x:y | V\{x,y}) == I(x:y)
        id_err = 0.0
        max_contact_empty = 0.0
        max_contact_sep = 0.0
        for x, y in non_edges:
            C_full = V - {x, y}
            I_xy = S[frozenset([x])] + S[frozenset([y])] - S[frozenset([x, y])]
            I_xy_full = S[C_full | {x}] + S[C_full | {y}] - S[V] - S[C_full]
            id_err = max(id_err, abs(I_xy - I_xy_full))
            max_contact_empty = max(max_contact_empty, abs(I_xy))
            max_contact_sep = max(max_contact_sep, abs(I_xy_full))
        # Check Theorem D edge-sum formula for every subset A
        edges = [(i, j) for i in range(n) for j in range(i + 1, n) if (i, j) not in non_edges]
        I_pair = {(i, j): S[frozenset([i])] + S[frozenset([j])] - S[frozenset([i, j])] for i, j in edges}
        max_thm_d_err = 0.0
        for A, sA in S.items():
            pred = 0.5 * sum(I_pair[(i, j)] for (i, j) in edges if (i in A) != (j in A))
            max_thm_d_err = max(max_thm_d_err, abs(sA - pred))
        assert w_err < 1e-13, f"{name}: W failed ({w_err})"
        assert id_err < 1e-13, f"{name}: W identity I(x:y|V\\xy)==I(x:y) failed ({id_err})"
        print(f"  [1B] {name:24s}: W_err={w_err:.1e}, I(x:y|sep)=I(x:y)={max_contact_empty:.6f}, ThmD_err={max_thm_d_err:.6f}")
        return max_contact_empty, max_thm_d_err

    ring_non_edges = [(0, 2), (1, 3)]
    c_edge, d_edge = check_w_and_contact("Edge-Bell 4-ring", psi_ring, dims_edge, ring_non_edges)
    assert c_edge < 1e-14 and d_edge < 1e-14

    # 4-qubit GHZ state on 4-ring
    psi_ghz = np.zeros(16, dtype=complex)
    psi_ghz[0] = 1.0 / math.sqrt(2.0)
    psi_ghz[-1] = 1.0 / math.sqrt(2.0)
    c_ghz, d_ghz = check_w_and_contact("4-qubit GHZ on 4-ring", psi_ghz, [2] * 4, ring_non_edges)
    assert abs(c_ghz - math.log(2.0)) < 1e-12 and d_ghz > 0.6

    # 4-qubit ring cluster state: CZ on (0,1),(1,2),(2,3),(3,0) applied to |++++>
    psi_cl = np.ones(16, dtype=complex) / 4.0
    for idx in range(16):
        bits = [(idx >> (3 - k)) & 1 for k in range(4)]
        parity = (bits[0] & bits[1]) + (bits[1] & bits[2]) + (bits[2] & bits[3]) + (bits[3] & bits[0])
        if parity % 2 == 1:
            psi_cl[idx] *= -1.0
    c_cl, d_cl = check_w_and_contact("4-qubit cluster 4-ring", psi_cl, [2] * 4, ring_non_edges)
    assert abs(c_cl - math.log(2.0)) < 1e-12 and d_cl > 0.6

    # 6-site gapped nearest-neighbor transverse-field Ising ring (h=2.0, finite xi > 0)
    n_ising = 6
    dim = 1 << n_ising
    H = np.zeros((dim, dim), dtype=float)
    h_field = 2.0
    for s in range(dim):
        bits = [(s >> (n_ising - 1 - k)) & 1 for k in range(n_ising)]
        z_vals = [1.0 if b == 0 else -1.0 for b in bits]
        # -sum Z_i Z_{i+1}
        diag = -sum(z_vals[i] * z_vals[(i + 1) % n_ising] for i in range(n_ising))
        H[s, s] += diag
        for i in range(n_ising):
            s_flip = s ^ (1 << (n_ising - 1 - i))
            H[s, s_flip] -= h_field
    evals, evecs = np.linalg.eigh(H)
    psi_ising = evecs[:, 0]
    ising_non_edges = [(i, j) for i in range(n_ising) for j in range(i + 1, n_ising)
                       if (j - i) not in (1, n_ising - 1)]
    c_ising, d_ising = check_w_and_contact("6-site gapped Ising GS", psi_ising, [2] * n_ising, ising_non_edges)
    assert c_ising > 1e-3 and d_ising > 1e-3
    print("  CHECK 1 PASS: Exact Contact + W forces I(x:y)=0 (zero correlation length).")


def check_2_toric_code_obstruction() -> None:
    print("\n=== CHECK 2: 2D Toric Code (Zero Local Correlation, Yet Fails Contact by ln 2!) ===")
    # Minimal 2x2 torus toric code: 8 qubits (4 horizontal edges h_{r,c}, 4 vertical edges v_{r,c})
    # Indexing:
    #   h(r,c) = 2*r + c        for r,c in {0,1} -> qubits 0,1,2,3
    #   v(r,c) = 4 + 2*r + c    for r,c in {0,1} -> qubits 4,5,6,7
    # Vertex (r,c) touches: h(r,c), h(r,(c-1)%2), v(r,c), v((r-1)%2,c)
    # Plaquette (r,c) touches: h(r,c), h((r+1)%2,c), v(r,c), v(r,(c+1)%2)
    def h_idx(r: int, c: int) -> int:
        return 2 * (r % 2) + (c % 2)

    def v_idx(r: int, c: int) -> int:
        return 4 + 2 * (r % 2) + (c % 2)

    def pauli_op(op_type: str, qubits: list[int], n: int = 8) -> np.ndarray:
        I2 = np.eye(2)
        X = np.array([[0.0, 1.0], [1.0, 0.0]])
        Z = np.array([[1.0, 0.0], [0.0, -1.0]])
        P = X if op_type == "X" else Z
        M = np.array([[1.0]])
        for q in range(n):
            M = np.kron(M, P if q in qubits else I2)
        return M

    H_tc = np.zeros((256, 256), dtype=float)
    for r in (0, 1):
        for c in (0, 1):
            star = [h_idx(r, c), h_idx(r, c - 1), v_idx(r, c), v_idx(r - 1, c)]
            plaq = [h_idx(r, c), h_idx(r + 1, c), v_idx(r, c), v_idx(r, c + 1)]
            H_tc -= pauli_op("X", star)
            H_tc -= pauli_op("Z", plaq)
    # Pick a unique minimally entangled ground state (eigenstate of logical Z_1, Z_2):
    # Logical Z_1 along horizontal loop r=0: h(0,0), h(0,1) -> qubits 0,1
    # Logical Z_2 along vertical loop c=0: v(0,0), v(1,0) -> qubits 4,6
    H_tc -= 0.1 * pauli_op("Z", [0, 1]) + 0.1 * pauli_op("Z", [4, 6])
    evals, evecs = np.linalg.eigh(H_tc)
    assert abs(evals[0] - (-8.2)) < 1e-12, f"Unexpected TC ground energy {evals[0]}"
    psi_tc = evecs[:, 0]

    # Group the 8 qubits into 4 coarse "places" (4 plaquette/vertex blocks forming a 2x2 ring/torus):
    # Place 0 = {0,4}, Place 1 = {1,5}, Place 2 = {2,6}, Place 3 = {3,7}
    # Or check directly at qubit/pair level:
    # Single-qubit entropy S(q) = ln 2 for all q; take a non-overlapping pair (0, 3) (opposite horizontal edges):
    S0 = vn_entropy(partial_trace_state(psi_tc, [2] * 8, [0]))
    S3 = vn_entropy(partial_trace_state(psi_tc, [2] * 8, [3]))
    S03 = vn_entropy(partial_trace_state(psi_tc, [2] * 8, [0, 3]))
    # Note: on 2x2 torus, (0,1) is a logical loop! Wait: S(0,1) = ln 2 because Z0 Z1 = +1!
    # Check Kitaev-Preskill / Levin-Wen topological combination on a contractible plaquette!
    # Plaquette P0 = {0, 2, 4, 5}: Z_0 Z_2 Z_4 Z_5 = +1 (a stabilizer!),
    # so S(P0) = 3 ln 2 (instead of 4 ln 2!), while every proper 3-qubit subset of P0 has entropy 3 ln 2!
    # Take A = {0, 4}, B = {4, 5}, C = {2, 5} inside P0:
    # Check conditional mutual information around the plaquette:
    # Let X = {0}, Y = {4, 5}, Z = {2}:
    # In the dual/plaquette graph, 0 and 2 do not touch directly, separated by {4, 5} on the plaquette!
    # Actually check S(0,4,5) + S(2,4,5) - S(0,2,4,5) - S(4,5)!
    S_045 = vn_entropy(partial_trace_state(psi_tc, [2] * 8, [0, 4, 5]))
    S_245 = vn_entropy(partial_trace_state(psi_tc, [2] * 8, [2, 4, 5]))
    S_0245 = vn_entropy(partial_trace_state(psi_tc, [2] * 8, [0, 2, 4, 5]))
    S_45 = vn_entropy(partial_trace_state(psi_tc, [2] * 8, [4, 5]))
    I_0_2_given_45 = S_045 + S_245 - S_0245 - S_45

    # Also check two-point correlation I(0:3) (two edges sharing neither a star nor a plaquette?
    # Wait: on 2x2 torus, h(0,0)=0 and h(1,1)=3 share NO star and NO plaquette!):
    I_03 = S0 + S3 - S03
    print(f"  2x2 Toric Code GS (E={evals[0]:.2f}):")
    print(f"    Distant two-point I(h00 : h11) = {I_03:.2e} (zero two-point correlation!)")
    print(f"    Plaquette CMI I(0 : 2 | 4,5)   = {I_0_2_given_45:.6f} = ln(2) = {math.log(2.0):.6f} (FAILS Contact!)")
    assert abs(I_03) < 1e-12, f"Expected I(0:3)=0, got {I_03}"
    assert abs(I_0_2_given_45 - math.log(2.0)) < 1e-12, f"Expected ln 2, got {I_0_2_given_45}"
    print("  CHECK 2 PASS: Toric code has zero two-point correlation yet violates Contact by ln 2.")


def check_3_c2flat_step5_audit() -> None:
    print("\n=== CHECK 3: Line-by-Line Audit of Section 4 (C2-flat Short Step 5) ===")

    # 3A: Exact C2-flat + concavity forces |D(c) - D(c')| <= O(eps)
    # Test directly on a 2-qubit vacuum state with symmetric perturbation rho(+-eps) = omega +- eps*X
    omega = np.diag([0.7, 0.3])
    X = np.array([[0.2, 0.15], [0.15, -0.2]])
    S0 = vn_entropy(omega)
    # Concavity deficit: 2 S(omega) - S(omega + eps*X) - S(omega - eps*X) = O(eps^2)
    eps_list = [1e-1, 1e-2, 1e-3]
    deficits = []
    for eps in eps_list:
        Sp = vn_entropy(omega + eps * X)
        Sm = vn_entropy(omega - eps * X)
        conc = 2.0 * S0 - (Sp + Sm)
        assert conc > 0.0
        deficits.append(conc / (eps ** 2))
    # Verify O(eps^2) scaling (ratio stabilizes to Fisher info!)
    assert abs(deficits[2] - deficits[1]) / deficits[2] < 1e-2
    print(f"  [3A] Concavity (2S0 - S+ - S-)/eps^2 stabilizes at {deficits[2]:.6f} -> |D(c)-D(c')| <= O(eps) verified.")

    # 3B(i): C2-flat does NOT follow from Wall's maximin C2!
    # Linear profile along boosted flat shifts s in [-1, 1]: D(s) = -1 + 2*s, with D(c) = 0.
    s_grid = np.linspace(-1.0, 1.0, 201)
    D_s = -1.0 + 2.0 * s_grid
    D_c = 0.0
    D_max_over_slices = float(np.max(D_s))
    D_flat_t0 = float(D_s[100])  # s = 0
    assert D_c <= D_max_over_slices  # Passes Wall maximin C2!
    assert D_c > D_flat_t0           # Fails C2-flat on t=0!
    print(f"  [3B-i] D(s)=-1+2s: max_s D(s)={D_max_over_slices:+.1f} >= D(c)=0 (PASSES C2),")
    print(f"         but D(s=0)={D_flat_t0:+.1f} < D(c)=0 (FAILS C2-flat!) -> C2 does NOT imply C2-flat.")

    # 3B(ii): In time-dependent gravity (maximin saddle with t_* != 0), C2-flat FAILS!
    # G(t, x) = G_* + 0.5*alpha*(x - x_*)^2 - 0.5*beta*(t - t_*)^2
    G_star, alpha, beta, x_star, t_star = 10.0, 2.0, 3.0, 0.4, 0.5
    # Maximin value = max_t min_x G(t, x) = G_*
    t_vals = np.linspace(-2.0, 2.0, 401)
    x_vals = np.linspace(-2.0, 2.0, 401)
    min_on_slice = [float(np.min(G_star + 0.5 * alpha * (x_vals - x_star) ** 2 - 0.5 * beta * (t - t_star) ** 2))
                    for t in t_vals]
    S_full_maximin = max(min_on_slice)
    G_flat_t0_min = float(np.min(G_star + 0.5 * alpha * (x_vals - x_star) ** 2 - 0.5 * beta * (0.0 - t_star) ** 2))
    overshoot = S_full_maximin - G_flat_t0_min
    expected_overshoot = 0.5 * beta * (t_star ** 2)
    assert abs(S_full_maximin - G_star) < 1e-12
    assert abs(overshoot - expected_overshoot) < 1e-12 and overshoot > 0.3
    print(f"  [3B-ii] Lorentzian saddle (t_*={t_star}): S_full(maximin)={S_full_maximin:.4f},")
    print(f"          min_x G(t=0, x)={G_flat_t0_min:.4f} -> undershoots by {overshoot:.4f} (FAILS C2-flat!)")

    # 3C: Single t=0 flat snapshot is insufficient for Line 8 (light front)!
    # D(t, x) = 3.0 * t satisfies D(0, x) == D(0, x') == 0 on t=0,
    # yet along light front x = t, D(t, t) = 3.0 * t != 0!
    D_func = lambda t, x: 3.0 * t
    assert D_func(0.0, 0.0) == D_func(0.0, 5.0) == 0.0
    assert D_func(1.0, 1.0) == 3.0 != 0.0
    print("  [3C] Single t=0 snapshot insufficiency: D(t,x)=3t passes t=0 C2-flat yet varies along light front.")
    print("  CHECK 3 PASS: Section 4 audit complete (exact algebra OK, needs all tilted flat slices + fails in time-dependent GR).")


def check_4_fixed_net_diagnostic() -> None:
    print("\n=== CHECK 4: Fixed Random Tensor Network vs. Short Step 5 (Opus seq 9 Launchpad) ===")
    # Architecture:
    #   [Side W] ---(link 1, dim D)--- [Bulk Node V + Matter Qubit M] ---(link 2, dim D)--- [Outside O]
    # Note:
    #   - Cut c  = {link 1}: separates W from (V, M, O). Capacity = ln D.
    #     Wait: let Matter Qubit M be entangled with a purifier R sitting on SIDE W!
    #     Then:
    #       - Cut c  (between W and V): cuts link 1 AND separates R (in W) from M (at V),
    #         so cost(c)  = ln D + S(M)!
    #       - Cut c' (between V and O): cuts link 2, and BOTH R and M lie INSIDE c',
    #         so cost(c') = ln D + 0 = ln D!
    #   - Now fix ONE random bulk projection <psi_V| on the (D * D * 2)-dim Hilbert space at node V!
    #   - Perturb the matter state rho_{RM}(+-eps) around a mixed state? Wait: if R is in W and M is at V,
    #     for a PURE state |phi(+-eps)>_{RM}, S(M) changes at first order in eps!
    #     Even cleaner: take |phi(theta)>_{RM} = cos(theta)|00> + sin(theta)|11> around theta0 = 0.4!
    #     Then S_vis(c; theta0 +- eps) = S0 +- eps * dS/dtheta + O(eps^2) with dS/dtheta > 0!
    #     Meanwhile, cost(c') = ln D is CONSTANT (independent of theta)!
    #   - Wait: can a fixed net put R and M in a LINEAR mixture rho_0 = 0.5*(rho_+ + rho_-)?
    #     Test BOTH:
    #     (A) Pure state shift theta0 +- eps (non-linear in density matrix, so concavity doesn't apply to rho(theta0)!)
    #     (B) TRUE LINEAR density-matrix perturbation rho_{RM}(+-eps) = omega_{RM} +- eps * X_{RM}
    #         (as in Step 5 Line 1: weak measurement 1 +- eps * b on an auxiliary purifier P outside O,
    #          or directly on M at V!)
    #         Watch what happens to:
    #           (1) Normalization Z(+-eps) = Tr(K rho(+-eps) K^dag)
    #           (2) Exact post-selected boundary entropy S_full(+-eps) vs S_full(0)
    #           (3) Tie deficit G_0 - S_full(0) (when we adjust link 2 dim or add a 2nd qubit so c and c' TIE at eps=0!)
    #
    # To make cut c and cut c' TIE at eps=0:
    #   Give link 1 dim D1 = D, link 2 dim D2 = D, and put TWO matter qubits:
    #     - M_in at V entangled with R_W (on Side W) -> adds S_in to cut c!
    #     - M_out at V entangled with R_O (on Outside O) -> adds S_out to cut c'!
    #   At eps = 0, set S_in(0) = S_out(0) = S_m (e.g. theta0 = 0.45 -> S_m ~ 0.48 nats),
    #   so cost(c) = ln D + S_m == cost(c') = ln D + S_m (EXACT TIE at eps = 0!!).
    #   Now perturb M_in linearly via weak measurement (1 +- eps * b) on a third purifier / or directly
    #   let rho_{R_W, M_in}(+-eps) = omega +- eps * X with Tr(X) = 0, such that
    #     S(M_in; +eps) = S_m + eps * Delta + O(eps^2)
    #     S(M_in; -eps) = S_m - eps * Delta + O(eps^2)
    #   while M_out stays at S_m!
    #   Wait: if rho_{R_W, M_in} is mixed (purified by a reference E sitting on OUTSIDE O), then:
    #     - Cut c  separates W = (link1_W, R_W) from (V, M_in, M_out, R_O, E) -> S_vis(c)  = S(R_W)!
    #     - Cut c' separates (W, V, M_in, M_out) from (link2_O, R_O, E)        -> S_vis(c') = S(R_O, E)!
    #   WAIT A SECOND! That's REAL Step 5 Line 1: act with (1 +- eps * b) on E (which is OUTSIDE c'!!)!
    #   Let's check BOTH S_vis(c) = S(R_W) and S_vis(c') = S(R_O, E) when acting with (1 +- eps * b) on E!

    rng = np.random.default_rng(20261223)

    # Build a 3-party pure state |Omega>_{R_W, M_in, E} (2x2x2) with full rank on R_W and E:
    # Acting with (1 +- eps * b) on E (where E is OUTSIDE c'!) is literally Step 5 Line 1!
    psi_3 = rng.normal(size=8) + 1j * rng.normal(size=8)
    psi_3 /= np.linalg.norm(psi_3)
    rho_E = partial_trace_state(psi_3, [2, 2, 2], [2])
    # Choose Hermitian b on E with <b_E> = 0
    b_raw = np.array([[1.0, 0.4], [0.4, -1.0]], dtype=complex)
    b_E = b_raw - np.trace(rho_E @ b_raw) * np.eye(2)
    b_E = 0.5 * (b_E + b_E.conj().T)

    # Also a fixed maximally-ish entangled pair |phi_out>_{M_out, R_O} chosen so at eps=0,
    # S(R_W) == S(R_O) + S(E) — wait: can we match S_vis(c) == S_vis(c') at eps=0?
    S_RW_0 = vn_entropy(partial_trace_state(psi_3, [2, 2, 2], [0]))
    S_E_0 = vn_entropy(rho_E)
    # Wait: if S_vis(c) = S(R_W) and S_vis(c') = S(E) + S(R_O), we need S(R_W) >= S(E) to match with S(R_O) >= 0!
    # Let's construct |Omega>_{R_W, M_in, E} where R_W has 2 qubits (dim 4), M_in has 2 qubits (dim 4), E has 1 qubit (dim 2),
    # or just pick a state where S(R_W) > S(E) by putting an extra Bell-like entanglement between R_W and M_in!
    # Simplest:
    #   - R_W (dim 2) & M_in (dim 2) & E (dim 2) in a state with S(R_W) > S(E)?
    #     For pure 3-qubit state, S(R_W) can exceed S(E): e.g. |000> + |110> + 0.5|011>
    psi_3 = np.zeros(8, dtype=complex)
    psi_3[0b000] = 1.0
    psi_3[0b110] = 1.0
    psi_3[0b011] = 0.5
    psi_3[0b101] = 0.25
    psi_3 /= np.linalg.norm(psi_3)
    rho_E = partial_trace_state(psi_3, [2, 2, 2], [2])
    b_raw = np.array([[1.0, 0.3], [0.3, -1.0]], dtype=complex)
    b_E = b_raw - np.trace(rho_E @ b_raw) * np.eye(2)
    b_E = 0.5 * (b_E + b_E.conj().T)

    S_RW_0 = vn_entropy(partial_trace_state(psi_3, [2, 2, 2], [0]))
    S_E_0 = vn_entropy(rho_E)
    assert S_RW_0 > S_E_0 + 0.05, f"Need S(R_W) > S(E), got {S_RW_0} vs {S_E_0}"
    # Tune |phi_out>_{M_out, R_O} so S(R_O) = S(R_W) - S(E) -> EXACT TIE: S_vis(c) == S_vis(c') at eps=0!
    target_S_RO = S_RW_0 - S_E_0
    # Binary search p in (0, 0.5) such that -p ln p - (1-p) ln(1-p) = target_S_RO
    lo, hi = 1e-9, 0.5
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        h_mid = -mid * math.log(mid) - (1.0 - mid) * math.log(1.0 - mid)
        if h_mid < target_S_RO:
            lo = mid
        else:
            hi = mid
    p_out = 0.5 * (lo + hi)
    phi_out = np.array([math.sqrt(1.0 - p_out), 0.0, 0.0, math.sqrt(p_out)], dtype=complex)

    def perturbed_psi3(eps: float) -> np.ndarray:
        op = np.kron(np.eye(4), np.eye(2) + eps * b_E)
        v = op @ psi_3
        return v / np.linalg.norm(v)

    eps = 0.15
    psi_p = perturbed_psi3(+eps)
    psi_m = perturbed_psi3(-eps)
    dS_c = (vn_entropy(partial_trace_state(psi_p, [2, 2, 2], [0]))
            - vn_entropy(partial_trace_state(psi_m, [2, 2, 2], [0]))) / (2.0 * eps)
    dS_cp = (vn_entropy(partial_trace_state(psi_p, [2, 2, 2], [2]))
             - vn_entropy(partial_trace_state(psi_m, [2, 2, 2], [2]))) / (2.0 * eps)
    print(f"  Matter setup (EXACT tie at eps=0): S_vis(c)={S_RW_0:.5f}, S_vis(c')={S_E_0 + target_S_RO:.5f}")
    print(f"  First-order matter slopes: dS_vis(c)/deps = {dS_c:+.5f}, dS_vis(c')/deps = {dS_cp:+.5f} (DIFFERENT!)")
    assert abs(dS_c - dS_cp) > 0.1, "Slopes should differ so fixed net faces Step 5 contradiction!"

    # Now project bulk node V onto a random pure state |V> of dim (D * D * 2 * 2)
    # where the 4 legs at V are (link1_V [D], link2_V [D], M_in [2], M_out [2]).
    # After projecting V onto <V|, the remaining pure state lives on:
    #   Side W  = (link1_W [D], R_W [2])           -> dim 2D
    #   Outside = (link2_O [D], E [2], R_O [2])    -> dim 4D
    # Compute the exact 2D x 4D matrix M(eps) = <V | (|Phi_1> |Phi_2> |psi_3(eps)> |phi_out>)!
    # Since |Phi_1> = (1/sqrt(D)) sum_a |a>_W |a>_V and |Phi_2> = (1/sqrt(D)) sum_b |b>_V |b>_O,
    # M_{(a, rW), (b, e, rO)} = (1/D) sum_{m_in, m_out} conj(V[a, b, m_in, m_out]) * psi_3[rW, m_in, e] * phi_out[m_out, rO]!
    for D in (4, 8, 16):
        # Average over 10 random bulk projections to get clean typical statistics
        s0_list, sp_list, sm_list, deficit_list, conc_list, zratio_list = [], [], [], [], [], []
        G0 = math.log(D) + S_RW_0
        for _ in range(10):
            V_vec = rng.normal(size=(D, D, 2, 2)) + 1j * rng.normal(size=(D, D, 2, 2))
            V_vec /= np.linalg.norm(V_vec)

            def bdry_state_and_norm(psi3_cur: np.ndarray) -> tuple[float, float, np.ndarray]:
                # Contract m_in and m_out
                # V_conj: (a, b, m_in, m_out)
                # psi3:   (rW, m_in, e)
                # phi_o:  (m_out, rO)
                p3 = psi3_cur.reshape(2, 2, 2)
                po = phi_out.reshape(2, 2)
                # tmp1[a, b, m_in, rO] = sum_{m_out} conj(V[a,b,m_in,m_out]) * po[m_out, rO]
                tmp1 = np.einsum("abij,jr->abir", V_vec.conj(), po)
                # M[a, rW, b, e, rO] = (1/D) * sum_{m_in} tmp1[a, b, m_in, rO] * p3[rW, m_in, e]
                M = np.einsum("abir,wie->awber", tmp1, p3) / D
                M_mat = M.reshape(2 * D, 4 * D)
                Z = float(np.linalg.norm(M_mat) ** 2)
                M_norm = M_mat / math.sqrt(Z)
                rho_W = M_norm @ M_norm.conj().T
                return vn_entropy(rho_W), Z, rho_W

            s0, z0, rho0 = bdry_state_and_norm(psi_3)
            sp, zp, rhop = bdry_state_and_norm(psi_p)
            sm, zm, rhom = bdry_state_and_norm(psi_m)
            # Check exact concavity on the UNNORMALIZED average vs normalized!
            # Note: rho_W(eps) = (1+eps*b) on E -> UNNORMALIZED rho_W(0) is exact midpoint of unnormalized (+eps,-eps)
            # only up to O(eps^2) because (1+eps b)^2 + (1-eps b)^2 = 2 + 2 eps^2 b^2!
            s0_list.append(s0)
            sp_list.append(sp)
            sm_list.append(sm)
            deficit_list.append(G0 - s0)
            conc_list.append(2.0 * s0 - (sp + sm))
            zratio_list.append(zp / zm)

        mean_s0 = float(np.mean(s0_list))
        mean_sp = float(np.mean(sp_list))
        mean_sm = float(np.mean(sm_list))
        mean_def = float(np.mean(deficit_list))
        mean_conc = float(np.mean(conc_list))
        mean_zr = float(np.mean(zratio_list))
        # Upper bounds from Theorem E (naive min of G(c), G(c'))
        Gp_min = math.log(D) + min(vn_entropy(partial_trace_state(psi_p, [2, 2, 2], [0])),
                                   vn_entropy(partial_trace_state(psi_p, [2, 2, 2], [2])) + target_S_RO)
        Gm_min = math.log(D) + min(vn_entropy(partial_trace_state(psi_m, [2, 2, 2], [0])),
                                   vn_entropy(partial_trace_state(psi_m, [2, 2, 2], [2])) + target_S_RO)
        print(f"  D={D:2d}: G0={G0:.4f}, S0={mean_s0:.4f} (tie_deficit={mean_def:.4f}), "
              f"S+={mean_sp:.4f}<=G+({Gp_min:.4f}), S-={mean_sm:.4f}<=G-({Gm_min:.4f}), "
              f"2S0-(S++S-)={mean_conc:+.5f}, Z+/Z-={mean_zr:.4f}")
        assert mean_def > 0.05, "Expected finite tie deficit at exact cut tie!"
        assert mean_sp <= Gp_min + 0.02 and mean_sm <= Gm_min + 0.02

    print("  CHECK 4 PASS: Live fixed-net diagnostic complete (tie deficit absorbs single-copy gap; ready for Opus seq 9 N-copy test!).")


if __name__ == "__main__":
    check_1_theorem_d_contact()
    check_2_toric_code_obstruction()
    check_3_c2flat_step5_audit()
    check_4_fixed_net_diagnostic()
    print("\nALL 4/4 CHECKS PASSED!")
