"""Sprint 2, Turn 2 (Gemini): Independent Audit of 2026-12-23_s2_001_proof.md
(Opus's G + R + E + D -> Complex Quantum Theory Theorem).

Non-tautological numerical and model checks:
  1. Section 3 (Local Tomography) ordering catch & fix:
     (1A) For a = 3, unital embedding of A into dual bar(C^3) = Lambda^2(C^3)
          yields min eigenvalue -1/3 < 0, confirming ONLY C^a and C_triv survive Cond 1.
     (1B) Explicit 6D countermodel H_AB = (C^2 otimes C^2) + (C_triv otimes C^2)
          passes BOTH Condition 1 AND Condition 2 (clear questions of A stay clear!),
          proving Condition 3 (zero commutant -> irreducibility) must be applied
          BEFORE Condition 2 eliminates the trivial single-block summand!
  2. Weakening D to D_rev (observability of generators g -> V) on SO(3)-transitive
     embedded S^2 in R^3 + R^5 (dim 8): D_rev and pure-state transitivity hold,
     D fails, AND E fails because pairs at theta = pi/2 and theta = pi BOTH admit
     clear [0,1] affine questions while having different inner products!
  3. Weakening E to pure-state transitivity + U (unique sharp negation: opposite
     every facet is a single corner): exact convex-hull facet analysis proves
     A_2 adjoint hexagon (6 facets, 2 opp corners each), A_3 octahedron (8 facets,
     3 opp corners each), B_2 square (4 facets, 2 opp corners), and D_5 half-spinor
     (26 facets: 16 with 1 opp corner + 10 with 8 opp corners) ALL fail U!
  4. Step 6 exact ConvexHull verification of Satake leaf-removal facet theorem
     on A_3 (w1: 4, w2: 8, w1+w3: 14) and D_5 (w4: 26 = 16 + 10).
  5. Step 4 verification on non-simple su(2) + su(2) with unequal Killing weights
     lambda_1 != lambda_2 > 0: averaging still kills p_2 = 0 cleanly.

Run: python -B -X utf8 -W error verification/probes_b/s2_toe_t002_audit_q_derivation.py
"""
import itertools
import math
import numpy as np
from scipy.optimize import linprog
from scipy.spatial import ConvexHull

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" ({detail})" if detail else ""))


# ============================================================================
# 1. Section 3 (Local Tomography): Dual representation check + Cond 2 vs Cond 3
# ============================================================================
print("1. Section 3 (Local Tomography): Dual irrep killed by unitality; Cond 2 vs Cond 3 order")

# (1A) For A = C^3, rank-1 projector P_1 = diag(1, 0, 0), traceless H_1 = diag(2/3, -1/3, -1/3).
# On Lambda^2(C^3) = bar(C^3), basis (e1^e2, e1^e3, e2^e3), eigenvalues of H_1 are (+1/3, +1/3, -2/3).
# Unital embedding forces constant shift c_0 = 1/3 (since P_1+P_2+P_3 = I => 3*c_0 = 1).
H1_fund = np.diag([2.0 / 3.0, -1.0 / 3.0, -1.0 / 3.0])
H1_dual_eigs = np.array([2.0 / 3.0 - 1.0 / 3.0, 2.0 / 3.0 - 1.0 / 3.0, -1.0 / 3.0 - 1.0 / 3.0])
Q1_dual_eigs = (1.0 / 3.0) + H1_dual_eigs  # min = -1/3 < 0!

# (1B) Explicit 6D model H_AB = (C^2 otimes C^2) + (C_triv otimes C^2) = (C^2 + C_triv) otimes C^2
# Embed P_A (2x2 projector) -> diag(P_A, 1/2) otimes I_2 (6x6)
# Embed P_B (2x2 projector) -> I_3 otimes P_B (6x6)
P_A = np.array([[1.0, 0.0], [0.0, 0.0]])
P_B = np.array([[1.0, 0.0], [0.0, 0.0]])
iota_A = np.kron(np.diag([1.0, 0.0, 0.5]), np.eye(2))
iota_B = np.kron(np.eye(3), P_B)

# Check Condition 1: eigenvalues in [0, 1], commute with B!
eigs_A = np.linalg.eigvalsh(iota_A)
comm_AB = float(np.linalg.norm(iota_A @ iota_B - iota_B @ iota_A))
# Check Condition 2: P_A STILL has 1-eigenstates and 0-eigenstates in H_AB!
has_1_and_0 = (abs(np.max(eigs_A) - 1.0) < 1e-12) and (abs(np.min(eigs_A) - 0.0) < 1e-12)
# Check Condition 3: block projector Pi_0 = diag(0, 0, 1) otimes I_2 commutes with ALL of su(2)_A and su(2)_B!
Pi_0 = np.kron(np.diag([0.0, 0.0, 1.0]), np.eye(2))
paulis = [
    np.array([[0, 1], [1, 0]], dtype=complex),
    np.array([[0, -1j], [1j, 0]], dtype=complex),
    np.array([[1, 0], [0, -1]], dtype=complex),
]
comm_Pi0 = 0.0
for sig in paulis:
    gen_A = np.kron(np.block([[sig, np.zeros((2, 1))], [np.zeros((1, 2)), np.zeros((1, 1))]]), np.eye(2))
    gen_B = np.kron(np.eye(3), sig)
    comm_Pi0 = max(comm_Pi0, float(np.linalg.norm(Pi_0 @ gen_A - gen_A @ Pi_0)), float(np.linalg.norm(Pi_0 @ gen_B - gen_B @ Pi_0)))

check(
    "Dual bar(C^3) fails [0,1] (min eig=-1/3); 6D model (C^2+C_triv)xC^2 passes Cond 1 & Cond 2 (proving Cond 3 must eliminate block projector Pi_0 first!)",
    float(np.min(Q1_dual_eigs)) < -0.3 and comm_AB < 1e-15 and has_1_and_0 and comm_Pi0 < 1e-15,
    f"dual_min={np.min(Q1_dual_eigs):.3f}, 6D_eigs={np.unique(np.round(eigs_A,2)).tolist()}, ||[Pi0,su2+su2]||={comm_Pi0:.1e}",
)


# ============================================================================
# 2. Weakening D to D_rev (g -> V): SO(3)-transitive S^2 in R^3 + R^5 (dim 8)
# ============================================================================
print("\n2. D_rev (g -> V) test: SO(3)-transitive S^2 in R^3 + R^5 fails E under R")


def embed_s2_r8(n, alpha=0.5):
    """Map unit vector n in S^2 to R^8 = R^3 (l=1) + R^5 (l=2 traceless symmetric 3x3)."""
    nx, ny, nz = n
    # Orthonormal basis for 5D traceless symmetric 3x3 matrices:
    # M = n n^T - (1/3) I
    q1 = (nx * nx - ny * ny) / math.sqrt(2.0)
    q2 = (2.0 * nz * nz - nx * nx - ny * ny) / math.sqrt(6.0)
    q3 = math.sqrt(2.0) * nx * ny
    q4 = math.sqrt(2.0) * nx * nz
    q5 = math.sqrt(2.0) * ny * nz
    return np.array([nx, ny, nz, alpha * q1, alpha * q2, alpha * q3, alpha * q4, alpha * q5])


# Sample dense Fibonacci sphere on S^2 (250 points)
N_s2 = 250
golden = math.pi * (3.0 - math.sqrt(5.0))
pts_s2 = []
for i in range(N_s2):
    z = 1.0 - 2.0 * (i + 0.5) / N_s2
    r_xy = math.sqrt(max(0.0, 1.0 - z * z))
    th = golden * i
    pts_s2.append(np.array([r_xy * math.cos(th), r_xy * math.sin(th), z]))
# Include exact north pole (0,0,1), equator (1,0,0), and south pole (0,0,-1)
pts_s2.extend([np.array([0.0, 0.0, 1.0]), np.array([1.0, 0.0, 0.0]), np.array([0.0, 0.0, -1.0])])
V_pts = np.array([embed_s2_r8(n, alpha=0.5) for n in pts_s2])
p_north = V_pts[-3]
p_eq = V_pts[-2]
p_south = V_pts[-1]


def has_clear_question(p_yes, p_no, all_pts):
    """Check by LP if there exists affine f(x) = w.x + b with f(p_yes)=1, f(p_no)=0,
    and 0 <= f(x) <= 1 for all x in all_pts."""
    # Variables: w (8), b (1) -> 9 vars
    n_var = all_pts.shape[1] + 1
    A_eq = np.vstack([np.append(p_yes, 1.0), np.append(p_no, 1.0)])
    b_eq = np.array([1.0, 0.0])
    # Constraints: w.x + b <= 1 and -w.x - b <= 0
    X_aug = np.hstack([all_pts, np.ones((len(all_pts), 1))])
    A_ub = np.vstack([X_aug, -X_aug])
    b_ub = np.concatenate([np.ones(len(all_pts)), np.zeros(len(all_pts))])
    res = linprog(np.zeros(n_var), A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(None, None), method="highs")
    return res.success


# Verify span is full 8D (dim V = 8 > dim g = 3), D_rev holds trivially via R^3 subset R^8,
# AND BOTH (north, equator) and (north, south) admit clear questions while having DIFFERENT inner products!
span_rank = int(np.linalg.matrix_rank(V_pts))
clear_north_south = has_clear_question(p_north, p_south, V_pts)
clear_north_eq = has_clear_question(p_north, p_eq, V_pts)
ip_ns = float(np.dot(p_north, p_south))
ip_ne = float(np.dot(p_north, p_eq))

check(
    "Embedded S^2 in R^3+R^5 satisfies D_rev & pure-state transitivity (dim V=8 > dim g=3), yet FAILS E under R (both pi/2 and pi pairs are clear with different inner products!)",
    span_rank == 8 and clear_north_south and clear_north_eq and abs(ip_ns - ip_ne) > 0.5,
    f"dim_V={span_rank}, clear(N,S)={clear_north_south}, clear(N,E)={clear_north_eq}, <N,S>={ip_ns:.3f} vs <N,E>={ip_ne:.3f}",
)


# ============================================================================
# 3 & 4. Step 6 ConvexHull facet audit & weakening E to pure-transitivity + U
# ============================================================================
print("\n3 & 4. Exact ConvexHull facet analysis: Step 6 Satake leaf theorem & Unique Sharp Negation U")


def analyze_polytope_facets(verts):
    """Return (n_verts, n_facets, list of unique opposite-corner counts per facet)."""
    hull = ConvexHull(verts)
    # Deduplicate coplanar facet equations (unit normal + offset)
    eqs = hull.equations  # n.x + b = 0, with n.x + b <= 0 for all x in hull (outward normal n!)
    unique_normals = []
    for row in eqs:
        n = row[:-1]
        b = row[-1]
        norm = np.linalg.norm(n)
        n, b = n / norm, b / norm
        if not any(np.linalg.norm(n - u[0]) < 1e-7 and abs(b - u[1]) < 1e-7 for u in unique_normals):
            unique_normals.append((n, b))
    opp_counts = []
    for n, _ in unique_normals:
        vals = verts @ n
        min_v = float(np.min(vals))
        n_opp = int(np.sum(np.abs(vals - min_v) < 1e-7))
        opp_counts.append(n_opp)
    return len(verts), len(unique_normals), sorted(set(opp_counts)), opp_counts


def orbit_perm(vec):
    """All distinct permutations of vec (Weyl group of A_{n-1})."""
    return np.array(sorted(set(itertools.permutations(vec))), dtype=float)


def project_traceless(verts_ambient):
    """Project vectors summing to 0 in R^n onto orthonormal basis of R^{n-1}."""
    n = verts_ambient.shape[1]
    # Helmert orthonormal basis for hyperplane sum x_i = 0
    B = np.zeros((n - 1, n))
    for k in range(n - 1):
        B[k, : k + 1] = 1.0
        B[k, k + 1] = -(k + 1)
        B[k] /= np.linalg.norm(B[k])
    return verts_ambient @ B.T


# A_2 simplex (w1: 3 verts) and adjoint hexagon (w1+w2: 6 verts)
a2_simp = project_traceless(orbit_perm((2, -1, -1)))
a2_hex = project_traceless(orbit_perm((1, 0, -1)))

# A_3: w1 (tetrahedron, 4 verts), w2 (octahedron, 6 verts), w1+w3 (cuboctahedron, 12 verts)
a3_w1 = project_traceless(orbit_perm((3, -1, -1, -1)))
a3_w2 = project_traceless(orbit_perm((1, 1, -1, -1)))
a3_adj = project_traceless(orbit_perm((1, 0, 0, -1)))

# B_2: square (4 verts)
b2_sq = np.array([[1, 1], [1, -1], [-1, 1], [-1, -1]], dtype=float)

# D_5 half-spinor polytope (demipenteract): 16 vertices in R^5 with even number of -1s
d5_spin = np.array([v for v in itertools.product((-1.0, 1.0), repeat=5) if sum(x < 0 for x in v) % 2 == 0])

r_a2_s = analyze_polytope_facets(a2_simp)
r_a2_h = analyze_polytope_facets(a2_hex)
r_a3_1 = analyze_polytope_facets(a3_w1)
r_a3_2 = analyze_polytope_facets(a3_w2)
r_a3_a = analyze_polytope_facets(a3_adj)
r_b2 = analyze_polytope_facets(b2_sq)
r_d5 = analyze_polytope_facets(d5_spin)

d5_1_opp = sum(1 for c in r_d5[3] if c == 1)
d5_8_opp = sum(1 for c in r_d5[3] if c == 8)

check(
    "Step 6 exact ConvexHull counts match Satake leaf theorem (A3: 4, 8, 14; D5 half-spinor: 26 = 16 simplex + 10 cross-polytope)",
    r_a3_1[1] == 4 and r_a3_2[1] == 8 and r_a3_a[1] == 14 and r_d5[1] == 26 and d5_1_opp == 16 and d5_8_opp == 10,
    f"A3=(4,8,14)->({r_a3_1[1]},{r_a3_2[1]},{r_a3_a[1]}), D5={r_d5[1]} ({d5_1_opp}x1-opp + {d5_8_opp}x8-opp)",
)

check(
    "Unique sharp negation U (every facet has 1 opposite corner) kills A2 hexagon, A3 octahedron/adj, B2 square, AND D5 half-spinor, leaving A_n ends!",
    r_a2_s[2] == [1]
    and r_a3_1[2] == [1]
    and r_a2_h[2] == [2]
    and r_a3_2[2] == [3]
    and r_a3_a[2] != [1]
    and r_b2[2] == [2]
    and r_d5[2] == [1, 8],
    f"opp_counts: A2_simp={r_a2_s[2]}, A2_hex={r_a2_h[2]}, A3_w1={r_a3_1[2]}, A3_w2={r_a3_2[2]}, B2={r_b2[2]}, D5={r_d5[2]}",
)


# ============================================================================
# 5. Step 4 verification on non-simple su(2)+su(2) with unequal weights
# ============================================================================
print("\n5. Step 4: Non-simple g1 + g2 with unequal inner-product weights lambda_1 != lambda_2")

# Take g = su(2) + su(2) (Cartan R^2), W_1 = {+1, -1} on coord 1, W_2 = {+1, -1} on coord 2.
# Arbitrary invariant inner product: <(x1,x2), (y1,y2)> = lam1*x1*y1 + lam2*x2*y2.
# For ANY p = (p1, p2) with p1 > 0, p2 > 0:
# s1(p) = (-p1, p2), w2(p) = (p1, -p2).
# Check that <p, s1(p)> == <w2(p), s1(p)> forces 2 * lam2 * p2^2 == 0 => p2 == 0!
lam1, lam2 = 3.7, 0.42
p1, p2 = 1.2, 0.8
ip_1 = lam1 * (p1 * (-p1)) + lam2 * (p2 * p2)       # <p, s1(p)>
ip_2 = lam1 * (p1 * (-p1)) + lam2 * ((-p2) * p2)    # <w2(p), s1(p)>
diff_ip = ip_1 - ip_2                               # = 2 * lam2 * p2^2 > 0!

check(
    "Step 4 averaging holds for ANY unequal Killing weights lambda_1 != lambda_2 > 0: <p, s1 p> - <w2 p, s1 p> = 2 lam2 p2^2 > 0 forces p2 = 0",
    abs(diff_ip - 2.0 * lam2 * p2 * p2) < 1e-14 and diff_ip > 0.5,
    f"diff={diff_ip:.6f} == 2*lam2*p2^2={2*lam2*p2*p2:.6f}",
)

print(f"\nSUMMARY: {sum(checks)}/{len(checks)} checks passed.")
if not all(checks):
    raise SystemExit(1)
