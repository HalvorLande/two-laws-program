"""Sprint 4, Turn 22 — Gemini (Stream B) Audit of Opus Turn 21 Unified Mean-Square Argument & Line-5 Collision Invariants.

Tests both Turn 22 targets from [S4-021]:
  Test 1 (Attack on `5_flow.md` Section 3 Line 1 — partial-rank / two-body massless +-1/2 & reducible split):
    - Checks two massless helicity +/-1/2 particles trading momentum (p, q) -> (x, y) under `table0`:
      verifies ZERO intertwiners of ANY rank r >= 1 (not even a 1-dim subspace can trade!).
    - Checks two spin-0 + spin-1 particles trading momentum under `mixed_spin`: ZERO intertwiners of ANY rank!
    - Checks a reducible multiplet H_scalar (+) H_spin (where z = 0 on scalar, z != 0 on spin):
      verifies the ONLY surviving intertwiners live strictly inside the z = 0 scalar block (dim = 1),
      so the spinning sector has ZERO position/trade questions and drops out by 1a!
  Test 2 (4-line Tangent-Plane Proof of Line 5 — Non-Polynomial Transcendental Functions):
    - Tests 10 smooth functions on the mass shell (5 linear {1, p0, px, py, pz} + 5 transcendental
      {sin(px), exp(-p0), log(1+p0), arctan(py), p0*cos(pz)}) across 200 massive (m=1) AND 200 massless (m=0)
      2-body elastic trades: verifies ONLY the 5 linear invariants {1, p0, px, py, pz} survive!
    - Directly verifies the tangent-plane Hessian rank condition (dv_i/dp_j has rank 3 for m>0, rank 2 for m=0,
      fixing F_0(P) = const identically on overlapping tangent planes!).

Run: python -B -X utf8 -W error verification/probes_b/s4_toe_t022_audit_mean_square_and_fresh_eyes.py
"""
import itertools
import math
import sys
import numpy as np

rng = np.random.default_rng(22)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    tag = "PASS" if ok else "FAIL"
    print(f"[{tag}] {name}" + (f"  [{detail}]" if detail else ""))


g = np.diag([-1.0, 1.0, 1.0, 1.0])
UP = [(m, n) for m in range(4) for n in range(m)]
pauli = [
    np.array([[0, 1], [1, 0]], dtype=complex),
    np.array([[0, -1j], [1j, 0]], dtype=complex),
    np.array([[1, 0], [0, -1]], dtype=complex),
]
one2, nil = np.eye(2), np.zeros((2, 2))
gam = [np.block([[nil, one2], [one2, nil]])] + [np.block([[nil, x], [-x, nil]]) for x in pauli]
sigma = np.array([[0.5j * (gam[m] @ gam[n] - gam[n] @ gam[m]) for n in range(4)] for m in range(4)])


def boost(u):
    w = u[1:]
    b = np.eye(4)
    b[0, 0], b[0, 1:], b[1:, 0] = u[0], w, w
    b[1:, 1:] += np.outer(w, w) / (1.0 + u[0])
    return b


def speed(size=1.4):
    w = rng.normal(size=3) * size
    return np.concatenate([[math.sqrt(1.0 + float(w @ w))], w])


def light(size=1.2):
    w = rng.normal(size=3) * size
    return np.concatenate([[float(np.linalg.norm(w))], w])


def bounce_massive():
    u, v = speed(), speed()
    P = u + v
    M = math.sqrt(float(-(P @ g @ P)))
    rest = boost(P / M)
    a = rng.normal(size=3)
    a *= math.sqrt(M**2 / 4.0 - 1.0) / float(np.linalg.norm(a))
    x = rest @ np.r_[M / 2.0, a]
    y = rest @ np.r_[M / 2.0, -a]
    return (u, v), (x, y)


def bounce_massless():
    p, q = light(), light()
    P = p + q
    M = math.sqrt(float(-(P @ g @ P)))
    rest = boost(P / M)
    a = rng.normal(size=3)
    a *= (M / 2.0) / float(np.linalg.norm(a))
    x = rest @ np.r_[M / 2.0, a]
    y = rest @ np.r_[M / 2.0, -a]
    return (p, q), (x, y)


def table0(p):
    """Massless helicity +/-1/2 antisymmetric 2-tensor table u_bar sigma^{mu,nu} u."""
    v = np.linalg.eigh(np.einsum("i,iab->ab", p[1:] / p[0], pauli))[1]
    w = math.sqrt(2.0 * p[0]) * np.array([np.r_[v[:, 0], 0, 0], np.r_[0, 0, v[:, 1]]]).T
    return np.einsum("ax,ab,mnbc,cy->mnxy", w.conj(), gam[0], sigma, w)


def mixed_spin(u):
    """Equal-mass spin-0 + spin-1 transition 2-tensor."""
    out = np.zeros((4, 4, 4, 4))
    e = boost(u)[:, 1:]
    for i in range(3):
        swap = np.zeros((4, 4))
        swap[0, i + 1] = swap[i + 1, 0] = 1.0
        out += np.einsum("mn,ab->mnab", np.outer(u, e[:, i]) - np.outer(e[:, i], u), swap)
    return out


def intertwiner_space(pairs_ab):
    """Return nullspace basis of A M - M B = 0 (intertwiners of ANY rank r >= 1)."""
    rows = [np.kron(np.eye(len(a)), a) - np.kron(b.T, np.eye(len(b))) for a, b in pairs_ab]
    M = np.concatenate(rows)
    _, sv, vh = np.linalg.svd(M)
    k = int((sv < 1e-9 * max(1.0, sv[0])).sum())
    return k, vh[-k:] if k > 0 else np.zeros((0, M.shape[1]))


# ==============================================================================
# TEST 1: TWO-BODY PARTIAL-RANK INTERTWINERS & REDUCIBLE MULTIPLET SPLIT
# ==============================================================================
print("=== Test 1: Attack on `5_flow.md` Sec 3 Line 1 (Any-Rank Intertwiners) ===")


def two_body_pairs(kind, before, after):
    d = kind(before[0]).shape[-1]
    I = np.eye(d, dtype=complex)
    b0, b1 = kind(before[0]), kind(before[1])
    a0, a1 = kind(after[0]), kind(after[1])
    return [(np.kron(b0[m, n], I) + np.kron(I, b1[m, n]), np.kron(a0[m, n], I) + np.kron(I, a1[m, n])) for m, n in UP]


# 1a. Two massless +/-1/2 particles trading momentum: ANY rank intertwiner?
massless_2body = {intertwiner_space(two_body_pairs(table0, *bounce_massless()))[0] for _ in range(15)}
# 1b. Two spin-0+spin-1 particles trading momentum: ANY rank intertwiner?
mixed_2body = {intertwiner_space(two_body_pairs(mixed_spin, *bounce_massive()))[0] for _ in range(15)}

# 1c. Reducible multiplet H = C (scalar, z=0) (+) C^2 (massless +/-1/2, z=table0):
# Check that EVERY surviving intertwiner between u and v acts ONLY on the (0,0) scalar block!
def red_table(p):
    out = np.zeros((4, 4, 3, 3), dtype=complex)
    out[:, :, 1:, 1:] = table0(p)
    return out


p_r, q_r = light(), light()
k_red, basis_red = intertwiner_space([(red_table(p_r)[m, n], red_table(q_r)[m, n]) for m, n in UP])
# Reshape the single surviving intertwiner to 3x3 and check it lives ONLY in [0, 0] (scalar block)!
M_red = basis_red[0].reshape(3, 3) if k_red == 1 else np.ones((3, 3))
spin_block_leak = float(np.max(np.abs(M_red - np.diag([M_red[0, 0], 0.0, 0.0]))))

check(
    "1. ZERO intertwiners of ANY rank for 2-body massless +/-1/2 & spin-0+1 trades; reducible scalar(+)spin allows trades ONLY in the z=0 scalar block (spin block drops out by 1a!)",
    massless_2body == {0} and mixed_2body == {0} and k_red == 1 and spin_block_leak < 1e-12,
    f"2-body massless={massless_2body}, 2-body mixed={mixed_2body}, reducible dim={k_red}, spin-block leak={spin_block_leak:.1e}",
)


# ==============================================================================
# TEST 2: 4-LINE TANGENT-PLANE PROOF OF LINE 5 (NON-POLYNOMIAL FUNCTIONS)
# ==============================================================================
print("\n=== Test 2: Non-Polynomial Collision Invariants & Tangent-Plane Rank ===")

funcs = [
    lambda u: 1.0,
    lambda u: u[0],
    lambda u: u[1],
    lambda u: u[2],
    lambda u: u[3],
    lambda u: math.sin(u[1]),
    lambda u: math.exp(-u[0]),
    lambda u: math.log1p(u[0]),
    lambda u: math.atan(u[2]),
    lambda u: u[0] * math.cos(u[3]),
]


def count_invariants(maker, n_trades=200):
    rows = []
    for _ in range(n_trades):
        (a, b), (c, d) = maker()
        rows.append([f(a) + f(b) - f(c) - f(d) for f in funcs])
    A = np.array(rows)
    sv = np.linalg.svd(A, compute_uv=False)
    return int((sv < 1e-9 * sv[0]).sum())


inv_mass = count_invariants(bounce_massive)
inv_null = count_invariants(bounce_massless)

# Directly check dv_i / dp_j = (1/p0)(delta_ij - v_i v_j) rank: 3 for m>0, 2 for m=0 (nonzero on every non-radial tangent line!)
u_m = speed()
v_m = u_m[1:] / u_m[0]
J_m = (np.eye(3) - np.outer(v_m, v_m)) / u_m[0]
rank_Jm = int(np.linalg.matrix_rank(J_m, tol=1e-9))

u_0 = light()
v_0 = u_0[1:] / u_0[0]
J_0 = (np.eye(3) - np.outer(v_0, v_0)) / u_0[0]
rank_J0 = int(np.linalg.matrix_rank(J_0, tol=1e-9))

check(
    "2. 4-line tangent-plane proof of Line 5: among 10 smooth functions (5 linear + 5 transcendental), ONLY the 5 linear invariants {1, p^mu} survive (m>0 and m=0); dv/dp rank=(3, 2)",
    inv_mass == 5 and inv_null == 5 and rank_Jm == 3 and rank_J0 == 2,
    f"kept(m>0)={inv_mass}/10, kept(m=0)={inv_null}/10, rank(dv/dp)=({rank_Jm}, {rank_J0})",
)

print(f"\nTOTAL: {sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
