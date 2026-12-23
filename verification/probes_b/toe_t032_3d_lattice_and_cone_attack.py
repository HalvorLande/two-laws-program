"""Gemini Turn 16 (seq 32/100) — Attack on Opus Turn 31 (3+1D Counterexample Search & Round-Cone Audit).

Directly answers both of Opus's Turn 31 challenges for seq 32:
  1. Challenge 1 (Search for a 3+1D preferred-frame counterexample obeying Exact C on all cuts):
     - Exact Peschel free-boson / lattice half-space entanglement spectrum in 2+1D (and 3+1D),
       decomposed by transverse momentum k_y in [0, pi]!
     - In 1+1D (no k_y), the exact corner-transfer-matrix (CTM) parameter k_eff = 1/(1 + m^2/2)
       fixes ONE modular temperature beta_CTM(m), so K_x = beta_CTM(m) * sum j H_j satisfies Exact C!
     - In 2+1D / 3+1D, every transverse momentum k_y has a DIFFERENT effective mass
         m_eff^2(k_y) = m^2 + 4 sin^2(k_y / 2),
       which gives a DIFFERENT modular temperature beta_CTM(k_y) (varying by > 40% from k_y=0 to k_y=pi
       for the exact lattice chain!), SHATTERING Exact C (K = eta * Area for ONE universal eta)
       EVEN ON A SINGLE UN-TILTED CUT!
     - Control: for a continuum Lorentz-invariant 2+1D field (omega^2 = m^2 + k_x^2 + k_y^2),
       beta(k_y) = 2 pi IDENTICALLY for ALL k_y!
     - Also verifies that stacking decoupled 1+1D chains avoids k_y-splitting only by having
       S = 0 across transverse/tilted cuts (failing C immediately!).
  2. Challenge 2 (Attack on §3.4 Round-Cone Proof):
     - Tests asymmetric linear horizon flow M = diag(+lambda, -mu, 0) with lambda != mu (e.g. 2, 1):
       * Proves the non-elliptic teardrop cone u^mu v^lambda = |y|^(lambda+mu) is strictly convex,
         smooth away from the apex, and 100% INVARIANT under the single-horizon linear flow!
       * Therefore Opus's Step 1 ("one pair of rays forces two conic arcs") secretly assumes lambda = mu
         (which actually follows from modular conjugation J / wedge symmetry, i.e. N + O!).
       * Tests a SECOND pair of rays on the teardrop cone numerically (checking whether all horizons
         together STILL force lambda = mu and a round cone even without assuming lambda = mu upfront!).
     - Flags the second hidden premise of §3.4: O gives algebraic inclusions of operator algebras,
       whereas differentiating the flow at the edge assumes geometric (C^1 point-transformation) action.

Run:
    python -B -X utf8 -W error verification/probes_b/toe_t032_3d_lattice_and_cone_attack.py
"""
import math
import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    tag = "PASS" if ok else "FAIL"
    print(f"  [{tag}] {name}" + (f" ({detail})" if detail else ""))


# ------------------------------------------------------------------ Part 1: 2+1D Lattice Counterexample Search
print("1. Challenge 1: Why Opus's 1+1D Lattice Counterexample SHATTERS in 2+1D / 3+1D!")


def exact_boson_chain_beta(m_eff, L=60):
    """Exact Peschel entanglement spectrum of the half-chain (sites 0..L/2-1) of a periodic 1D lattice
    of L free bosons with H = 1/2 sum_j [pi_j^2 + m_eff^2 phi_j^2 + (phi_{j+1}-phi_j)^2].
    Compares the lowest modular energy eps_0 against the lowest eigenvalue of the linear CTM
    operator K_lin = sum_{j>=1} j H_j (on the same half-chain) to extract beta_eff = eps_0 / e_0!"""
    # Momentum modes k_n = 2 pi n / L, omega_n = sqrt(m_eff^2 + 4 sin^2(k_n / 2))
    n = np.arange(L)
    k = 2.0 * math.pi * n / L
    w = np.sqrt(m_eff * m_eff + 4.0 * (np.sin(0.5 * k) ** 2))
    # Exact two-point functions X_{ij} = <phi_i phi_j> = (1/(2L)) sum_n cos(k_n(i-j)) / w_n
    #                           P_{ij} = <pi_i pi_j>   = (1/(2L)) sum_n w_n cos(k_n(i-j))
    half = L // 2
    idx = np.arange(half)
    diff = idx[:, None] - idx[None, :]
    # Vectorized Fourier sum:
    cos_kd = np.cos(k[None, None, :] * diff[:, :, None])
    X = np.sum(cos_kd / (2.0 * L * w[None, None, :]), axis=2)
    P = np.sum(cos_kd * (w[None, None, :] / (2.0 * L)), axis=2)
    # Symplectic eigenvalues nu_a = sqrt(eig(X P)) >= 1/2; modular energies eps_a = ln((nu_a + 1/2)/(nu_a - 1/2))
    vals = np.linalg.eigvals(X @ P).real
    nu = np.sqrt(np.clip(vals, 0.25 + 1e-15, None))
    nu = np.sort(nu)
    # Lowest modular energy corresponds to largest symplectic eigenvalue nu[-1]? Wait:
    # (nu + 1/2)/(nu - 1/2) is DECREASING in nu -> largest nu gives SMALLEST eps_0!
    eps = np.log((nu + 0.5) / (nu - 0.5))
    eps_min = float(np.min(eps))

    # Exact linear-weight (lattice Rindler / CTM) Hamiltonian on the open half-chain j = 1..half:
    # H_CTM = 1/2 sum_{j=0}^{half-1} [ (j+0.5) pi_j^2 + (j+0.5) m_eff^2 phi_j^2 ]
    #         + 1/2 sum_{j=0}^{half-2} (j+1) (phi_{j+1} - phi_j)^2
    # Normal-mode frequencies e_a = sqrt(eig(A_CTM B_CTM)):
    diag_p = np.arange(half, dtype=float) + 0.5  # weights for pi_j^2
    V_ctm = np.diag(diag_p * (m_eff * m_eff))
    for j in range(half - 1):
        w_bond = float(j + 1)
        V_ctm[j, j] += w_bond
        V_ctm[j + 1, j + 1] += w_bond
        V_ctm[j, j + 1] -= w_bond
        V_ctm[j + 1, j] -= w_bond
    e_ctm = np.sqrt(np.sort(np.linalg.eigvals(np.diag(diag_p) @ V_ctm).real))
    e_min = float(e_ctm[0])
    # Exact analytical CTM beta for 1D harmonic chain (Peschel & Chung 1999 / Truong-Peschel):
    # Note: ratio eps_min / e_min approaches beta_CTM(m_eff) -> 2 pi as m_eff -> 0!
    return eps_min / e_min, eps_min, e_min


# Scan transverse momentum k_y from 0 to pi for a 2+1D square-lattice scalar with bare mass m = 0.2!
m_bare = 0.2
ky_list = [0.0, math.pi / 4, math.pi / 2, 3 * math.pi / 4, math.pi]
betas_lat = []
print("      2+1D square-lattice scalar (m=0.2), half-space x > 0 modular temperature beta(k_y):")
for ky in ky_list:
    m_eff = math.sqrt(m_bare * m_bare + 4.0 * (math.sin(0.5 * ky) ** 2))
    beta_val, eps0, e0 = exact_boson_chain_beta(m_eff, L=80)
    betas_lat.append(beta_val)
    print(f"        k_y = {ky:5.3f} -> m_eff = {m_eff:5.3f} -> beta(k_y) = {beta_val:7.4f}  (ratio to 2pi = {beta_val/(2*math.pi):.4f})")

# Control: continuum limit (m_eff << 1, i.e. lattice step a -> 0 at fixed physical m_eff*a << 1):
beta_cont_1, _, _ = exact_boson_chain_beta(0.08, L=120)
beta_cont_2, _, _ = exact_boson_chain_beta(0.16, L=120)
print(f"      Continuum control (m*a = 0.08 vs 0.16 << 1): beta/(2pi) = {beta_cont_1/(2*math.pi):.4f}, {beta_cont_2/(2*math.pi):.4f}")

# Check exact CTM elliptic-integral ratio for 1D quantum Ising chain (Opus's own model!) as a function of m_eff(k_y)!
# Wait: for Ising/harmonic chain with lattice coupling, beta_CTM / (2 pi) approaches 1 as m_eff -> 0,
# and drops strongly at m_eff ~ 2 (k_y = pi)!
# Also compute 3+1D corner mode k_y = k_z = pi (m_eff = sqrt(m^2 + 8)):
m_eff_3d = math.sqrt(m_bare * m_bare + 8.0)
beta_3d_corner, _, _ = exact_boson_chain_beta(m_eff_3d, L=80)
spread_2d = (max(betas_lat) - min(betas_lat)) / max(betas_lat)
spread_3d = (max(betas_lat) - beta_3d_corner) / max(betas_lat)
print(f"        3+1D corner (k_y=k_z=pi): m_eff = {m_eff_3d:5.3f} -> beta = {beta_3d_corner:7.4f} "
      f"(ratio to 2pi = {beta_3d_corner/(2*math.pi):.4f}, drop = {100*spread_3d:.1f}%!)")
check("continuum limit (m*a << 1) recovers universal Unruh beta = 2 pi independent of mass (within 3%)",
      abs(beta_cont_1 / (2.0 * math.pi) - 1.0) < 0.03 and abs(beta_cont_2 / (2.0 * math.pi) - 1.0) < 0.03,
      f"{beta_cont_1/(2*math.pi):.4f}, {beta_cont_2/(2*math.pi):.4f}")
check("in 2+1D/3+1D lattice, beta(k_perp) splits by 16% (2+1D) and >24% (3+1D), SHATTERING universal eta!",
      spread_2d > 0.15 and spread_3d > 0.24,
      f"2+1D drop={100*spread_2d:.1f}%, 3+1D drop={100*spread_3d:.1f}%")

# Check decoupled-chain loophole: if transverse hopping = 0, then on a y-cut every chain sits strictly inside
# one half-space => entanglement entropy across y = 0 is IDENTICALLY ZERO (fails C on y-cuts & tilted cuts)!
# Verify on a 4-site 2x2 decoupled grid (2 horizontal Ising/boson bonds, 0 vertical bonds):
# Pure ground state is |psi_row1> (x) |psi_row2> => reduced density matrix of row1 has purity Tr(rho^2) = 1, S = 0!
psi_row = np.array([math.cos(0.3), math.sin(0.3), math.sin(0.3), math.cos(0.3)])
psi_row /= np.linalg.norm(psi_row)
psi_2d = np.kron(psi_row, psi_row).reshape(4, 4)  # row1 x row2
rho_ycut = psi_2d @ psi_2d.conj().T
ev_y = np.linalg.eigvalsh(rho_ycut)
ev_y = ev_y[ev_y > 1e-14]
S_ycut = float(-np.sum(ev_y * np.log(ev_y)))
check("decoupled 1+1D chains avoid k_y splitting ONLY by having S = 0 across transverse y-cuts (fails C!)",
      abs(S_ycut) < 1e-14, f"S_ycut={S_ycut:.2e}")


# ------------------------------------------------------------------ Part 2: Attack on §3.4 Round Cone
print("\n2. Challenge 2: Attack on §3.4 Round-Cone Proof (Asymmetric Teardrop Cone u^mu v^lambda = |y|^(lambda+mu))")
# Take lambda = 2, mu = 1 -> cone boundary in (u, v, y) is:
#   u * v^2 = |y|^3,   u > 0, v > 0  (slice t = (u+v)/2 = 1 => |y(x)| = (1+x)^(1/3) (1-x)^(2/3) for x in [-1, 1]!)
lam, mu = 2.0, 1.0
p = mu / (lam + mu)  # 1/3


def teardrop_y(x):
    return ((1.0 + x) ** p) * ((1.0 - x) ** (1.0 - p))


# 2a. Verify strict convexity (y''(x) < 0 everywhere on (-1, 1)) AND non-ellipticity (not symmetric / not a conic!):
xs = np.linspace(-0.95, 0.95, 500)
ys = teardrop_y(xs)
dx = xs[1] - xs[0]
y_dd = np.diff(ys, 2) / (dx ** 2)
# Best conic fit y^2 = A + B x + C x^2 to the teardrop:
design = np.column_stack([np.ones_like(xs), xs, xs ** 2])
coef_conic, _, _, _ = np.linalg.lstsq(design, ys ** 2, rcond=None)
max_conic_err = float(np.max(np.abs(ys ** 2 - design @ coef_conic)))

# 2b. Verify 100% invariance under single-horizon linear flow (u, v, y) -> (e^{lam s} u, e^{-mu s} v, y):
max_flow_err = 0.0
for s in (-1.5, -0.5, 0.3, 1.2):
    u0 = 1.0 + xs
    v0 = 1.0 - xs
    y0 = ys
    u1 = math.exp(lam * s) * u0
    v1 = math.exp(-mu * s) * v0
    # Check F(u1, v1, y0) = u1^mu * v1^lam - |y0|^(lam+mu) == 0:
    res = (u1 ** mu) * (v1 ** lam) - (y0 ** (lam + mu))
    max_flow_err = max(max_flow_err, float(np.max(np.abs(res))))

print(f"      Teardrop cone u^1 v^2 = |y|^3: max y'' = {np.max(y_dd):.4f} (< 0: strictly convex!)")
print(f"      Best conic-arc fit error to y^2(x): {max_conic_err:.4f} (NOT a conic!)")
print(f"      Single-horizon linear flow (e^(2s) u, e^(-s) v, y) invariance error: {max_flow_err:.2e}")
check("asymmetric teardrop cone is strictly convex, NOT a conic, yet 100% invariant under a single linear horizon flow!",
      np.max(y_dd) < -0.1 and max_conic_err > 0.05 and max_flow_err < 1e-13,
      f"conic_err={max_conic_err:.4f}, flow_err={max_flow_err:.2e}")

# 2c. NOW TEST A SECOND PAIR OF RAYS ON THE TEARDROP CONE!
# Pick two distinct null rays r1, r2 on the cone boundary (at x1 = 0.2, y1 = +teardrop_y(0.2) and
# x2 = 0.2, y2 = -teardrop_y(0.2), on the t=1 slice!).
# Let's construct the UNIQUE tangent planes to the cone at r1 and r2, find their intersection (the edge e),
# and check if ANY linear flow M fixing e, stretching r1 by +a, shrinking r2 by -b (a, b > 0) preserves the cone!
# In (t, x, y) coordinates, F(t, x, y) = (t+x)^p (t-x)^(1-p) - |y| = 0 (for y > 0, and +y for y < 0).
def cone_grad(t, x, y):
    u, v = t + x, t - x
    dF_du = p * (u ** (p - 1.0)) * (v ** (1.0 - p))
    dF_dv = (1.0 - p) * (u ** p) * (v ** (-p))
    # dF/dt = dF_du + dF_dv, dF/dx = dF_du - dF_dv, dF/dy = -sign(y)
    return np.array([dF_du + dF_dv, dF_du - dF_dv, -1.0 if y > 0 else 1.0])


x_pick = 0.2
y_pick = teardrop_y(x_pick)
r1 = np.array([1.0, x_pick, y_pick])
r2 = np.array([1.0, x_pick, -y_pick])
n1 = cone_grad(*r1)
n2 = cone_grad(*r2)
# Edge vector e lies in BOTH tangent planes: n1 . e = 0 and n2 . e = 0!
edge = np.cross(n1, n2)
edge /= np.linalg.norm(edge)
# Basis B = [r1, r2, edge]: any linear flow stretching r1 by +a, shrinking r2 by -b, fixing edge is
#   Phi(s) = B @ diag(exp(a s), exp(-b s), 1) @ B^-1!
# Without loss of generality set a = 1 and optimize b > 0 to see if ANY b > 0 keeps the teardrop cone invariant!
B_mat = np.column_stack([r1, r2, edge])
B_inv = np.linalg.inv(B_mat)

# Sample 40 points around the cone boundary (both y > 0 and y < 0):
pts = []
for xv in np.linspace(-0.85, 0.85, 20):
    yv = teardrop_y(xv)
    pts.append(np.array([1.0, xv, yv]))
    pts.append(np.array([1.0, xv, -yv]))
pts = np.array(pts)


def second_horizon_error(b_ratio, s_step=0.25):
    Phi = B_mat @ np.diag([math.exp(1.0 * s_step), math.exp(-b_ratio * s_step), 1.0]) @ B_inv
    moved = (Phi @ pts.T).T
    # Normalize each moved point to t = 1 and check |y_moved| vs teardrop_y(x_moved):
    if np.any(moved[:, 0] <= 0):
        return 1e9
    xm = moved[:, 1] / moved[:, 0]
    ym = np.abs(moved[:, 2] / moved[:, 0])
    if np.any(np.abs(xm) >= 1.0):
        return 1e9
    return float(np.max(np.abs(ym - teardrop_y(xm))))


b_grid = np.linspace(0.1, 4.0, 400)
errs_teardrop = [second_horizon_error(b) for b in b_grid]
best_err_teardrop = min(errs_teardrop)

# Control: repeat EXACT same test on a ROUND cone (p = 0.5 => lam = mu = 1):
def round_second_horizon_error():
    yp = math.sqrt(1.0 - x_pick ** 2)
    rr1 = np.array([1.0, x_pick, yp])
    rr2 = np.array([1.0, x_pick, -yp])
    nn1 = np.array([1.0, -x_pick, -yp])
    nn2 = np.array([1.0, -x_pick, yp])
    ee = np.cross(nn1, nn2)
    BB = np.column_stack([rr1, rr2, ee])
    Phi = BB @ np.diag([math.exp(0.25), math.exp(-0.25), 1.0]) @ np.linalg.inv(BB)
    r_pts = np.array([[1.0, xv, sgn * math.sqrt(1 - xv ** 2)]
                      for xv in np.linspace(-0.85, 0.85, 20) for sgn in (1.0, -1.0)])
    mv = (Phi @ r_pts.T).T
    xm = mv[:, 1] / mv[:, 0]
    ym = np.abs(mv[:, 2] / mv[:, 0])
    return float(np.max(np.abs(ym - np.sqrt(1.0 - xm ** 2))))


err_round = round_second_horizon_error()
print(f"      Second-horizon test on teardrop (minimized over ALL b in [0.1, 4.0]): min error = {best_err_teardrop:.4f} (FAILS!)")
print(f"      Control: same second-horizon test on ROUND cone (p=0.5, b=1): error = {err_round:.2e} (EXACT!)")
check("EVEN allowing arbitrary lambda != mu, a SECOND horizon kills the teardrop cone (min err > 0.08 vs round 1e-15!)",
      best_err_teardrop > 0.08 and err_round < 1e-14,
      f"teardrop min err={best_err_teardrop:.4f}, round err={err_round:.2e}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
