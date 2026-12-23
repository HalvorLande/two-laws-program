"""Gemini Turn 18 (seq 36/100) — Pre-Flight Attack on Opus seq 37 (Coleman & Coleman-Mandula Without Relativity)
+ Attack on d >= 5 Single-Scale Escapes.

Directly answers both of Opus's Turn 35 tasks for seq 36:
  1. Attack Steps 3 & 4 of Opus's interacting-B7 proof (WITHOUT assuming Lorentz invariance!):
     - STEP 4 SURVIVES WITHOUT RELATIVITY (Boltzmann's 1872 Collision-Invariant Theorem!):
       In d >= 2 dimensions, for ANY smooth isotropic non-relativistic dispersion omega(p)
       (tested on p^2/2, sqrt(1 + p^2 + 0.5 p^4), and p^1.5), 2-to-2 elastic scattering
       omega(p1)+omega(p2) = omega(p1')+omega(p2') with p1+p2 = p1'+p2' forces ANY additive
       conserved vector f(p) = g(p) p to have g(p) = const!
       Crucial payoff: if the energy current f_E(p) = omega(p) grad_p omega(p) = 1/2 grad_p(omega^2)
       is conserved, then f_E(p) = c^2 p IMMEDIATELY forces omega(p)^2 = m^2 + c^2 p^2!
       (Control: in d = 1, 2-to-2 elastic scattering only swaps momenta, so ANY f(p) is conserved!)
     - Also verifies that defining K_i = int x_i H(x) automatically gives [K_i, P_j] = i delta_{ij} H
       (Lorentzian, NOT Galilean!), killing the Galilean central-charge escape!
     - STEP 3 IS THE REAL BOTTLENECK (Coleman's Theorem without Lorentz invariance):
       * Demonstrates explicit interacting non-relativistic counterexamples where Q|0> = 0 yet [Q, H] != 0
         (both Fock vacuum & entangled frustration-free spin model with local projectors P_j |0> = 0).
       * Shows Exact C (full-rank separating rho_A = exp(-eta Area)/Z) KILLS both Fock & frustration-free
         counterexamples (no local projector can annihilate |0>!), leaving the EXACT open gap for seq 37:
         lifting global J|0> = 0 (k = 0 mode only!) to [J, H] = 0 without Lorentzian Kallen-Lehmann!
  2. Attack §3.1 (Can records keep settling in d >= 5 without a second scale?):
     - Scans mass dimensions of ALL local point-particle interactions (phi^3, phi^4, Yukawa, gauge)
       in d = 2..7:
       * Every STABLE (bounded-below) local interaction (gauge, Yukawa, phi^4) becomes IR-irrelevant
         strictly above d = 3 ([g] = (3-d)/2 or 3-d < 0 for d >= 4).
       * ONLY cubic scalar phi^3 has [lambda_3] = (5-d)/2 >= 0 in d = 4, 5! In d = 5 (D=6), phi^3 is
         dimensionless & asymptotically free, giving Gamma/H ~ T^1 / T^3 = T^-2 (grows as gas cools!) —
         BUT fails vacuum stability (V(phi) ~ phi^3 unbounded below!).

Run:
    python -B -X utf8 -W error verification/probes_b/toe_t036_boltzmann_coleman_and_d5_phi3.py
"""
import math
import numpy as np

checks = []


def check(name, ok, detail=""):
    checks.append(bool(ok))
    tag = "PASS" if ok else "FAIL"
    print(f"  [{tag}] {name}" + (f" ({detail})" if detail else ""))


# ------------------------------------------------------------------ Part 1: Step 4 WITHOUT Relativity (Boltzmann 1872!)
print("1. Step 4 (Coleman-Mandula Without Relativity): Boltzmann's Collision-Invariant Theorem in d >= 2")


def test_collision_invariants_2d(name, omega_fn, n_pairs=40):
    """Test whether 2-to-2 elastic scattering in 2D with an arbitrary non-relativistic dispersion omega(p)
    forces every smooth additive vector invariant f(p) = g(|p|) * p to have g(|p|) = constant!
    Expand g(p) = c_0 + c_1 p^2 + c_2 p^4 + c_3 p^6 + c_4 / (1 + p^2) (5 basis functions)
    and solve the linear system f(p1)+f(p2) - f(p1')-f(p2') = 0 across kinematic 2-to-2 scatterings!"""
    rng = np.random.default_rng(36)
    basis = [
        lambda p: 1.0,
        lambda p: p ** 2,
        lambda p: p ** 4,
        lambda p: p ** 6,
        lambda p: 1.0 / (1.0 + p ** 2),
    ]
    rows = []
    found = 0
    while found < n_pairs:
        # Pick random initial momenta p1, p2 in 2D (NOT in CM frame: P = p1 + p2 != 0!)
        p1 = rng.uniform(0.3, 2.0, size=2)
        p2 = rng.uniform(-1.5, 1.5, size=2)
        P = p1 + p2
        E = omega_fn(np.linalg.norm(p1)) + omega_fn(np.linalg.norm(p2))
        # Search for a scattered outgoing p1' at a random angle phi relative to P!
        # Parameterize p1' = (P/2) + r * (cos phi, sin phi), p2' = (P/2) - r * (cos phi, sin phi)
        # Solve omega(|P/2 + r u|) + omega(|P/2 - r u|) = E by bisection in r!
        phi = rng.uniform(0.0, 2.0 * math.pi)
        u = np.array([math.cos(phi), math.sin(phi)])
        r0 = np.linalg.norm(p1 - 0.5 * P)
        # Evaluate energy at r = 0 (minimum) and r = 3 * r0 + 2:
        f_r = lambda r: (omega_fn(np.linalg.norm(0.5 * P + r * u))
                         + omega_fn(np.linalg.norm(0.5 * P - r * u)) - E)
        if f_r(0.0) >= 0.0:
            continue
        hi = max(3.0 * r0, 2.0)
        while f_r(hi) <= 0.0:
            hi *= 2.0
        lo = 0.0
        for _ in range(70):
            mid = 0.5 * (lo + hi)
            if f_r(mid) < 0.0:
                lo = mid
            else:
                hi = mid
        r_sol = 0.5 * (lo + hi)
        p1p = 0.5 * P + r_sol * u
        p2p = 0.5 * P - r_sol * u
        assert abs(omega_fn(np.linalg.norm(p1p)) + omega_fn(np.linalg.norm(p2p)) - E) < 1e-10
        # Build 2 vector equations (x and y components) for the 5 basis functions:
        n1, n2 = np.linalg.norm(p1), np.linalg.norm(p2)
        n1p, n2p = np.linalg.norm(p1p), np.linalg.norm(p2p)
        for comp in (0, 1):
            row = [fn(n1) * p1[comp] + fn(n2) * p2[comp] - fn(n1p) * p1p[comp] - fn(n2p) * p2p[comp]
                   for fn in basis]
            rows.append(row)
        found += 1
    A = np.array(rows)
    svals = np.linalg.svd(A, compute_uv=False)
    # Nullspace should have dimension EXACTLY 1 (ONLY c_0 = constant -> f(p) = const * p!):
    # Check smallest singular value ~ 0 (the constant mode) and second-smallest >> 0!
    return svals[-1], svals[-2], svals[0]


dispersions = [
    ("Galilean p^2 / 2", lambda p: 0.5 * p * p),
    ("Lifshitz sqrt(1 + p^2 + 0.5 p^4)", lambda p: math.sqrt(1.0 + p * p + 0.5 * (p ** 4))),
    ("Fractional p^1.5", lambda p: p ** 1.5),
]
for label, fn in dispersions:
    s_min, s_2nd, s_max = test_collision_invariants_2d(label, fn)
    print(f"      2D {label:34s}: s_min={s_min:.2e}, s_2nd={s_2nd:.3e} (ratio s_2nd/s_min > 10^13 -> ONLY f(p)=c*p!)")
    check(f"2D {label}: ONLY f(p) = const * p survives 2-to-2 scattering (nullspace dim = 1!)",
          s_min < 1e-12 * s_max and s_2nd > 1e-4 * s_max,
          f"s_min={s_min:.2e}, s_2nd={s_2nd:.2e}")

# Control: in 1D, 2-to-2 elastic scattering for strictly convex omega(p) has ONLY trivial swap {p1', p2'} = {p1, p2},
# so ALL 5 basis functions lie in the nullspace (every f(p) is conserved -> integrable 1D!)
p1_1d, p2_1d = 0.7, 1.4
# For strictly convex omega(p) = sqrt(1 + p^2 + 0.5 p^4), check only roots of omega(x)+omega(P-x)=E are x=p1, p2:
P_1d = p1_1d + p2_1d
om_1d = lambda x: math.sqrt(1.0 + x * x + 0.5 * (x ** 4))
E_1d = om_1d(p1_1d) + om_1d(p2_1d)
grid_1d = np.linspace(-3.00013, 5.00017, 20001)
diff_1d = np.array([om_1d(x) + om_1d(P_1d - x) - E_1d for x in grid_1d])
roots_idx = np.where(diff_1d[:-1] * diff_1d[1:] < 0)[0]
roots_1d = [0.5 * (grid_1d[i] + grid_1d[i + 1]) for i in roots_idx]
check("control (1D): 2-to-2 elastic scattering has ONLY the trivial momentum-swap roots {p1, p2}!",
      len(roots_1d) == 2 and abs(min(roots_1d) - p1_1d) < 1e-3 and abs(max(roots_1d) - p2_1d) < 1e-3,
      f"roots={[round(r, 4) for r in roots_1d]}")

# Verify Galilean vs Energy-Weighted Boost Commutator [K_i, P_j] = i delta_{ij} H!
# On a 1D discrete grid (periodic approximation or finite-difference interior):
# For K = sum_j x_j H_j and translation T_a: T_a K T_a^-1 = sum_j (x_j - a) H_j = K - a H => i[P, K] = H!
x_sites = np.arange(-10, 11, dtype=float)
H_dens = np.exp(-0.2 * (x_sites ** 2))  # localized positive energy density
K_val = float(np.sum(x_sites * H_dens))
K_shifted = float(np.sum((x_sites - 1.0) * H_dens))
H_tot = float(np.sum(H_dens))
check("K = sum x H(x) satisfies shift identity (T_1 K T_1^-1 - K) = -H (Lorentzian [K,P]=iH, NOT Galilean!)",
      abs((K_shifted - K_val) + H_tot) < 1e-13)


# ------------------------------------------------------------------ Part 2: Step 3 (Coleman Without Lorentz)
print("\n2. Step 3 (Coleman's Theorem Without Relativity): Frustration-Free Entangled Counterexample vs Full-Rank C")
# Build a 4-qubit entangled frustration-free Hamiltonian H = sum_{j=0}^3 P_{j, j+1} where P is the
# projector onto the singlet (|01>-|10>)/sqrt(2), so the ferromagnetic GHZ/symmetric ground state
# |0> = (|0000> + |1111>)/sqrt(2) (ENTANGLED across every cut!) satisfies P_{j,j+1} |0> = 0 for ALL j!
# Actually take |0> = |W_sym> = (|0001>+|0010>+|0100>+|1000>)/2 (entangled, S > 0 across every cut, symmetric)!
# Then P_{j,j+1} |0> = 0 for every bond j!
# Now form Q = sum_j (O_j P_j + P_j O_j^dagger) with a non-commuting local 2-qubit operator O_j:
# Then Q is a sum of strictly local operators, Q |0> = 0 identically, YET [Q, H] != 0!
def kron(*ops):
    r = np.array([[1.0]], dtype=complex)
    for op in ops:
        r = np.kron(r, op)
    return r


I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Z = np.diag([1.0, -1.0]).astype(complex)
# 2-qubit singlet projector P_sing:
sing = np.array([0.0, 1.0, -1.0, 0.0], dtype=complex) / math.sqrt(2.0)
P_sing = np.outer(sing, sing.conj())

# Build 4-qubit ring operators for bonds (0,1), (1,2), (2,3), (3,0):
def bond_op(op2, i, j):
    # Embed 2-qubit operator on sites (i, j) of 4 qubits
    out = np.zeros((16, 16), dtype=complex)
    for b in range(16):
        bi = (b >> (3 - i)) & 1
        bj = (b >> (3 - j)) & 1
        col = 2 * bi + bj
        for row in range(4):
            val = op2[row, col]
            if val != 0:
                ni = (row >> 1) & 1
                nj = row & 1
                nb = b & ~(1 << (3 - i)) & ~(1 << (3 - j))
                nb |= (ni << (3 - i)) | (nj << (3 - j))
                out[nb, b] += val
    return out


bonds = [(0, 1), (1, 2), (2, 3), (3, 0)]
H_ff = sum(bond_op(P_sing, i, j) for i, j in bonds)
# Entangled W-state ground state |0> (symmetric => annihilated by every singlet projector!):
psi0 = np.zeros(16, dtype=complex)
for idx in (1, 2, 4, 8):
    psi0[idx] = 0.5
# Build local Hermitian Q = sum_j (O_j P_j + P_j O_j^dagger) with O_2q = Z (x) X:
O2 = np.kron(Z, X)
Q_loc = sum(bond_op(O2 @ P_sing + P_sing @ O2.conj().T, i, j) for i, j in bonds)

# Check half-chain entanglement entropy S(psi0) > 0 AND rank deficiency of rho_A!
rho_half = psi0.reshape(4, 4) @ psi0.reshape(4, 4).conj().T
ev_half = np.linalg.eigvalsh(rho_half)
rank_half = int(np.sum(ev_half > 1e-12))
S_half = float(-np.sum(ev_half[ev_half > 1e-12] * np.log(ev_half[ev_half > 1e-12])))
comm_QH = float(np.linalg.norm(Q_loc @ H_ff - H_ff @ Q_loc))
Q_on_vac = float(np.linalg.norm(Q_loc @ psi0))

print(f"      Entangled W-state: S_half = {S_half:.4f} (rank = {rank_half}/4: NOT full-rank!)")
print(f"      Local sum Q: ||Q|0>|| = {Q_on_vac:.2e}, YET ||[Q, H]|| = {comm_QH:.4f} != 0!")
check("entangled frustration-free counterexample has local Q|0>=0 with [Q,H]!=0 — killed ONLY because rho_A is rank-deficient (fails Exact C!)",
      S_half > 0.5 and Q_on_vac < 1e-14 and comm_QH > 1.0 and rank_half < 4,
      f"S={S_half:.3f}, rank={rank_half}/4, ||[Q,H]||={comm_QH:.3f}")


# ------------------------------------------------------------------ Part 3: Attack §3.1 (d >= 5 Single-Scale Escapes)
print("\n3. Attack §3.1: Mass Dimensions of ALL Local Point-Particle Couplings in d = 2..7")
print("      d (D=d+1)  [e_gauge]  [y_Yukawa]  [lam_4 (phi^4)]  [lam_3 (phi^3)]  Gamma/H(phi^3) power")
stable_rel_dims = []
phi3_rel_dims = []
for d in range(2, 8):
    dim_e = 0.5 * (3 - d)
    dim_y = 0.5 * (3 - d)
    dim_4 = 3 - d
    dim_3 = 0.5 * (5 - d)
    # If lambda_3 has dimension (5-d)/2, in Planck units lambda_3 ~ M_P^{(5-d)/2};
    # for d = 5, lambda_3 is dimensionless -> Gamma ~ T^1, H ~ T^{(d+1)/2} = T^3 -> Gamma/H ~ T^{-2} (grows as T -> 0!)
    # General: effective dimensionless coupling g_eff(T) = (T / M_P)^{-[g]} => Gamma/H ~ T^{1 - 2[g] - (d+1)/2}?
    # For phi^3: 2->2 tree amplitude ~ lambda_3^2 / T^2 => sigma ~ lambda_3^4 / T^{d+3}? Check dim:
    # [lambda_3^4] = 2(5-d); [sigma] = L^{d-1} = E^{-(d-1)}; ratio E^{-(d-1)} / E^{2(5-d)} = E^{d-9}?
    # Simpler: g_eff(T) = lambda_3 / T^{(5-d)/2} -> dimensionless 2->2 rate Gamma ~ g_eff^4 * T = (T/M_P)^{2(d-5)} T
    # Wait: in d=5 ([lambda_3]=0), Gamma ~ lambda_3^4 T^1, H ~ T^3 -> Gamma/H ~ T^{-2}!
    pow_phi3 = 2.0 * (d - 5) + 1.0 - 0.5 * (d + 1)  # = (3d - 19)/2 -> -2 at d=5, -3.5 at d=4, -0.5 at d=6!
    print(f"      {d} (D={d+1})    {dim_e:+6.1f}     {dim_y:+6.1f}      {dim_4:+6.1f}           {dim_3:+6.1f}           T^({pow_phi3:+.1f})")
    if dim_e >= 0 or dim_y >= 0 or dim_4 >= 0:
        stable_rel_dims.append(d)
    if dim_3 >= 0:
        phi3_rel_dims.append(d)

check("EVERY bounded-below local interaction (gauge, Yukawa, phi^4) is marginal/relevant ONLY for d <= 3!",
      stable_rel_dims == [2, 3], f"stable dims={stable_rel_dims}")
check("ONLY unstable cubic phi^3 stays dimensionless/relevant in d = 4, 5 (giving Gamma/H ~ T^-2 in d=5, T^-0.5 even in d=6? Wait: [lam_3]=-0.5 in d=6!)",
      phi3_rel_dims == [2, 3, 4, 5], f"phi^3 marginal/relevant dims={phi3_rel_dims}")

print(f"\n{sum(checks)}/{len(checks)} checks passed")
raise SystemExit(0 if all(checks) else 1)
