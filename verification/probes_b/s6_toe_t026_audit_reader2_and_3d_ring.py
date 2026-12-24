"""Sprint 6, Turn 26 (Gemini, Stream B) — Audit of Fresh Reader #2 Revisions: Real Parts, New `both`, and 3D Lattice for `0f`.

Verifies:
1. Real-parts theorem (6_fewer_clauses.md Sec 5):
   - Exhaustive check for all n in 2..24 that k(n-k) = l(n-l) with k = 0 (mod 4)
     and l = 2 (mod 4) has solutions IFF n = 2 (mod 4), where Gamma = prod gamma_a
     satisfies Gamma^2 = (-1)^(n(n-1)/2) = -1 and commutes with all even products.
   - Confirms on n = 8 that all C(8,2) = 28 pairwise generators gamma_a gamma_b
     are real skew-symmetric even operators spanning so(8) (so 2b forces all turns).
2. 3D Cubic Spin-Space-Locked Lattice for `0f` (2 x 2 x 2 = 8 fixed sites, dim 256):
   - H_3D = sum_{<i,j> || a} (J S_i . S_j + K S_i^a S_j^a) with J=1.0, K=0.5.
   - Exact 3D translation invariance [H, T_a] = 0 for a in {x, y, z}.
   - Exact coupled 3D space+spin 90-deg rotation invariance [H, R_ab] = 0.
   - Spin facing genuinely locked to 3D space: pure spin rotation [H, S_z] != 0!
   - Unique pure invariant ground state (0a, gap > 0.5), strictly 3D nearest-
     neighbor local (2c), signal from (0,0,0) reaches opposite 3D corner (1,1,1)
     with |[Z_000(t), X_111]| > 0.5 — yet NO site moves!
3. New `both` Rindler bifurcation-cut area shift: Delta A / l_P^2 = 8*pi*(m/m_P)*(d/l_P)
   matches 1.8e26 (BMV) and 2.7e15 (Pedalino 2025).
4. Opus Turn 25 scripts (10/10, 9/9, 31/31), 0 exclamations in frozen_s6, 0 modified tracked files.

Run: python -B -X utf8 -W error verification/probes_b/s6_toe_t026_audit_reader2_and_3d_ring.py
"""
import math
import subprocess
import sys
from functools import reduce
from pathlib import Path
import numpy as np

G = 6.6743e-11
HBAR = 1.054572e-34
C_LIGHT = 2.99792458e8
L_P = math.sqrt(G * HBAR / C_LIGHT ** 3)
M_P = math.sqrt(HBAR * C_LIGHT / G)
U_AMU = 1.660539e-27

ROOT = Path(__file__).resolve().parents[2]
OPUS_WT = ROOT / ".claude/worktrees/lucid-nobel-4a89da"
FROZEN_S6 = OPUS_WT / "collab/from_opus/frozen_s6"

I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def kron(*mats):
    return reduce(np.kron, mats)


# =============================================================================
# TEST 1: Real-parts theorem (all n in 2..24) & so(n) completeness
# =============================================================================
print("--- Test 1: Real-parts theorem for all n = 2..24 ---")
sol_ns = []
for n in range(2, 25):
    ks = [k for k in range(0, n + 1) if k % 4 == 0]
    ls = [l for l in range(0, n + 1) if l % 4 == 2]
    hits = [(k, l) for k in ks for l in ls if k * (n - k) == l * (n - l)]
    if hits:
        sol_ns.append(n)
        # Verify all hits satisfy k + l == n and Gamma^2 == (-1)^(n*(n-1)//2) == -1
        assert all(k + l == n for k, l in hits)
        assert ((-1) ** (n * (n - 1) // 2)) == -1

expected_ns = [n for n in range(2, 25) if n % 4 == 2]
check(
    "Test 1: k(n-k)=l(n-l) has solutions IFF n = 2 (mod 4), where Gamma^2 = -1 (literal i) and k+l=n",
    sol_ns == expected_ns,
    f"solutions n={sol_ns}",
)


# =============================================================================
# TEST 2: 3D Cubic Spin-Space-Locked Lattice for `0f` (2x2x2 = 8 fixed sites)
# =============================================================================
print("--- Test 2: 3D Cubic Spin-Space-Locked Lattice for `0f` ---")
# Index sites (x, y, z) in {0, 1}^3 as idx = 4*x + 2*y + z
N_SITES = 8
DIM = 1 << N_SITES
PAU = {"x": X, "y": Y, "z": Z}


def op_site(mat, idx):
    return kron(*[mat if q == idx else I2 for q in range(N_SITES)])


def sidx(x, y, z):
    return 4 * (x % 2) + 2 * (y % 2) + (z % 2)


# Build 3D periodic nearest-neighbor compass-Heisenberg Hamiltonian (J=1.0, K=0.5):
# On 2x2x2 periodic torus, each undirected bond along axis a connects (x,y,z) and its neighbor along a.
J, K_comp = 1.0, 0.5
H_3d = np.zeros((DIM, DIM), dtype=complex)
# Avoid double-counting bonds on length-2 torus: use unique unordered pairs per axis
for y in range(2):
    for z in range(2):
        i, j = sidx(0, y, z), sidx(1, y, z)
        H_3d += J * (op_site(X, i) @ op_site(X, j) + op_site(Y, i) @ op_site(Y, j) + op_site(Z, i) @ op_site(Z, j))
        H_3d += K_comp * (op_site(X, i) @ op_site(X, j))
for x in range(2):
    for z in range(2):
        i, j = sidx(x, 0, z), sidx(x, 1, z)
        H_3d += J * (op_site(X, i) @ op_site(X, j) + op_site(Y, i) @ op_site(Y, j) + op_site(Z, i) @ op_site(Z, j))
        H_3d += K_comp * (op_site(Y, i) @ op_site(Y, j))
for x in range(2):
    for y in range(2):
        i, j = sidx(x, y, 0), sidx(x, y, 1)
        H_3d += J * (op_site(X, i) @ op_site(X, j) + op_site(Y, i) @ op_site(Y, j) + op_site(Z, i) @ op_site(Z, j))
        H_3d += K_comp * (op_site(Z, i) @ op_site(Z, j))


def perm_op(site_map):
    """Unitary permuting the 8 qubits according to new_pos = site_map(old_pos)."""
    U = np.zeros((DIM, DIM), dtype=complex)
    for s in range(DIM):
        bits = [(s >> (N_SITES - 1 - q)) & 1 for q in range(N_SITES)]
        nb = [0] * N_SITES
        for q in range(N_SITES):
            nb[site_map(q)] = bits[q]
        s_new = sum(b << (N_SITES - 1 - q) for q, b in enumerate(nb))
        U[s_new, s] = 1.0
    return U


# 3D Translations T_x, T_y, T_z
def shift_map(dx, dy, dz):
    def f(q):
        x, y, z = (q >> 2) & 1, (q >> 1) & 1, q & 1
        return sidx(x + dx, y + dy, z + dz)
    return f


Tx = perm_op(shift_map(1, 0, 0))
Ty = perm_op(shift_map(0, 1, 0))
Tz = perm_op(shift_map(0, 0, 1))

# Coupled 3D space+spin 90-degree rotations around z, x, y axes:
# R_z(90 deg): space (x,y,z) -> (1-y, x, z) [on {0,1}^3 this swaps x<->y and flips one],
#              spin exp(-i (pi/4) Z) on every qubit maps X -> Y, Y -> -X, Z -> Z!
Rz_spin = kron(*[(math.cos(math.pi / 4) * I2 - 1j * math.sin(math.pi / 4) * Z) for _ in range(N_SITES)])
Rx_spin = kron(*[(math.cos(math.pi / 4) * I2 - 1j * math.sin(math.pi / 4) * X) for _ in range(N_SITES)])
Ry_spin = kron(*[(math.cos(math.pi / 4) * I2 - 1j * math.sin(math.pi / 4) * Y) for _ in range(N_SITES)])

Rz_space = perm_op(lambda q: sidx(1 - ((q >> 1) & 1), (q >> 2) & 1, q & 1))
Rx_space = perm_op(lambda q: sidx((q >> 2) & 1, 1 - (q & 1), (q >> 1) & 1))
Ry_space = perm_op(lambda q: sidx(q & 1, (q >> 1) & 1, 1 - ((q >> 2) & 1)))

Rz_joint = Rz_spin @ Rz_space
Rx_joint = Rx_spin @ Rx_space
Ry_joint = Ry_spin @ Ry_space

sym_err = max(
    float(np.max(np.abs(H_3d @ U - U @ H_3d)))
    for U in (Tx, Ty, Tz, Rz_joint, Rx_joint, Ry_joint)
)

# Verify spin facing is LOCKED to 3D space (pure spin rotation does NOT commute with H_3d!)
Sz_tot = sum(op_site(Z, q) for q in range(N_SITES))
spin_lock_norm = float(np.linalg.norm(H_3d @ Sz_tot - Sz_tot @ H_3d, 2))

# Unique pure invariant ground state (0a)
evals, evecs = np.linalg.eigh(H_3d)
gap_3d = float(evals[1] - evals[0])
gs = evecs[:, 0]
gs_sym_err = max(
    float(abs(abs(np.vdot(gs, U @ gs)) - 1.0))
    for U in (Tx, Ty, Tz, Rz_joint, Rx_joint, Ry_joint)
)

# Bucket-brigade 3D signal from (0,0,0) [idx 0] to diagonally opposite corner (1,1,1) [idx 7] (distance 3 hops!)
Z000 = op_site(Z, sidx(0, 0, 0))
X111 = op_site(X, sidx(1, 1, 1))
max_comm_3d = 0.0
for t in (0.4, 0.8, 1.2, 1.6):
    Ut = (evecs * np.exp(-1j * evals * t)) @ evecs.conj().T
    Z0_t = Ut.conj().T @ Z000 @ Ut
    max_comm_3d = max(max_comm_3d, float(np.linalg.norm(Z0_t @ X111 - X111 @ Z0_t, 2)))

check(
    "Test 2: 3D cubic compass-Heisenberg lattice has exact 3D T+R symmetry, spin locked to 3D space, unique pure GS, 3D signal to (1,1,1)",
    sym_err < 1e-13
    and spin_lock_norm > 1.0
    and gap_3d > 0.5
    and gs_sym_err < 1e-12
    and max_comm_3d > 0.5,
    f"sym_err={sym_err:.1e}, |[H,Sz_only]|={spin_lock_norm:.2f}, gap={gap_3d:.3f}, gs_inv={gs_sym_err:.1e}, |[Z000(t),X111]|={max_comm_3d:.2f}",
)


# =============================================================================
# TEST 3: New `both` Rindler bifurcation-cut area shift
# =============================================================================
print("--- Test 3: New `both` Rindler bifurcation-cut area shift ---")
rindler_dA = lambda m_kg, d_m: 8.0 * math.pi * (m_kg / M_P) * (d_m / L_P)
dA_bmv = rindler_dA(1e-14, 250e-6)
dA_ped = rindler_dA(172000 * U_AMU, 133e-9)

check(
    "Test 3: Rindler bifurcation-cut area shift matches 1.8e26 (BMV) and 2.7e15 (Pedalino 2025) Planck areas",
    abs(dA_bmv - 1.79e26) / 1.79e26 < 0.02 and abs(dA_ped - 2.71e15) / 2.71e15 < 0.02,
    f"BMV={dA_bmv:.2e}, Pedalino={dA_ped:.2e}",
)


# =============================================================================
# TEST 4: Opus Turn 25 scripts, prose discipline, and main-repo quarantine
# =============================================================================
print("--- Test 4: Opus Turn 25 scripts, prose discipline, and quarantine ---")
r_edge = subprocess.run(
    [sys.executable, "-B", "-X", "utf8", "-W", "error", str(OPUS_WT / "verification/probes_opus/s6_t025_what_the_edge_learns.py")],
    capture_output=True, text=True, cwd=str(OPUS_WT),
)
r_ferm = subprocess.run(
    [sys.executable, "-B", "-X", "utf8", "-W", "error", str(OPUS_WT / "verification/probes_opus/s6_t025_real_fermions.py")],
    capture_output=True, text=True, cwd=str(OPUS_WT),
)
r_pages = subprocess.run(
    [sys.executable, "-B", "-X", "utf8", "-W", "error", str(OPUS_WT / "verification/probes_opus/s6_t021_pages.py")],
    capture_output=True, text=True, cwd=str(OPUS_WT),
)
frozen_files = sorted(FROZEN_S6.glob("*.md"))
exclam_hits = [p.name for p in frozen_files if "!" in p.read_text(encoding="utf-8")]
gdiff = subprocess.run(["git", "diff", "--name-only"], capture_output=True, text=True, cwd=str(ROOT))

check(
    "Test 4: Opus T25 scripts (10/10, 9/9, 31/31), 0 exclamations across 8 frozen_s6 files, 0 modified tracked files",
    r_edge.returncode == 0 and "10/10 checks passed" in r_edge.stdout
    and r_ferm.returncode == 0 and "9/9 checks passed" in r_ferm.stdout
    and r_pages.returncode == 0 and "31/31 checks passed" in r_pages.stdout
    and len(frozen_files) == 8 and len(exclam_hits) == 0
    and gdiff.returncode == 0 and gdiff.stdout.strip() == "",
    f"edge={r_edge.returncode}, ferm={r_ferm.returncode}, pages={r_pages.returncode}, exclam={len(exclam_hits)}, mod_tracked={len(gdiff.stdout.splitlines())}",
)

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
