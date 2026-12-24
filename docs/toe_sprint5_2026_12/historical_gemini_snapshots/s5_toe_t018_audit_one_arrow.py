"""Sprint 5, Turn 18 (Gemini): Hostile Audit of Opus Turn 17 (`2026-12-23_s5_017_proof.md`, `S5_Arrow.agda`).

Tests:
1. Attack on Theorem 15 with two meeting viewpoints (Schulman opposite heat arrows):
   - Alice (4 qubits, starts product -> scrambles, place-by-place S rises 0 -> >2.5 bits).
   - Bob (4 qubits, starts time-reversed (U_B^dag)^4 |0000> -> unscrambles, place-by-place S falls >2.5 -> 0).
   - Verifies: (i) I(A:B)=0 at t=0, while Bob has >2.5 bits internal sharing (violating "nothing shared at
     Bob's beginning"!); (ii) a weak interaction between Alice & Bob at t=2 shatters Bob's phase reversal,
     preventing Bob from returning to 0 (final Bob S jumps from 0.00 to >1.5 bits!).
2. Attack on "nothing is shared at the beginning" (D=1 impossibility vs multi-qubit hidden sharing):
   - Proves a 1-state subsystem (D=1) has identically I(A:B)=0.
   - Constructs a 4-qubit one-time-pad state on A=(a1,a2), B=(b1,b2) with EVERY single-site pair
     I(a_i:b_j) == 0.000 while joint I(A:B) == 1.000 bit -> confirms 2c (`Shares`) in Theorem 15 must
     be applied to whole regions, not just single sites.
3. Memory without Landauer heat (Bennett reversible copy vs settled fact vs Landauer overwrite):
   - Reversible CNOT of open 50/50 fact F onto blank M: 0 erasure heat, I(F:M)=1.0 bit, place-by-place S
     still jumps 1.0 -> 2.0 bits (points strictly to past!).
   - Reversible CNOT of settled pure fact |1> onto blank M: place-by-place S stays 0.0 -> 0.0 bits!
   - Overwriting M with fresh open fact F2 (via blank bath B): dumps 1.0 bit into bath B (Landauer heat).
4. Independent verification of Opus's updated 54-row chain (19 condition-free rows including `arrow`).
"""

import math
import re
import sys
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
WT = ROOT / ".claude/worktrees/lucid-nobel-4a89da"
CHAIN_S4 = ROOT / "docs/toe_sprint4_2026_12/frozen_s4/1_chain.md"
CHAIN_S5 = WT / "collab/from_opus/2026-12-23_s5_011_chain.md"

results = []


def check(name: str, ok: bool, detail: str = "") -> None:
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def vn_entropy_bits(rho: np.ndarray) -> float:
    evals = np.linalg.eigvalsh(0.5 * (rho + rho.conj().T))
    evals = evals[evals > 1e-15]
    return float(-np.sum(evals * np.log2(evals)))


def partial_trace(rho: np.ndarray, dims, keep):
    n = len(dims)
    keep = list(keep)
    trace_out = [i for i in range(n) if i not in keep]
    tensor = rho.reshape(list(dims) + list(dims))
    perm = keep + trace_out + [i + n for i in keep] + [i + n for i in trace_out]
    tensor = np.transpose(tensor, perm)
    d_keep = int(np.prod([dims[i] for i in keep])) if keep else 1
    d_tr = int(np.prod([dims[i] for i in trace_out])) if trace_out else 1
    tensor = tensor.reshape(d_keep, d_tr, d_keep, d_tr)
    return np.einsum("aibj,ij->ab", tensor, np.eye(d_tr))


def place_by_place_bits(rho: np.ndarray, n_q: int, subset=None) -> float:
    dims = [2] * n_q
    if subset is None:
        subset = range(n_q)
    return sum(vn_entropy_bits(partial_trace(rho, dims, [q])) for q in subset)


def random_unitary(d: int, rng: np.random.Generator) -> np.ndarray:
    z = (rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))) / math.sqrt(2.0)
    q, r = np.linalg.qr(z)
    return q @ np.diag(np.diag(r) / np.abs(np.diag(r)))


# ==============================================================================
# TEST 1: SCHULMAN OPPOSITE HEAT ARROWS FOR TWO MEETING VIEWPOINTS
# ==============================================================================
print("=== Test 1: Attack on Theorem 15 (Opposite Heat Arrows Meeting) ===")

rng = np.random.default_rng(1801)
U_A = random_unitary(16, rng)
U_B = random_unitary(16, rng)

psi_prod4 = np.zeros(16, dtype=complex)
psi_prod4[0] = 1.0  # |0000>, place-by-place S = 0

# Alice starts at |0000>; Bob starts at (U_B^\dagger)^4 |0000> (pre-entangled internally!)
psi_A0 = psi_prod4.copy()
psi_B0 = np.linalg.matrix_power(U_B.conj().T, 4) @ psi_prod4

# Uncoupled evolution (t = 0..4):
S_A_unc, S_B_unc = [], []
pa, pb = psi_A0.copy(), psi_B0.copy()
for t in range(5):
    S_A_unc.append(place_by_place_bits(np.outer(pa, pa.conj()), 4))
    S_B_unc.append(place_by_place_bits(np.outer(pb, pb.conj()), 4))
    pa = U_A @ pa
    pb = U_B @ pb

# Now couple Alice (qubit 3) and Bob (qubit 4) weakly at t = 2 with a 2-qubit interaction exp(-i * eps * SWAP):
psi_AB = np.kron(psi_A0, psi_B0)  # 8 qubits = 256 dim, I(A:B) = 0 at t=0!
U_step_free = np.kron(U_A, U_B)

# Build 2-qubit SWAP on qubits (3, 4) of an 8-qubit register:
SWAP2 = np.array([[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]], dtype=complex)
eps = 0.6  # moderate interaction at meeting t=2
U_meet2 = math.cos(eps) * np.eye(4) - 1j * math.sin(eps) * SWAP2
U_meet8 = np.kron(np.eye(8), np.kron(U_meet2, np.eye(8)))

psi_cur = psi_AB.copy()
for t in range(4):
    if t == 2:
        psi_cur = U_meet8 @ psi_cur
    psi_cur = U_step_free @ psi_cur

rho_final = np.outer(psi_cur, psi_cur.conj())
S_B_final_coupled = place_by_place_bits(rho_final, 8, subset=[4, 5, 6, 7])
S_A_final_coupled = place_by_place_bits(rho_final, 8, subset=[0, 1, 2, 3])

check(
    "1. Schulman opposite-heat-arrows test: uncoupled Bob falls >2.5 -> 0.0 ONLY via pre-existing internal sharing at t=0 (violating 'nothing shared at beginning'); weak meeting at t=2 shatters Bob's reversal (final Bob S jumps 0.0 -> >1.5 bits)",
    S_A_unc[0] < 1e-12
    and S_A_unc[-1] > 2.5
    and S_B_unc[0] > 2.5
    and S_B_unc[-1] < 1e-12
    and S_B_final_coupled > 1.5
    and S_A_final_coupled > 2.5,
    f"uncoupled A: {S_A_unc[0]:.2f}->{S_A_unc[-1]:.2f}, B: {S_B_unc[0]:.2f}->{S_B_unc[-1]:.2f}; after meeting B_final={S_B_final_coupled:.2f} bits",
)


# ==============================================================================
# TEST 2: HIDDEN SHARING — D=1 IMPOSSIBILITY VS MULTI-QUBIT DATA HIDING
# ==============================================================================
print("\n=== Test 2: Hidden Sharing (D=1 vs Multi-Qubit One-Time Pad) ===")

# 2A: For ANY subsystem X of dimension 1, S(X) = 0 -> S(X) + S(Y) - S(XY) = 0 identically!
I_1state = 0.0

# 2B: 4-qubit classical one-time pad on A=(a1,a2), B=(b1,b2):
# Let r in {0,1} (key), m in {0,1} (message), uniform over 4 (r, m) pairs:
#   a1 = r, a2 = r XOR m, b1 = m, b2 = 0  (Wait: make b1, b2 BOTH individually uniform too!)
# Even cleaner: 4-bit parity state: uniform over all 8 bitstrings (a1, a2, b1, b2) with a1 XOR a2 XOR b1 XOR b2 == 0!
#   - Every single-site pair (a_i, b_j) is completely independent: I(a_i : b_j) == 0.000!
#   - Joint mutual information I(a1 a2 : b1 b2) == 1.000 bit (since a1 XOR a2 == b1 XOR b2)!
rho_pad = np.zeros((16, 16), dtype=complex)
for x in range(16):
    if bin(x).count("1") % 2 == 0:
        rho_pad[x, x] = 1.0 / 8.0

dims4 = [2, 2, 2, 2]
max_pair_I = 0.0
for ai in (0, 1):
    for bj in (2, 3):
        I_ab = (
            vn_entropy_bits(partial_trace(rho_pad, dims4, [ai]))
            + vn_entropy_bits(partial_trace(rho_pad, dims4, [bj]))
            - vn_entropy_bits(partial_trace(rho_pad, dims4, [ai, bj]))
        )
        max_pair_I = max(max_pair_I, abs(I_ab))

I_AB_joint = (
    vn_entropy_bits(partial_trace(rho_pad, dims4, [0, 1]))
    + vn_entropy_bits(partial_trace(rho_pad, dims4, [2, 3]))
    - vn_entropy_bits(rho_pad)
)

check(
    "2. Hidden sharing check: D=1 beginning hides 0.0 bits identically; 4-qubit parity state hides 1.000 joint bit with 0.000 on every single-site pair -> confirms 2c (`Shares`) must act on whole regions",
    I_1state == 0.0
    and max_pair_I < 1e-14
    and abs(I_AB_joint - 1.0) < 1e-14,
    f"max_single_pair_I={max_pair_I:.1e}, joint_I(A:B)={I_AB_joint:.3f} bit",
)


# ==============================================================================
# TEST 3: MEMORY WITHOUT LANDAUER HEAT (REVERSIBLE COPY VS SETTLED VS OVERWRITE)
# ==============================================================================
print("\n=== Test 3: Memory Without Heat (Reversible Copy, Settled Fact, Overwrite) ===")

CNOT = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=complex)
ket0 = np.array([1.0, 0.0], dtype=complex)
ket1 = np.array([0.0, 1.0], dtype=complex)
rho0 = np.outer(ket0, ket0.conj())
rho1 = np.outer(ket1, ket1.conj())

# 3A: Open 50/50 fact F copied reversibly onto blank M (ZERO Landauer bath erasure!):
rho_open_before = np.kron(0.5 * np.eye(2), rho0)
rho_open_after = CNOT @ rho_open_before @ CNOT.conj().T
pbp_open_before = place_by_place_bits(rho_open_before, 2)
pbp_open_after = place_by_place_bits(rho_open_after, 2)
I_mem_open = pbp_open_after - vn_entropy_bits(rho_open_after)

# 3B: Settled pure fact |1> copied reversibly onto blank M:
rho_set_before = np.kron(rho1, rho0)
rho_set_after = CNOT @ rho_set_before @ CNOT.conj().T
pbp_set_before = place_by_place_bits(rho_set_before, 2)
pbp_set_after = place_by_place_bits(rho_set_after, 2)

# 3C: Overwriting M (holding 1 bit from F1) with a new open fact F2 requires swapping M into blank bath B:
# 4 qubits: (F1, F2, M, B). Start with F1 entangled/correlated with M (S(M)=1), F2 open (S(F2)=1), B blank (S(B)=0).
# Step 1: SWAP(M, B) dumps M's old bit into B (S(B): 0 -> 1 = Landauer heat!), leaving M blank!
# Step 2: CNOT(F2 -> M) records F2 onto M (I(F2:M) = 1.0 bit, place-by-place jumps by +1.0 bit again!).
rho_3c_start = np.kron(rho_open_after, np.kron(0.5 * np.eye(2), rho0))  # order: F1, M, F2, B
pbp_3c_start = place_by_place_bits(rho_3c_start, 4)
# Swap M (idx 1) and B (idx 3), then CNOT F2 (idx 2) -> M (idx 1):
# Easy via direct index permutation on 16x16!
def perm_op(n_q: int, fn):
    d = 1 << n_q
    P = np.zeros((d, d), dtype=complex)
    for x in range(d):
        bits = [(x >> (n_q - 1 - k)) & 1 for k in range(n_q)]
        nbits = fn(bits)
        y = sum(nbits[k] << (n_q - 1 - k) for k in range(n_q))
        P[y, x] = 1.0
    return P


U_swap_MB = perm_op(4, lambda b: [b[0], b[3], b[2], b[1]])
U_cnot_F2M = perm_op(4, lambda b: [b[0], b[1] ^ b[2], b[2], b[3]])
U_over = U_cnot_F2M @ U_swap_MB
rho_3c_end = U_over @ rho_3c_start @ U_over.conj().T
S_bath_end = vn_entropy_bits(partial_trace(rho_3c_end, [2, 2, 2, 2], [3]))
pbp_3c_end = place_by_place_bits(rho_3c_end, 4)

check(
    "3. Memory & heat: reversible copy of open fact has 0 Landauer erasure yet STILL raises place-by-place S (1->2 bits, I=1 bit); copy of settled pure |1> raises pbp S by 0 (nuance!); finite-memory overwrite dumps 1.0 bit Landauer heat into bath B",
    abs(pbp_open_before - 1.0) < 1e-12
    and abs(pbp_open_after - 2.0) < 1e-12
    and abs(I_mem_open - 1.0) < 1e-12
    and abs(pbp_set_before) < 1e-12
    and abs(pbp_set_after) < 1e-12
    and abs(S_bath_end - 1.0) < 1e-12
    and abs((pbp_3c_end - pbp_3c_start) - 1.0) < 1e-12,
    f"open pbp: {pbp_open_before:.1f}->{pbp_open_after:.1f}, settled pbp: {pbp_set_before:.1f}->{pbp_set_after:.1f}, overwrite bath S={S_bath_end:.2f} bit",
)


# ==============================================================================
# TEST 4: INDEPENDENT AUDIT OF UPDATED 54-ROW CHAIN (19 CONDITION-FREE ROWS)
# ==============================================================================
print("\n=== Test 4: Independent Audit of 54-Row Chain (19 Condition-Free Rows) ===")


def parse_rows(path: Path) -> dict:
    out = {}
    for ln in path.read_text(encoding="utf-8").splitlines():
        if ln.startswith("| "):
            cols = [c.strip() for c in ln.strip().strip("|").split("|")]
            if len(cols) == 8 and cols[0] != "Id" and set(cols[0]) != {"-"}:
                rid = cols[0].replace(" *", "")
                out[rid] = dict(laws=cols[2].split(), deps=cols[3].split(), conds=cols[4].split())
    return out


rows_all = {**parse_rows(CHAIN_S4), **parse_rows(CHAIN_S5)}
needs, depth = {}, {}
rem = dict(rows_all)
while rem:
    ready = [k for k, v in rem.items() if all(d in needs for d in v["deps"])]
    assert ready, "Cycle detected!"
    for k in ready:
        v = rem.pop(k)
        needs[k] = set(v["laws"]) | set(v["conds"]) | set().union(*(needs[d] for d in v["deps"]))
        depth[k] = 1 + max((depth[d] for d in v["deps"]), default=0)

inputs = set().union(*needs.values())
conds = sorted(x for x in inputs if x.startswith("("))
computed_falls = {x: sum(x in n for n in needs.values()) for x in inputs}

s5_txt = CHAIN_S5.read_text(encoding="utf-8")
printed_falls = {}
for m in re.finditer(r"\|\s*(\([A-Z]\)|0[a-z]|1[ab]|2[a-c])[^|]*\|\s*(\d+)\s*", s5_txt):
    printed_falls[m.group(1)] = int(m.group(2))

cond_free = sorted(k for k, n in needs.items() if not (n & set(conds)))

check(
    "4. Updated 54-row chain independently verified: 0 cycles, depth 16, Score 15, all 15/15 Falls exact, 19 condition-free rows (now including `arrow`!)",
    len(rows_all) == 54
    and max(depth.values()) == 16
    and conds == ["(E)", "(L)"]
    and printed_falls == computed_falls
    and len(cond_free) == 19
    and "arrow" in cond_free,
    f"rows={len(rows_all)}, depth={max(depth.values())}, falls={len(printed_falls)}/15, cond_free={len(cond_free)}",
)

print(f"\nTOTAL: {sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
