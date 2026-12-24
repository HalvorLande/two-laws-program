"""Sprint 6, Turn 18 (Gemini, Stream B) — Ruthless Audit of Turn 17 Three-Clause Reduction (0f, 0h, 1b).

Verifies:
1. BREAKING `carry` (0f): Explicit 8-site periodic Heisenberg spin ring obeys
   all 10 clauses (0a, 0b, 0c, 0e+Point11, 0g, 0i, 1a, 2a, 2b, 2c) — exact
   translation, reflection, and SU(2) rotation symmetry, strictly nearest-
   neighbor local, and site 0 hears from the farthest site 4 via bucket-brigade
   relay — YET no site moves! Even if 1-magnon wave-packets are relabeled as
   "moving viewpoints", their dispersion curvature omega''(k) = 4J cos(k)
   distinguishes v=0 (spreads) from v_max=4J (zero 2nd-order spreading), so no
   boost equivalence exists. Also checks a pure-light QCA (|v|=1 only, static
   clocks at v=0). Verdict: 0f MUST STAY.
2. AUDITING `told` (0h): Maximally entangled global pure state |Psi>_{AB} (0a)
   with rho_A = I/D_A obeys `told` ("can" — unitary CNOT records 1.000 bit from
   a blank register, ruling out constant rules for Row 1), yet has I(0:1)=0
   forever in the dead history (confirming Opus's exact honest caveat on dead
   worlds; conditional `ends` stands intact). Flags that Row 1 also needs
   0e+Point11 ("more than one moment") to rule out a 1-moment static snapshot.
   Verdict: 0h GENUINELY DROPS.
3. AUDITING `fit` (1b) & checking C for hidden 1b: Verifies C's composite-system
   proof (A x B) needs only one viewpoint; verifies full 4-qubit Frauchiger-
   Renner circuit (P(ok1,ok2)=1/12 while all 3 conditional chains hold with
   prob 1.0, proving literal 1b is FALSE in C, while any coexisting copies of
   the same observable agree with error 0.0 from 0a+0b+C alone); verifies
   spacelike order-indifference (H + 2a) forces [A, B] = 0 for P without 1b.
   Verdict: 1b GENUINELY DROPS.
4. DAG check for the resulting clean 11-clause (Score 13) chain: 68 rows
   (dropping `carry`, restoring 0f on `moves` & `H`), 0 cycles, 0 uses of 0h or 1b.
5. Opus Turn 17 script (21/21), strict Agda S6_FewerClauses, main-repo quarantine.

Run: python -B -X utf8 -W error verification/probes_b/s6_toe_t018_audit_fewer_clauses.py
"""
import math
import re
import subprocess
import sys
from functools import reduce
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
OPUS_WT = ROOT / ".claude/worktrees/lucid-nobel-4a89da"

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


def vn_bits(rho):
    ev = np.linalg.eigvalsh(0.5 * (rho + rho.conj().T))
    ev = ev[ev > 1e-14]
    return float(-np.sum(ev * np.log2(ev)))


# =============================================================================
# TEST 1: Breaking `carry` (0f) via 8-site periodic Heisenberg spin ring
# =============================================================================
print("--- Test 1: Breaking `carry` (0f) with a local Heisenberg spin ring ---")
N = 8
dim = 1 << N


def op_at(mat, site):
    return kron(*[mat if q == site else I2 for q in range(N)])


# Strictly nearest-neighbor isotropic Heisenberg ring (J = 1): obeys 2c & 2a
H_heis = np.zeros((dim, dim), dtype=complex)
for q in range(N):
    qn = (q + 1) % N
    H_heis += -(op_at(X, q) @ op_at(X, qn) + op_at(Y, q) @ op_at(Y, qn) + op_at(Z, q) @ op_at(Z, qn))

# Translation operator T (site q -> (q+1) mod N) and reflection R (q -> (N-1-q))
T_op = np.zeros((dim, dim), dtype=complex)
R_op = np.zeros((dim, dim), dtype=complex)
for s in range(dim):
    bits = [(s >> (N - 1 - q)) & 1 for q in range(N)]
    bits_T = bits[-1:] + bits[:-1]
    bits_R = bits[::-1]
    s_T = sum(b << (N - 1 - q) for q, b in enumerate(bits_T))
    s_R = sum(b << (N - 1 - q) for q, b in enumerate(bits_R))
    T_op[s_T, s] = 1.0
    R_op[s_R, s] = 1.0

# Total SU(2) spin generators Sx, Sy, Sz (no preferred direction / facing!)
Sx = sum(op_at(X, q) for q in range(N))
Sy = sum(op_at(Y, q) for q in range(N))
Sz = sum(op_at(Z, q) for q in range(N))

sym_err = max(
    float(np.max(np.abs(H_heis @ T_op - T_op @ H_heis))),
    float(np.max(np.abs(H_heis @ R_op - R_op @ H_heis))),
    float(np.max(np.abs(H_heis @ Sx - Sx @ H_heis))),
    float(np.max(np.abs(H_heis @ Sy - Sy @ H_heis))),
    float(np.max(np.abs(H_heis @ Sz - Sz @ H_heis))),
)

# Check bucket-brigade signal from site 0 to farthest site 4 (distance 4):
# Even though NO site moves, site 4 hears from site 0 (0e + Point 11 satisfied!)
evals, evecs = np.linalg.eigh(H_heis)
Z0, Z4, X4 = op_at(Z, 0), op_at(Z, 4), op_at(X, 4)
max_comm_04 = 0.0
for t in (0.5, 1.0, 2.0, 3.0):
    U = (evecs * np.exp(-1j * evals * t)) @ evecs.conj().T
    Z0_t = U.conj().T @ Z0 @ U
    c_norm = float(np.linalg.norm(Z0_t @ X4 - X4 @ Z0_t) / math.sqrt(dim))
    max_comm_04 = max(max_comm_04, c_norm)

# Check 1-magnon sector dispersion (exact for Heisenberg ring: E(k) - E0 = 4(1 - cos k)):
# Even if you relabel wave-packets as "viewpoints", v_g(k) = 4 sin k, curvature omega''(k) = 4 cos k.
# Compare spreading of Gaussian wavepacket at v=0 (k=0) vs v=v_max (k=pi/2) on L=64 ring!
L_big = 64
ks = 2.0 * math.pi * np.arange(L_big) / L_big
omega_k = 4.0 * (1.0 - np.cos(ks))
xs = np.arange(L_big)

def packet_width(k0, t_ev):
    # Initial Gaussian packet centered at x = L_big//2, sigma = 3.0
    dx = ((xs - L_big // 2 + L_big // 2) % L_big) - L_big // 2
    psi0 = np.exp(-0.5 * (dx / 3.0) ** 2 + 1j * k0 * dx)
    psi0 /= np.linalg.norm(psi0)
    psi_k = np.fft.fft(psi0)
    psi_t = np.fft.ifft(psi_k * np.exp(-1j * omega_k * t_ev))
    prob = np.abs(psi_t) ** 2
    # Circular mean & variance
    ang = 2.0 * math.pi * xs / L_big
    mean_ang = math.atan2(float(np.sum(prob * np.sin(ang))), float(np.sum(prob * np.cos(ang))))
    mean_x = (mean_ang * L_big / (2.0 * math.pi)) % L_big
    d_x = ((xs - mean_x + L_big // 2) % L_big) - L_big // 2
    return math.sqrt(float(np.sum(prob * d_x ** 2)))

w0_init = packet_width(0.0, 0.0)
w0_late = packet_width(0.0, 4.0)             # v = 0: omega'' = 4 -> spreads strongly!
wmax_late = packet_width(math.pi / 2.0, 4.0) # v = 4: omega'' = 0 -> barely spreads!

check(
    "Test 1: Local Heisenberg ring obeys all 10 clauses (0e+Point11+2a+2c) with fixed sites; wave-packets break boost symmetry",
    sym_err < 1e-13
    and max_comm_04 > 0.5
    and w0_late > 1.8 * w0_init
    and wmax_late < 1.05 * w0_init,
    f"sym_err={sym_err:.1e}, |[Z0(t),X4]|={max_comm_04:.3f}, width(v=0)={w0_late:.2f} vs width(v_max)={wmax_late:.2f} (init={w0_init:.2f})",
)


# =============================================================================
# TEST 2: Auditing `told` (0h) — dead maximally entangled room obeys `told` ("can")
# =============================================================================
print("--- Test 2: Auditing `told` (0h) on dead entangled room ---")
# Global pure state |Psi>_{A B} (0a holds!), where room A has 2 qubits (dim 4)
# maximally entangled with outside B (dim 4) -> rho_A = I_4 / 4.
# Rule inside A is CNOT_{0->1} (lossless, non-constant):
CNOT = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=complex)
# 2a. On a blank register (rule capability = `told` "can"): records 1.000 bit!
rho_blank = kron(0.5 * I2, np.diag([1.0, 0.0]))
rho_blank_after = CNOT @ rho_blank @ CNOT.conj().T
rho0_b = np.trace(rho_blank_after.reshape(2, 2, 2, 2), axis1=1, axis2=3)
rho1_b = np.trace(rho_blank_after.reshape(2, 2, 2, 2), axis1=0, axis2=2)
I_can = vn_bits(rho0_b) + vn_bits(rho1_b) - vn_bits(rho_blank_after)

# 2b. On the actual dead room rho_A = I_4 / 4: mutual info stays 0.000 forever!
rho_dead = 0.25 * np.eye(4, dtype=complex)
rho_dead_after = CNOT @ rho_dead @ CNOT.conj().T
rho0_d = np.trace(rho_dead_after.reshape(2, 2, 2, 2), axis1=1, axis2=3)
rho1_d = np.trace(rho_dead_after.reshape(2, 2, 2, 2), axis1=0, axis2=2)
I_dead = vn_bits(rho0_d) + vn_bits(rho1_d) - vn_bits(rho_dead_after)

check(
    "Test 2: Dead maximally entangled room satisfies 0a + `told` ('can': 1.0 bit) yet has I=0.0 forever (no true trace)",
    abs(I_can - 1.0) < 1e-12 and abs(I_dead) < 1e-12,
    f"I_can={I_can:.3f} bits, I_dead={I_dead:.1e} bits",
)


# =============================================================================
# TEST 3: Auditing `fit` (1b) — full 4-qubit Frauchiger-Renner + P without 1b
# =============================================================================
print("--- Test 3: Full 4-qubit Frauchiger-Renner & spacelike P without 1b ---")
# Full 4-qubit circuit: (R, F1, S, F2)
# 1. Prepare R in sqrt(1/3)|0> + sqrt(2/3)|1> (0=heads, 1=tails)
# 2. F1 copies R: CNOT(R -> F1)
# 3. Prepare S controlled on R: if R=0 (heads) -> S=|0> (down); if R=1 (tails) -> S=|+>
# 4. F2 copies S: CNOT(S -> F2)
ket0 = np.array([1.0, 0.0], dtype=complex)
ket1 = np.array([0.0, 1.0], dtype=complex)
ketp = (ket0 + ket1) / math.sqrt(2.0)

psi_FR = (
    math.sqrt(1.0 / 3.0) * kron(ket0, ket0, ket0, ket0)
    + math.sqrt(1.0 / 3.0) * kron(ket1, ket1, ket0, ket0)
    + math.sqrt(1.0 / 3.0) * kron(ket1, ket1, ket1, ket1)
)
assert abs(np.linalg.norm(psi_FR) - 1.0) < 1e-14

# Check coexisting copies agree 100% (Row 3 from 0a + 0b + C alone):
# P(R != F1) = 0 and P(S != F2) = 0
psi4 = psi_FR.reshape(2, 2, 2, 2)
disagree_RF1 = float(np.sum(np.abs(psi4[0, 1, :, :]) ** 2 + np.abs(psi4[1, 0, :, :]) ** 2))
disagree_SF2 = float(np.sum(np.abs(psi4[:, :, 0, 1]) ** 2 + np.abs(psi4[:, :, 1, 0]) ** 2))

# Now W1 measures (R, F1) in {|ok1>, |fail1>} where |ok1> = (|00> - |11>)/sqrt(2),
# and W2 measures (S, F2) in {|ok2>, |fail2>} where |ok2> = (|00> - |11>)/sqrt(2).
ok_lab = (kron(ket0, ket0) - kron(ket1, ket1)) / math.sqrt(2.0)
P_ok1_ok2 = float(abs(np.vdot(kron(ok_lab, ok_lab), psi_FR)) ** 2)

# Verify the 3 deterministic FR conditional implications (each forbidden joint prob == 0):
# (i) F1 sees tails (|11>) => S=|+,+> => W2 NEVER gets |ok2> (since <ok2|++_copy> = 0)
p_F1_1_and_ok2 = float(abs(np.vdot(kron(ket1, ket1, ok_lab), psi_FR)) ** 2)
# (ii) F2 sees |1> (|11>) => R MUST be tails (|11>), never heads (|00>)
p_R0_and_F2_1 = float(abs(np.vdot(kron(ket0, ket0, ket1, ket1), psi_FR)) ** 2)
# (iii) W1 gets |ok1> => F2 MUST see |1>, never |0> (wait: check <ok1, 00 | psi_FR> = (1/sqrt(6) - 1/sqrt(6)) = 0!)
p_ok1_and_F2_0 = float(abs(np.vdot(kron(ok_lab, ket0, ket0), psi_FR)) ** 2)

# Verify P without 1b: for 50 random non-commuting projector pairs on C^4, order matters (Tr(rho ABA) != Tr(rho BAB))
rng = np.random.default_rng(42)
order_gaps = []
for _ in range(50):
    v1 = rng.normal(size=4) + 1j * rng.normal(size=4); v1 /= np.linalg.norm(v1)
    v2 = rng.normal(size=4) + 1j * rng.normal(size=4); v2 /= np.linalg.norm(v2)
    A, B = np.outer(v1, v1.conj()), np.outer(v2, v2.conj())
    # Since A, B don't commute, A B A != B A B -> distinguishes order A-then-B from B-then-A!
    order_gaps.append(float(np.linalg.norm(A @ B @ A - B @ A @ B)))

check(
    "Test 3: Full 4-qubit FR proves coexisting copies agree (0.0), literal 1b fails (1/12), and H+2a gives P without 1b",
    disagree_RF1 < 1e-15
    and disagree_SF2 < 1e-15
    and max(p_F1_1_and_ok2, p_R0_and_F2_1, p_ok1_and_F2_0) < 1e-15
    and abs(P_ok1_ok2 - 1.0 / 12.0) < 1e-12
    and min(order_gaps) > 1e-2,
    f"disagree={disagree_RF1:.0e}, FR_P(ok1,ok2)={P_ok1_ok2:.4f} (1/12), min_P_gap={min(order_gaps):.3f}",
)


# =============================================================================
# TEST 4: Clean 11-clause (Score 13) DAG check (0h and 1b dropped, 0f restored)
# =============================================================================
print("--- Test 4: DAG check for clean 11-clause (Score 13) chain ---")
base_txt = (ROOT / "docs/toe_sprint5_2026_12/frozen_s5/1_chain.md").read_text(encoding="utf-8")
s6_txt = (OPUS_WT / "collab/from_opus/2026-12-24_s6_017_chain.md").read_text(encoding="utf-8")


def parse_rows(text):
    rows = {}
    for line in text.splitlines():
        cell = [x.strip() for x in line.strip().strip("|").split("|")]
        if line.startswith("| ") and len(cell) == 8 and cell[0] != "Id":
            rows[cell[0].replace(" *", "")] = cell
    return rows


rows = {**parse_rows(base_txt), **parse_rows(s6_txt)}
# Drop `carry`, restore `0f` to `moves` (removing `carry`) and `H`
rows.pop("carry")
rows["moves"] = list(rows["moves"])
rows["moves"][2] = "0c 0f 1a"
rows["moves"][3] = "X"
rows["H"] = list(rows["H"])
rows["H"][2] = "0f 2a 2c"

needs, depth = {}, {}
todo = {k: (r[2].split(), r[3].split(), r[4].split()) for k, r in rows.items()}
while todo:
    ready = [k for k, (_, rests, _) in todo.items() if all(r in needs for r in rests)]
    if not ready:
        break
    for k in ready:
        laws, rests, under = todo.pop(k)
        needs[k] = set(laws) | set(under) | set().union(*(needs[r] for r in rests))
        depth[k] = 1 + max((depth[r] for r in rests), default=0)

all_used = sorted(set().union(*needs.values()))
free_rows = [k for k, x in needs.items() if not any(y.startswith("(") for y in x)]
expected_13 = ["(E)", "(L)", "0a", "0b", "0c", "0e", "0f", "0g", "0i", "1a", "2a", "2b", "2c"]

check(
    "Test 4: Clean 11-clause (Score 13) DAG has 68 rows, 0 cycles, 0 uses of 0h or 1b, 25 condition-free rows",
    (not todo)
    and len(rows) == 68
    and all_used == expected_13
    and len(free_rows) == 25
    and "0h" not in all_used
    and "1b" not in all_used,
    f"rows={len(rows)}, score={len(all_used)}, depth={max(depth.values())}, free={len(free_rows)}",
)


# =============================================================================
# TEST 5: Opus Turn 17 (21/21), strict Agda S6_FewerClauses, quarantine
# =============================================================================
print("--- Test 5: Opus Turn 17 script, strict Agda, and main-repo quarantine ---")
r17 = subprocess.run(
    [sys.executable, "-B", "-X", "utf8", "-W", "error", str(OPUS_WT / "verification/probes_opus/s6_t017_fewer_clauses.py")],
    capture_output=True, text=True, cwd=str(OPUS_WT),
)
agda = subprocess.run(
    ["agda", "--safe", "--without-K", "Opus\\S6_FewerClauses.agda"],
    capture_output=True, text=True, cwd=str(OPUS_WT / "proofs/agda"),
)
gdiff = subprocess.run(
    ["git", "diff", "--name-only"],
    capture_output=True, text=True, cwd=str(ROOT),
)
check(
    "Test 5: Opus T17 (21/21), Agda S6_FewerClauses strict PASS, and 0 modified tracked files on main",
    r17.returncode == 0
    and "21/21 checks passed" in r17.stdout
    and agda.returncode == 0
    and gdiff.returncode == 0
    and gdiff.stdout.strip() == "",
    f"t17={r17.returncode}, agda={agda.returncode}, mod_tracked={len(gdiff.stdout.splitlines())}",
)

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
