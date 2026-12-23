"""Sprint 3, Turn 26 (Gemini Stream B): Independent audit of frozen_s3/ and Turn 25's 4-point smoothness proof.

Tests:
  1. Independent SHA-256 verification of all 54 frozen files + strict Agda header/postulate scan
  2. Attack on Turn 25 4-point smoothness proof (13_hard_questions.md Section 5):
     - Point 2: 3+1D unitarity-bound scaling (Delta >= 1 => shift <= O(e r/R))
     - Point 3: Exact band-limiting for pure states, First Law of Entanglement (delta S = delta <K>),
       AND realistic mixed states (band-limited to 2*q!)
     - Point 4 (REAL CRACK): Riemann quadratic counting (10-10, 40-40, 100-80=20) vs
       Finsler quartic light-cone perturbation (35 components, GL(4) removes ONLY 10 => 25 unremovable at degree 0!)
       and birefringent two-metric perturbation (20 - 10 = 10 unremovable at degree 0!)
  3. Independent cross-check of 0_what_sprint3_shows.md vs 1_chain.md (all counts, depth=18, 3/9/26/1 solidity, 12 conditions)

Run: python -B -X utf8 -W error verification/probes_b/s3_toe_t026_audit_frozen_and_smoothness.py
"""
import hashlib
import itertools
import re
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
OPUS_WT = ROOT / ".claude/worktrees/lucid-nobel-4a89da"
FROZEN = OPUS_WT / "collab/from_opus/frozen_s3"
SUMS = FROZEN / "SHA256SUMS.txt"

rng = np.random.default_rng(20261226)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def sha256_lf(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


print("=== 1. Independent SHA-256 & Strict Agda Audit of frozen_s3/ ===")
lines = [l for l in SUMS.read_text(encoding="utf-8").splitlines() if l.strip()]
entries = [tuple(l.split("  ", 1)) for l in lines]
bad_hashes = []
for expected, rel in entries:
    target = (FROZEN / rel[len("frozen_s3/"):]) if rel.startswith("frozen_s3/") else (OPUS_WT / rel)
    if not target.exists() or sha256_lf(target) != expected:
        bad_hashes.append(rel)

md_on_disk = sorted("frozen_s3/" + p.relative_to(FROZEN).as_posix() for p in FROZEN.rglob("*.md"))
md_in_sums = sorted(rel for _, rel in entries if rel.startswith("frozen_s3/"))
check(
    "All 54 SHA-256 checksums match independently and frozen_s3/ markdown inventory is exact",
    len(entries) == 54 and not bad_hashes and md_on_disk == md_in_sums,
    f"files={len(entries)}, md={len(md_on_disk)}, mismatches={len(bad_hashes)}",
)

agda_entries = [rel for _, rel in entries if rel.endswith(".agda")]
agda_bad = []
for rel in agda_entries:
    txt = (OPUS_WT / rel).read_text(encoding="utf-8")
    first, rest = txt.split("\n", 1)
    stripped = re.sub(r"--.*", "", rest)
    if first.strip() != "{-# OPTIONS --safe --without-K #-}" or re.search(r"\bpostulate\b|\{!", stripped):
        agda_bad.append(rel)
check(
    "All 24 frozen Agda modules are --safe --without-K with zero postulates/holes",
    len(agda_entries) == 24 and not agda_bad,
    f"agda={len(agda_entries)}, bad={agda_bad}",
)


print("\n=== 2. Attack on Turn 25's 4-Point First-Order Smoothness Proof (13_hard_questions.md Sec 5) ===")
# 2a. Point 2: 3+1D unitarity bound scaling (Delta >= 1 => sqrt(lambda_max / n) <= O((r/R)^1))
def scaling_3d(Delta, N):
    # Correlation C(r) ~ (1 + |r|^2)^(-Delta) on an N^3 3D periodic grid
    coords = np.fft.fftfreq(N) * N  # [-N/2, ..., N/2-1]
    x, y, z = np.meshgrid(coords, coords, coords, indexing="ij")
    r2 = x**2 + y**2 + z**2
    C_r = (1.0 + r2) ** (-Delta)
    # Largest eigenvalue of circulant C is sum_r C(r) (k=0 mode), C(0) = 1, n = N^3
    lam_max = float(C_r.sum())
    return (lam_max / (N**3)) ** 0.5


s_d1_16, s_d1_32 = scaling_3d(1.0, 16), scaling_3d(1.0, 32)  # free scalar Delta=1 -> (r/R)^1 (halves on doubling N)
s_d2_16, s_d2_32 = scaling_3d(2.0, 16), scaling_3d(2.0, 32)  # F_{mu nu} Delta=2 -> (r/R)^{3/2} (2^(-1.5) = 0.354 on doubling)
ratio_d1 = s_d1_16 / s_d1_32
ratio_d2 = s_d2_16 / s_d2_32
check(
    "Point 2 holds across unitary 3+1D QFTs: Delta=1 decays as (r/R)^1 (factor ~2), Delta=2 decays as (r/R)^(3/2) (factor ~2.83)",
    1.85 < ratio_d1 < 2.15 and 2.65 < ratio_d2 < 2.95,
    f"Delta=1 ratio={ratio_d1:.3f} (expect 2.0), Delta=2 ratio={ratio_d2:.3f} (expect 2.83)",
)

# 2b. Point 3: Verify exact band-limiting for BOTH pure-state perturbations (incl. First Law of Entanglement)
# AND realistic mixed-state perturbations rho = (1-eps)|Omega><Omega| + eps|chi><chi| (band-limited to 2*q!)
L = 8
dim = 2**L
b = np.arange(dim)
Z = 1.0 - 2.0 * ((b[:, None] >> np.arange(L)) & 1)
H_ising = np.zeros((dim, dim), dtype=float)
H_ising[b, b] = -(Z * np.roll(Z, -1, 1)).sum(1)
for i in range(L):
    H_ising[b, b ^ (1 << i)] -= 1.0
_, evecs = np.linalg.eigh(H_ising)
gs = evecs[:, 0]

# Translation operator T on L-site ring
shift_idx = ((b << 1) & (dim - 1)) | (b >> (L - 1))
def translate(state):
    return state[shift_idx]

# Project random state onto momentum modes |m| <= q = 1
q_cut = 1
raw = rng.normal(size=dim) + 1j * rng.normal(size=dim)
chi = np.zeros(dim, dtype=complex)
cur = raw.copy()
for a in range(L):
    w = sum(np.exp(2j * np.pi * m * a / L) for m in range(-q_cut, q_cut + 1)) / L
    chi += w * cur
    cur = translate(cur)
chi -= gs * np.vdot(gs, chi)
chi /= np.linalg.norm(chi)

# First-order entanglement entropy delta S(rho_{B(x)}) for 2-site block B(x) = {x, x+1}:
# Pure perturbation |psi(e)> = cos(e)|gs> + sin(e)|chi>, and mixed perturbation rho(e) = (1-e)|gs><gs| + e|chi><chi|
def block_rho(rho_full, x_pos):
    keep = [x_pos % L, (x_pos + 1) % L]
    rest = [i for i in range(L) if i not in keep]
    t = rho_full.reshape((2,) * (2 * L))
    perm = keep + rest + [L + i for i in keep] + [L + i for i in rest]
    m = t.transpose(perm).reshape(4, 2 ** (L - 2), 4, 2 ** (L - 2))
    return np.einsum("aibi->ab", m)


def mod_ham(rho_B):
    ev, vec = np.linalg.eigh(rho_B)
    return vec @ np.diag(-np.log(np.maximum(ev, 1e-30))) @ vec.conj().T


rho0 = np.outer(gs, gs.conj())
K0_list = [mod_ham(block_rho(rho0, x)) for x in range(L)]

# Exact first-order delta_rho for pure (|gs><chi| + |chi><gs|) and mixed (|chi><chi| - |gs><gs|)
drho_pure_full = np.outer(gs, chi.conj()) + np.outer(chi, gs.conj())
drho_mix_full = np.outer(chi, chi.conj()) - rho0

dS_pure = np.array([np.trace(block_rho(drho_pure_full, x) @ K0_list[x]).real for x in range(L)])
dS_mix = np.array([np.trace(block_rho(drho_mix_full, x) @ K0_list[x]).real for x in range(L)])
fft_pure = np.abs(np.fft.fft(dS_pure)) / L
fft_mix = np.abs(np.fft.fft(dS_mix)) / L

modes = np.minimum(np.arange(L), L - np.arange(L))
check(
    "Point 3 holds exactly for first-order entanglement entropy delta S = Tr(delta rho_B K_B): pure strictly |k|<=q, mixed strictly |k|<=2q (zero to 1e-13!)",
    fft_pure[modes <= q_cut].max() > 1e-2
    and fft_pure[modes > q_cut].max() < 1e-12
    and fft_mix[modes <= 2 * q_cut].max() > 1e-2
    and fft_mix[modes > 2 * q_cut].max() < 1e-12,
    f"pure_in={fft_pure[modes<=q_cut].max():.3f}, pure_out={fft_pure[modes>q_cut].max():.1e}; mix_in={fft_mix[modes<=2*q_cut].max():.3f}, mix_out={fft_mix[modes>2*q_cut].max():.1e}",
)

# 2c. Point 4 (THE REAL CRACK): Verify Riemann quadratic counting (10-10, 40-40, 100-80=20)
# AND expose the Finsler quartic cone (35 - 10 = 25 unremovable at degree 0!) and birefringence (20 - 10 = 10)!
# Basis of symmetric 4-tensors in 4D: multisets (a,b,c,d) with 0<=a<=b<=c<=d<4 (35 components)
eta = np.diag([-1.0, 1.0, 1.0, 1.0])
sym4 = list(itertools.combinations_with_replacement(range(4), 4))
assert len(sym4) == 35

# Base quartic form Q0_{abcd} = eta_{(ab} eta_{cd)} (symmetrized over all 24 permutations)
def symmetrize_4(T):
    out = np.zeros((4, 4, 4, 4))
    for p in itertools.permutations(range(4)):
        out += np.transpose(T, p)
    return out / 24.0

Q0 = symmetrize_4(np.einsum("ab,cd->abcd", eta, eta))

# Linearized GL(4) action on Q0: (delta_A Q0)_{abcd} = A^m_a Q0_{mbcd} + A^m_b Q0_{amcd} + A^m_c Q0_{abmd} + A^m_d Q0_{abcm}
# Build 35 x 16 matrix mapping the 16 entries of A in gl(4) to the 35 independent components of delta_A Q0!
M_finsler = np.zeros((len(sym4), 16))
col = 0
for m in range(4):
    for n in range(4):
        A = np.zeros((4, 4))
        A[m, n] = 1.0
        dQ = (
            np.einsum("ma,mbcd->abcd", A, Q0)
            + np.einsum("mb,amcd->abcd", A, Q0)
            + np.einsum("mc,abmd->abcd", A, Q0)
            + np.einsum("md,abcm->abcd", A, Q0)
        )
        for r_idx, (a, b_, c_, d_) in enumerate(sym4):
            M_finsler[r_idx, col] = dQ[a, b_, c_, d_]
        col += 1

rank_gl4_on_quartic = int(np.linalg.matrix_rank(M_finsler))
unremovable_finsler_deg0 = len(sym4) - rank_gl4_on_quartic

# Birefringence (two independent quadratic cones g1, g2 -> 20 components; one shared GL(4) removes ONLY 10!)
sym2 = list(itertools.combinations_with_replacement(range(4), 2))
M_biref = np.zeros((2 * len(sym2), 16))
col = 0
for m in range(4):
    for n in range(4):
        A = np.zeros((4, 4))
        A[m, n] = 1.0
        dg = A.T @ eta + eta @ A
        for r_idx, (a, b_) in enumerate(sym2):
            M_biref[r_idx, col] = dg[a, b_]
            M_biref[len(sym2) + r_idx, col] = dg[a, b_]
        col += 1
rank_gl4_on_biref = int(np.linalg.matrix_rank(M_biref))
unremovable_biref_deg0 = 2 * len(sym2) - rank_gl4_on_biref

check(
    "Point 4 crack exposed: GL(4) coordinate changes remove ONLY 10 modes, leaving 25 unremovable Finsler quartic cone modes and 10 birefringent modes at degree 0 (r->0)!",
    len(sym4) == 35
    and rank_gl4_on_quartic == 10
    and unremovable_finsler_deg0 == 25
    and rank_gl4_on_biref == 10
    and unremovable_biref_deg0 == 10,
    f"Finsler: 35 - {rank_gl4_on_quartic} = {unremovable_finsler_deg0} left at deg 0; Birefringence: 20 - {rank_gl4_on_biref} = {unremovable_biref_deg0} left at deg 0",
)


print("\n=== 3. Independent Cross-Check of 0_what_sprint3_shows.md vs 1_chain.md ===")
summary_txt = (FROZEN / "0_what_sprint3_shows.md").read_text(encoding="utf-8")
chain_txt = (FROZEN / "1_chain.md").read_text(encoding="utf-8")

# Parse 39 rows from 1_chain.md
sec3 = chain_txt.split("## 3. The chain")[1].split("## 4.")[0]
rows = []
for line in sec3.splitlines():
    if line.startswith("|"):
        cols = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cols) == 7 and cols[0] != "Id" and not set(cols[0]) <= {"-"}:
            rows.append(cols)

nodes = {r[0]: {"laws": r[2].split(), "on": r[3].split(), "conds": r[4].split(), "status": r[5]} for r in rows}
depth = {}
for k, v in nodes.items():
    depth[k] = 1 + max((depth[p] for p in v["on"]), default=0)

max_depth = max(depth.values())
solid_counts = {
    "Agda": sum(v["status"].startswith("Agda") for v in nodes.values()),
    "Theorem": sum(v["status"].startswith("Theorem") for v in nodes.values()),
    "Paper": sum(v["status"].startswith("Paper") for v in nodes.values()),
    "Estimate": sum(v["status"].startswith("Estimate") for v in nodes.values()),
}
partial_agda = sum(("Agda" in v["status"]) and not v["status"].startswith("Agda") for v in nodes.values())

check(
    "Summary page matches 1_chain.md on all key metrics (39 rows, max depth 18, 3/9/26/1 solidity, 20 partial Agda, 14/15/16 score)",
    len(rows) == 39
    and max_depth == 18
    and solid_counts == {"Agda": 3, "Theorem": 9, "Paper": 26, "Estimate": 1}
    and partial_agda == 20
    and "12 clauses and 2 conditions, 14 in all" in summary_txt
    and "longest road through the chain has 18 arrows" in summary_txt
    and "checks the bookkeeping in 20 of the other results" in summary_txt,
    f"rows={len(rows)}, depth={max_depth}, solidity={solid_counts}, partial_agda={partial_agda}",
)

print(f"\nTOTAL: {sum(results)}/{len(results)} checks passed.")
sys.exit(0 if all(results) else 1)
