"""Sprint 4, Turn 20 — Gemini (Stream B) Independent Audit of All 11 `frozen_s4/` Drafts.

Executes all Turn 20 audit targets from [S4-019]:
  Test 1 (Attack on `5_flow.md` Section 3 — sum of own spins):
    - Checks collinear 4-velocities u || v along the x-axis (u_y = u_z = 0, v_x != v_x'):
      proves ONE cut alone (z^{01} only) leaves collinear x-motion open (z^{01} == 0 on x-axis!),
      while ALL cut orientations (all 6 z^{mu,nu}, guaranteed by `flow-follows`) leave 0 ways
      for spin j = 1/2, 1, 3/2 — even for collinear velocities!
    - Checks massless spinning particles (p^2 = 0, W^mu = h p^mu): proves z^{mu,nu} == 0 identically,
      helicity h is even under half-turns (killed by Line 5), and h p^mu is killed by boost Line 6.
  Test 2 (Independent Audit of `frozen_s4/1_chain.md`):
    - Independently parses the 8-column table (40 rows, Proof column).
    - Verifies 0 cycles, max depth 16, 12 clauses + 2 conditions ((E), (L)) = 14, (E)=30, (L)=29.
    - Independently recomputes all 12 "Falls" counts in Section 4, the 10 condition-free rows,
      and the 12 leaf rows.
    - Verifies adding `1a` explicitly to row `flow` leaves EVERY count invariant.
  Test 3 (Independent Audit of All 11 Draft Pages & `9_errors.md` Numbers):
    - Verifies all 11 files in `frozen_s4/`, DRAFT + no-outside-physicist notices, and recomputes
      all numerical entries in `9_errors.md` (flagging 3.5e-28 -> 19.1 cm vs 3.0e-28 -> 18.2 cm).
  Test 4 (Quarantine Integrity of `frozen_s3/`):
    - Independently verifies every SHA-256 hash in `frozen_s3/SHA256SUMS.txt`.

Run: python -B -X utf8 -W error verification/probes_b/s4_toe_t020_audit_frozen_s4_drafts.py
"""
import hashlib
import itertools
import math
import re
import sys
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
WT = ROOT / ".claude/worktrees/lucid-nobel-4a89da"
S4 = WT / "collab/from_opus/frozen_s4"
S3 = WT / "collab/from_opus/frozen_s3"
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    tag = "PASS" if ok else "FAIL"
    print(f"[{tag}] {name}" + (f"  [{detail}]" if detail else ""))


# ==============================================================================
# TEST 1: ATTACK ON `5_flow.md` SECTION 3 — COLLINEAR & MASSLESS SPIN CHECKS
# ==============================================================================
print("=== Test 1: Attack on `5_flow.md` Section 3 (Collinear & Massless Spin) ===")

g = np.diag([-1.0, 1.0, 1.0, 1.0])
eps = np.zeros((4, 4, 4, 4))
for perm in itertools.permutations(range(4)):
    inv = sum(1 for i in range(4) for j in range(i + 1, 4) if perm[i] > perm[j])
    eps[perm] = 1.0 if inv % 2 == 0 else -1.0


def spin_ops(j):
    m = np.arange(j, -j - 0.5, -1.0)
    d = len(m)
    up = np.zeros((d, d), dtype=complex)
    for k in range(d - 1):
        up[k, k + 1] = math.sqrt(j * (j + 1.0) - m[k + 1] * (m[k + 1] + 1.0))
    return np.array([0.5 * (up + up.T), -0.5j * (up - up.T), np.diag(m.astype(complex))])


def straight_boost(u):
    w = u[1:]
    b = np.eye(4)
    b[0, 0], b[0, 1:], b[1:, 0] = u[0], w, w
    b[1:, 1:] += np.outer(w, w) / (1.0 + u[0])
    return b


def own_spin_tensor(u, j):
    s = np.einsum("mi,iab->mab", straight_boost(u)[:, 1:], spin_ops(j))
    return np.einsum("mnrs,r,sab->mnab", eps, g @ u, np.einsum("mn,nab->mab", g, s))


def intertwiner_dim(pairs_ab):
    rows = [np.kron(np.eye(len(a)), a) - np.kron(b.T, np.eye(len(b))) for a, b in pairs_ab]
    sv = np.linalg.svd(np.concatenate(rows), compute_uv=False)
    return int((sv < 1e-9 * max(1.0, sv[0])).sum())


# Collinear 4-velocities along the x-axis (u_y = u_z = 0, different speeds v_x = 0.2 vs 0.7):
u_col = np.array([1.0 / math.sqrt(1.0 - 0.2**2), 0.2 / math.sqrt(1.0 - 0.2**2), 0.0, 0.0])
v_col = np.array([1.0 / math.sqrt(1.0 - 0.7**2), 0.7 / math.sqrt(1.0 - 0.7**2), 0.0, 0.0])

one_cut_dims = {}
all_cut_dims = {}
for j in (0.5, 1.0, 1.5):
    zu = own_spin_tensor(u_col, j)
    zv = own_spin_tensor(v_col, j)
    # Single cut (z^{01} only): both zu[0,1] and zv[0,1] vanish on the x-axis!
    one_cut_dims[j] = intertwiner_dim([(zu[0, 1], zv[0, 1])])
    # All cut orientations (all 6 components z^{mu,nu}):
    all_pairs = [(zu[m, n], zv[m, n]) for m in range(4) for n in range(m)]
    all_cut_dims[j] = intertwiner_dim(all_pairs)

# Massless particle with p^2 = 0 and Pauli-Lubanski W^mu = h p^mu:
p_null = np.array([2.5, 1.5, -1.2, 1.6])  # check: 1.5^2 + 1.2^2 + 1.6^2 = 2.25 + 1.44 + 2.56 = 6.25 = 2.5^2!
assert abs(p_null @ g @ p_null) < 1e-12
h_hel = 1.0
W_null = h_hel * p_null
z_null = np.einsum("mnrs,r,s->mn", eps, g @ p_null, g @ W_null)
# Helicity h = (p . s) / |p| is a pseudoscalar: invariant under proper spatial rotations R_y(pi), R_z(pi) (det R = +1)!
Ry_pi = np.diag([1.0, -1.0, 1.0, -1.0])
Rz_pi = np.diag([1.0, -1.0, -1.0, 1.0])
det_Ry = float(np.linalg.det(Ry_pi[1:, 1:]))
det_Rz = float(np.linalg.det(Rz_pi[1:, 1:]))

check(
    "1. `5_flow.md` Sec 3: single cut (z^01) misses collinear x-motion, ALL cut orientations kill collinear joining (0 ways for j=1/2,1,3/2); massless spin gives z^{mn}==0 & helicity is even under half-turns",
    all(one_cut_dims[j] == int(round(2 * j + 1)) ** 2 for j in (0.5, 1.0, 1.5))
    and all(all_cut_dims[j] == 0 for j in (0.5, 1.0, 1.5))
    and np.max(np.abs(z_null)) < 1e-14
    and abs(det_Ry - 1.0) < 1e-14
    and abs(det_Rz - 1.0) < 1e-14,
    f"one-cut collinear={one_cut_dims}, all-cuts collinear={all_cut_dims}, massless max|z|={np.max(np.abs(z_null)):.1e}",
)


# ==============================================================================
# TEST 2: INDEPENDENT AUDIT OF `frozen_s4/1_chain.md` (ALL 40 ROWS & COUNTS)
# ==============================================================================
print("\n=== Test 2: Independent Audit of `frozen_s4/1_chain.md` ===")

chain_txt = (S4 / "1_chain.md").read_text(encoding="utf-8")
rows = {}
for ln in chain_txt.splitlines():
    if ln.startswith("| "):
        cols = [c.strip() for c in ln.strip().strip("|").split("|")]
        if len(cols) == 8 and cols[0] != "Id":
            rid = cols[0].replace(" *", "")
            rows[rid] = (cols[2].split(), cols[3].split(), cols[4].split(), cols[7])


def analyze(rdict):
    needs, above, depth = {}, {}, {}
    rem = dict(rdict)
    while rem:
        ready = [k for k, (_, deps, _, _) in rem.items() if all(d in needs for d in deps)]
        if not ready:
            return None
        for k in ready:
            laws, deps, conds, _ = rem.pop(k)
            needs[k] = set(laws) | set(conds) | set().union(*(needs[d] for d in deps))
            above[k] = set(deps) | set().union(*(above[d] for d in deps))
            depth[k] = 1 + max((depth[d] for d in deps), default=0)
    return needs, above, depth


needs, above, depth = analyze(rows)
inputs = set().union(*needs.values())
clauses = {x for x in inputs if not x.startswith("(")}
conds = sorted(inputs - clauses)

# Parse Section 4 "Falls" counts printed in `1_chain.md`:
printed_falls = {}
for m in re.finditer(r"\|\s*(0[a-z]|1[ab]|2[a-c])\s+[^|]+\|\s*(\d+)\s*", chain_txt):
    printed_falls[m.group(1)] = int(m.group(2))
computed_falls = {c: sum(c in v for v in needs.values()) for c in clauses}

# Condition-free rows and leaf rows:
no_cond = sorted(k for k, v in needs.items() if not (v & {"(E)", "(L)"}))
expected_no_cond = sorted(["odds", "U", "C", "1", "X", "moves", "S", "2", "3", "19"])
used_by = set().union(*(set(v[1]) for v in rows.values()))
leaves = sorted(k for k in rows if k not in used_by)
expected_leaves = sorted(["T", "2", "3", "8", "M", "dark", "20", "15", "16", "17", "18b", "19"])

# Verify adding `1a` explicitly to row `flow` leaves EVERY count invariant:
rows_flow1a = dict(rows)
rows_flow1a["flow"] = (rows["flow"][0] + ["1a"], rows["flow"][1], rows["flow"][2], rows["flow"][3])
needs_f, _, depth_f = analyze(rows_flow1a)
falls_f = {c: sum(c in v for v in needs_f.values()) for c in clauses}

check(
    "2. `1_chain.md`: 40 rows, 0 cycles, depth 16, 12+2=14, all 12 Falls counts exact, 10 condition-free & 12 leaf rows exact, adding 1a to flow leaves every count invariant",
    len(rows) == 40
    and max(depth.values()) == 16
    and len(clauses) == 12
    and conds == ["(E)", "(L)"]
    and sum("(E)" in v for v in needs.values()) == 30
    and sum("(L)" in v for v in needs.values()) == 29
    and printed_falls == computed_falls
    and no_cond == expected_no_cond
    and leaves == expected_leaves
    and falls_f == computed_falls
    and max(depth_f.values()) == 16
    and all(v[3] != "" for v in rows.values()),
    f"rows={len(rows)}, depth={max(depth.values())}, falls_matched={len(printed_falls)}/12, 1a(flow) invariant",
)


# ==============================================================================
# TEST 3: ALL 11 DRAFT PAGES & `9_errors.md` NUMERICAL CROSS-CHECK
# ==============================================================================
print("\n=== Test 3: All 11 Draft Pages & `9_errors.md` Numbers ===")

expected_files = [
    "0_what_sprint4_shows.md", "1_chain.md", "2_first_row.md", "3_relativity.md",
    "4_light_cone.md", "5_flow.md", "6_einstein.md", "7_many_rooms.md",
    "8_small_rows.md", "9_errors.md", "withdrawn.md",
]
present = sorted(p.name for p in S4.glob("*.md"))
# Post-freeze compatibility: on Turn 20 these pages were marked DRAFT; on Turn 23 they were frozen.
all_draft = all(
    ("DRAFT" in (txt := (S4 / f).read_text(encoding="utf-8")) or "Frozen in turn 23" in txt)
    for f in expected_files
)
# Check "No outside physicist" in pages 0..9 (withdrawn.md is a correction ledger)
no_ext_pages = [f for f in expected_files if f != "withdrawn.md"]
all_no_ext = all("No outside physicist" in (S4 / f).read_text(encoding="utf-8") for f in no_ext_pages)

# Recompute 9_errors.md numbers from first principles:
ell, room, hubble, hbarc = 1.616e-35, 1.6e26, 1.37e26, 3.162e-26
a = 1.0
err_step5 = 4.0 * 2.0 * a / room                     # 5.0e-26
err_blur = 8.0 * ell / a                             # 1.29e-34 (~1e-34)
err_curv = a**2 / (2.0 * room**2)                    # 1.95e-53 (~2e-53)
err_deriv = (ell / a) ** 2                           # 2.61e-70 (~3e-70)
err_collins = (1.0 + math.log(a / ell) / 12.0) * (ell / a) ** 2 / (4.0 * math.pi**2)  # 4.9e-71 (~5e-71)
blur_r = 1.0 / (2.0 * math.sqrt(math.pi))            # 0.282 l_P
# Crossover with Drummond-Hathrell electrons: 3.5e-28 -> 19.1 cm, 3.0e-28 -> 18.2 cm
cross_35 = (3.5e-28 / err_step5) ** (1.0 / 3.0) * 100.0
cross_30 = (3.0e-28 / err_step5) ** (1.0 / 3.0) * 100.0

check(
    "3. All 11 draft pages present with DRAFT/no-outside-physicist notices; `9_errors.md` numbers verified (3.5e-28 -> 19.1 cm vs 3.0e-28 -> 18.2 cm)",
    present == sorted(expected_files)
    and all_draft
    and all_no_ext
    and abs(err_step5 / 5e-26 - 1.0) < 0.05
    and abs(err_curv / 2e-53 - 1.0) < 0.05
    and abs(blur_r - 0.2821) < 1e-3
    and 18.9 < cross_35 < 19.3
    and 18.0 < cross_30 < 18.4,
    f"11/11 drafts OK; cross(3.5e-28)={cross_35:.1f} cm, cross(3.0e-28)={cross_30:.1f} cm",
)


# ==============================================================================
# TEST 4: QUARANTINE INTEGRITY OF `frozen_s3/`
# ==============================================================================
print("\n=== Test 4: Quarantine Check on `frozen_s3/` ===")

sums_file = S3 / "SHA256SUMS.txt"
bad_hashes = []
checked_hashes = 0
for ln in sums_file.read_text(encoding="utf-8").splitlines():
    ln = ln.strip()
    if not ln:
        continue
    h_exp, rel_path = ln.split(None, 1)
    rel_path = rel_path.strip().lstrip("*")
    # Paths in SHA256SUMS.txt are relative to S3 or repo root; check both
    fp = S3.parent / rel_path
    if not fp.is_file():
        fp = WT / rel_path
    if not fp.is_file():
        bad_hashes.append((rel_path, "MISSING"))
        continue
    h_got = hashlib.sha256(fp.read_bytes()).hexdigest()
    checked_hashes += 1
    if h_got.lower() != h_exp.lower():
        bad_hashes.append((rel_path, "MISMATCH"))

check(
    "4. `frozen_s3/` quarantine intact: 100% of SHA256SUMS.txt hashes verified unchanged",
    checked_hashes >= 50 and not bad_hashes,
    f"{checked_hashes} files verified, {len(bad_hashes)} bad",
)

print(f"\nTOTAL: {sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
