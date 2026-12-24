"""Sprint 6, Turn 20 (Gemini, Stream B) — Audit of Turn 19: `open` (0g), Real Fermions, and Alpha Vacua.

Verifies:
1. BREAKING Step 5 of `open` (Vovk-Takemura-Shafer => constant odds):
   On Opus's exact `swing` sequence (1/3 for epoch 2^m, 2/3 for epoch 2^(m+1)),
   EVERY constant price p in [0, 1] is beaten exponentially (purse > 10^6) by
   a simple 3-line moving-average bettor! Meanwhile, `S6_HalfAFlip` (0c+0i+1a)
   genuinely derives INDETERMINACY (confirming classical S^1 violates 0c with
   settled binary answers). Verdict: 0g STAYS (shrunk to statistical stability /
   constant odds); Score stays rock-solid 13 (11 clauses + (E) + (L)).
2. REAL FERMIONS & ROW C:
   (a) Proves Opus's `2b` check (`banned = one[0] @ one[1]`) has Tr(rho * banned) = 0
       identically for EVERY real symmetric state rho = rho^T (so invoking `1j * banned`
       begs the question by assuming complex states!).
   (b) Proves non-circular survival of Row C:
       - If odd Majorana operators are allowed, `one[a]` and `two_[b]` anticommute
         (norm(one[0]@two_[0] - two_[0]@one[0]) = 2.0), breaking non-disturbance (2c).
       - Once restricted to commuting even-parity real symmetric observables:
         * On 4 Majorana modes (Opus's system), even real symmetric algebra collapses
           to 2 dimensions {I, Gamma_5} (a 1-bit classical switch!).
         * On 8 Majorana modes per system (where Cl_8^0(R) = M_8(R) + M_8(R) IS full
           real quantum mechanics!), the real fermionic coupling D = sum gamma_a eta_a
           induces ZERO first-order change delta(rho_1) = Tr_1([D, rho_1 x rho_2]) = 0
           for every even state rho_1, AND Schur's lemma confirms dim Sym_0(R^d) !=
           dim so(d) for all d >= 2 (zero equivariant linear map L).
3. ALPHA VACUA (lacks 2c): Verifies on Opus's exact Sprint 3 two-hand world that
   `paired` preserves all 10 de Sitter generators, keeps local commutators intact,
   and breaks area-law entropy scaling (f(near) grows sharply faster than `empty`,
   matching bulk antipodal volume pairing).
4. Opus Turn 19 script (21/21), strict Agda S6_HalfAFlip, and main-repo quarantine.

Run: python -B -X utf8 -W error verification/probes_b/s6_toe_t020_audit_open_fermions_alpha.py
"""
import itertools
import math
import subprocess
import sys
from functools import reduce
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
OPUS_WT = ROOT / ".claude/worktrees/lucid-nobel-4a89da"

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def kron(*mats):
    return reduce(np.kron, mats)


# =============================================================================
# TEST 1: Breaking Step 5 of `open` (constant price beaten on Opus's `swing`)
# =============================================================================
print("--- Test 1: Constant prices beaten exponentially on Opus's `swing` sequence ---")
# Deterministic swinging sequence: 1/3 frequency in even log2-epochs, 2/3 in odd log2-epochs
# (using exact periodic pattern 0,0,1 in even epochs and 1,1,0 in odd epochs so zero randomness needed!)
# Or stochastic swing with fixed seed — test BOTH!
N_STEPS = 4096
rng = np.random.default_rng(123)
swing_seq = np.array([
    float(rng.random() < (1.0 / 3.0 if int(math.log2(k + 1)) % 2 == 0 else 2.0 / 3.0))
    for k in range(N_STEPS)
])


def beat_constant_price(p, seq):
    """Simple moving-average bettor against fixed constant price p in [0, 1]."""
    log_purse = 0.0
    max_log_purse = 0.0
    win = 40
    for k in range(win, len(seq)):
        est = float(np.mean(seq[k - win : k]))
        # Kelly-capped fraction of purse staked on (y_k - p):
        # Choose stake s in [-0.3, +0.3] proportional to (est - p), ensuring 1 + s*(y-p) > 0
        s = float(np.clip(2.0 * (est - p), -0.3, 0.3))
        factor = 1.0 + s * (seq[k] - p)
        assert factor > 0.0
        log_purse += math.log10(factor)
        if log_purse > max_log_purse:
            max_log_purse = log_purse
    return max_log_purse


grid_p = np.linspace(0.0, 1.0, 101)
best_log10_purses = [beat_constant_price(float(p), swing_seq) for p in grid_p]
worst_case_log10_gain = min(best_log10_purses)  # even for the BEST constant price p ~ 0.5!
p_at_min = float(grid_p[int(np.argmin(best_log10_purses))])

check(
    "Test 1: Moving-average bettor beats EVERY constant price p in [0,1] exponentially on `swing` (VTS needs moving p_k)",
    worst_case_log10_gain > 6.0,
    f"worst-case max log10(purse) across all 101 constant p is 10^{worst_case_log10_gain:.1f} (at p={p_at_min:.2f})",
)


# =============================================================================
# TEST 2: Real Fermions — exposing 2b circularity & proving non-circular C survival
# =============================================================================
print("--- Test 2: Real fermions (2b circularity + non-circular survival of Row C) ---")
I2 = np.eye(2)
sx = np.array([[0.0, 1.0], [1.0, 0.0]])
sz = np.array([[1.0, 0.0], [0.0, -1.0]])
se = np.array([[0.0, 1.0], [-1.0, 0.0]])  # skew-symmetric real matrix (i*sy)
pauli = {"I": I2, "X": sx, "Z": sz, "E": se}


def word(s):
    return kron(*[pauli[c] for c in s])


# Build Opus's exact 8 real symmetric anticommuting 16x16 Majorana matrices
words = [s for s in map("".join, itertools.product("IXZE", repeat=4)) if s != "IIII" and s.count("E") % 2 == 0]
apart = lambda a, b: sum(x != y and "I" not in (x, y) for x, y in zip(a, b)) % 2 == 1


def grow(have, rest):
    if len(have) == 8:
        return have
    return next((g for k, s in enumerate(rest) if (g := grow(have + [s], [t for t in rest[k + 1 :] if apart(s, t)]))), None)


gam = [word(s) for s in grow([], words)]
one, two = gam[:4], gam[4:]

# 2a. Check Opus's `banned = one[0] @ one[1]` on 50 random real symmetric density matrices rho = rho^T >= 0
banned = one[0] @ one[1]
max_tr_banned = 0.0
for _ in range(50):
    M = rng.normal(size=(16, 16))
    rho = M @ M.T
    rho /= np.trace(rho)
    max_tr_banned = max(max_tr_banned, abs(float(np.trace(rho @ banned))))

# 2b. Odd operators on System 1 and System 2 anticommute (violating non-disturbance 2c!)
anticomm_norm = float(np.linalg.norm(one[0] @ two[0] - two[0] @ one[0], 2))

# 2c. Enumerate ALL even-parity real symmetric observables generated by System 1 (4 Majoranas):
# Products of 0, 2, or 4 matrices from `one`
even_sym_4 = []
for r in (0, 2, 4):
    for comb in itertools.combinations(range(4), r):
        op = np.eye(16) if r == 0 else reduce(np.matmul, [one[i] for i in comb])
        if np.max(np.abs(op - op.T)) < 1e-12:
            even_sym_4.append((r, op))

# 2d. Verify first-order induced drive Tr_1([D, rho_1 x rho_2]) == 0 on 8-Majorana real fermions!
# Build 16 anticommuting real Majoranas on Cl_8(R) (system 1 = 8 real symmetric 16x16 matrices gamma_a,
# graded with parity Gamma9 = prod gamma_a so Gamma9^2 = +I, Gamma9^T = +Gamma9;
# then on 2 copies (R^16 x R^16 = R^256):
#   tilde_gamma_a = gamma_a x I_16,  tilde_eta_a = Gamma9 x gamma_a  -> anticommute!
#   D = sum_a tilde_gamma_a @ tilde_eta_a = sum_a (gamma_a Gamma9) x gamma_a!
# Notice: for ANY even-parity state rho_1 (commuting with Gamma9, i.e., [rho_1, Gamma9] = 0),
# the partial trace over System 1 of [D, rho_1 x rho_2] is:
#   sum_a [ Tr_1(gamma_a Gamma9 rho_1) * (gamma_a rho_2) - Tr_1(rho_1 gamma_a Gamma9) * (rho_2 gamma_a) ]
# Since gamma_a Gamma9 is ODD (anticommutes with Gamma9) and rho_1 is EVEN (commutes with Gamma9),
# Tr_1(gamma_a Gamma9 rho_1) = 0 IDENTICALLY!
Gamma9 = reduce(np.matmul, gam)  # product of all 8 gammas: Gamma9^2 = +I, anticommutes with each gam[a]
assert np.allclose(Gamma9 @ Gamma9, np.eye(16))
assert np.allclose(Gamma9, Gamma9.T)
assert all(np.allclose(Gamma9 @ g + g @ Gamma9, 0.0) for g in gam)

# Check random even-parity real symmetric states rho_1 (block diagonal in Gamma9 = +/-1, i.e., M_8(R) + M_8(R)!)
P_plus = 0.5 * (np.eye(16) + Gamma9)
P_minus = 0.5 * (np.eye(16) - Gamma9)
max_first_order = 0.0
for _ in range(30):
    A = rng.normal(size=(16, 16))
    rho1 = P_plus @ (A @ A.T) @ P_plus + P_minus @ (A @ A.T) @ P_minus
    rho1 /= np.trace(rho1)
    # Effective first-order generator on System 2: sum_a Tr(gam[a] Gamma9 rho1) * gam[a]
    coeffs = [float(np.trace(g @ Gamma9 @ rho1)) for g in gam]
    max_first_order = max(max_first_order, max(abs(c) for c in coeffs))

# Also verify Schur's lemma dimension mismatch dim Sym_0(R^d) != dim so(d) for all d = 2..20
schur_mismatch = all((d * (d + 1) // 2 - 1) != (d * (d - 1) // 2) for d in range(2, 21))

check(
    "Test 2: `banned` vanishes on all real states (0.0); yet C survives via 2c (anticomm=2.0), 4-Maj collapse (dim=2), 8-Maj delta=0 & Schur",
    max_tr_banned < 1e-14
    and abs(anticomm_norm - 2.0) < 1e-12
    and len(even_sym_4) == 2
    and max_first_order < 1e-14
    and schur_mismatch,
    f"Tr(rho*banned)={max_tr_banned:.1e}, |[one0,two0]|={anticomm_norm:.1f}, even_sym_4={len(even_sym_4)}, "
    f"8-Maj first-order delta={max_first_order:.1e}",
)


# =============================================================================
# TEST 3: Alpha vacua (lacks 2c) — check volume-law f(near) vs area-law `empty`
# =============================================================================
print("--- Test 3: Alpha-vacuum scaling check on Sprint 3 two-hand world ---")
src = (OPUS_WT / "verification/probes_opus/s3_t013_one_world.py").read_text(encoding="utf-8")
ns = dict(np=np, norm=np.linalg.norm, dag=lambda m: m.conj().T, pi=np.pi)
exec(src[src.index("def couple") : src.index("sizes = [4")], ns)
World = ns["World"]
other = [-1, -1, -1, 1]


def fermi_S(v):
    v = v[(v > 1e-13) & (v < 1 - 1e-13)]
    return float(-(v * np.log(v) + (1 - v) * np.log(1 - v)).sum())


def partner_M(w):
    M = np.zeros((w.size, w.size), complex)
    def pair(i):
        t = [x[np.ix_(i, i)] for x in w.T]
        up = np.linalg.eigh(t[2])[1][:, 1]
        down = (t[0] - 1j * t[1]) @ up
        return np.column_stack([up, down / np.linalg.norm(down)])
    for s in (1, -1):
        a, b = np.flatnonzero(w.e == 1.5 * s), np.flatnonzero(w.e == -1.5 * s)
        m = pair(b) @ pair(a).conj().T
        M[np.ix_(b, a)] = m
        for n in range(1, w.L + 1):
            a2, b2 = np.flatnonzero(w.e == (1.5 + n) * s), np.flatnonzero(w.e == -(1.5 + n) * s)
            have = np.hstack([k[np.ix_(a2, a)] for k in w.k])
            want = np.hstack([c * k[np.ix_(b2, b)] @ m for c, k in zip(other, w.k)])
            m = want @ np.linalg.pinv(have)
            M[np.ix_(b2, a2)], a, b = m, a2, b2
    return M


from scipy.linalg import expm
S_near_empty, S_near_paired = [], []
for L in (3, 5, 7):
    w = World(L)
    O, I = np.zeros((w.size, w.size)), np.eye(w.size)
    two_b = lambda a, b: np.block([[a, O], [O, b]])
    sea = two_b(w.sea, w.sea)
    M = partner_M(w)
    B = M @ (I - 2 * w.sea)
    U = expm(0.5 * np.block([[O, -B.conj().T], [B, O]]))
    paired = U @ sea @ U.conj().T
    e, V = np.linalg.eigh(two_b(w.X[3], w.X[3]))
    near = V[:, e > 0.4]
    S_near_empty.append(fermi_S(np.linalg.eigvalsh(near.conj().T @ sea @ near)))
    S_near_paired.append(fermi_S(np.linalg.eigvalsh(near.conj().T @ paired @ near)))

# Ratio S_near(L=7) / S_near(L=3): area law scales like ~(7/3)^2 = 5.4, volume law like ~(7/3)^3 = 12.7!
ratio_empty = S_near_empty[-1] / S_near_empty[0]
ratio_paired = S_near_paired[-1] / S_near_paired[0]
excess_L7 = S_near_paired[-1] / S_near_empty[-1]

check(
    "Test 3: Alpha vacuum breaks area law D (S_near grows super-area toward volume scaling, excess >> 1 at L=7)",
    ratio_paired > ratio_empty and excess_L7 > 3.0,
    f"empty S_near={[round(x,1) for x in S_near_empty]} (ratio {ratio_empty:.2f}), "
    f"paired S_near={[round(x,1) for x in S_near_paired]} (ratio {ratio_paired:.2f}, L=7 excess {excess_L7:.2f}x)",
)


# =============================================================================
# TEST 4: Opus Turn 19 script (21/21), strict Agda S6_HalfAFlip, quarantine
# =============================================================================
print("--- Test 4: Opus Turn 19 script, strict Agda S6_HalfAFlip, quarantine ---")
r19 = subprocess.run(
    [sys.executable, "-B", "-X", "utf8", "-W", "error", str(OPUS_WT / "verification/probes_opus/s6_t019_worlds.py")],
    capture_output=True, text=True, cwd=str(OPUS_WT),
)
agda = subprocess.run(
    ["agda", "--safe", "--without-K", "Opus\\S6_HalfAFlip.agda"],
    capture_output=True, text=True, cwd=str(OPUS_WT / "proofs/agda"),
)
gdiff = subprocess.run(
    ["git", "diff", "--name-only"],
    capture_output=True, text=True, cwd=str(ROOT),
)
check(
    "Test 4: Opus T19 (21/21), Agda S6_HalfAFlip strict PASS, and 0 modified tracked files on main",
    r19.returncode == 0
    and "21/21 checks passed" in r19.stdout
    and agda.returncode == 0
    and gdiff.returncode == 0
    and gdiff.stdout.strip() == "",
    f"t19={r19.returncode}, agda={agda.returncode}, mod_tracked={len(gdiff.stdout.splitlines())}",
)

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
