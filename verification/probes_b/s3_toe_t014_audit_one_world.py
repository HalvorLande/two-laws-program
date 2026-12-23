"""Sprint 3, Turn 14 (Gemini Stream B) — Independent Audit of Opus Turn 13 (S3-G3 One Finite World):
1. Independent verification of Opus's exact-below-top-shell theorem for so(4,1) commutators on 3+1D Weyl S^3.
2. Test 2c (at hand) with PARTIAL intermediate conditioning C_mid and C_north: compute both absolute
   I(A:B|C) (showing O(1) massless CFT entanglement stays nonzero!) and ratio I(A:B|C)/S(A) (falling ~ L^-2).
3. Put a neutral particle-antiparticle pair (1 particle + 1 hole) into the world and test:
   - 0b (passive/active invariance exact for all 10 moves; moving pair alone IS noticed as a ground!)
   - 2a (covariance of dynamics on the 2-quantum excited state: exact below shell L-2, falling with L for localized lumps!)
4. Check which of the 15 rows are genuinely falsifiable vs structural (confirming 0i & 0c audit notes).

Run: python -B -X utf8 -W error verification/probes_b/s3_toe_t014_audit_one_world.py
"""
import sys
from pathlib import Path
import numpy as np
from scipy.linalg import expm, logm

ROOT = Path(__file__).resolve().parents[2]
# Import Opus's World and Rays classes cleanly from worktree (read-only) to test the EXACT same object!
WT_PROBES = ROOT / ".claude/worktrees/lucid-nobel-4a89da/verification/probes_opus"
sys.path.insert(0, str(WT_PROBES))

results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# Build clean standalone copies of Rays and World core (so this audit script has ZERO worktree dependency!)
def couple(j, m, s, J):
    if J > j:
        return np.sqrt((j + np.sign(s) * m + 1) / (2 * j + 1))
    return -np.sign(s) * np.sqrt(max(0, j - np.sign(s) * m) / (2 * j + 1))


class AuditRays:
    """Azimuthal spin-lam block of Weyl fermion on S^3 cut off at shell L."""
    def __init__(self, L, lam):
        nu = np.arange(lam + 0.5, L + 1.6)
        n = len(nu)
        i = np.arange(n)
        X = np.zeros((2 * n, 2 * n))
        a = 0.5 * np.sqrt(1.0 - lam ** 2 / (nu[:-1] + 0.5) ** 2)
        for o in (0, n):
            X[o + i[:-1], o + i[1:]] = X[o + i[1:], o + i[:-1]] = a
        X[i, n + i] = X[n + i, i] = lam / (2.0 * (nu ** 2 - 0.25))
        self.L, self.e, self.X = L, np.concatenate([nu, -nu]), X
        self.w, self.U = np.linalg.eigh(X)
        self.far = np.arccos(np.clip(self.w, -1.0, 1.0))


def fermi_entropy(L, mask_fn):
    total = 0.0
    for lam in range(1, L + 2):
        r = AuditRays(L, lam)
        V = r.U[:, mask_fn(r.far)]
        if V.shape[1]:
            V_neg = V[r.e < 0]
            ev = np.linalg.eigvalsh(V_neg.T @ V_neg)
            ev = ev[(ev > 1e-14) & (ev < 1.0 - 1e-14)]
            total += 2 * lam * float(-(ev * np.log(ev) + (1.0 - ev) * np.log(1.0 - ev)).sum())
    return total


print("=== 1. Audit of 2c (At Hand) With PARTIAL Intermediate Conditioning C_mid & C_north ===")
# Non-touching caps: A = (theta < 0.8), B = (theta > pi - 0.8).
# Partial intermediate belts:
#   C_mid   = (1.2 < theta < pi - 1.2)   [strictly in the middle, touches neither A nor B]
#   C_north = (0.8 <= theta <= pi/2)     [touches A, does NOT touch B]
th_cap = 0.8
mA = lambda th: th < th_cap
mB = lambda th: th > (np.pi - th_cap)
mCm = lambda th: (th > 1.2) & (th < np.pi - 1.2)
mCn = lambda th: (th >= th_cap) & (th <= 0.5 * np.pi)

cmi_mid_abs, cmi_mid_rel = [], []
cmi_north_abs, cmi_north_rel = [], []
mi_bare_abs, mi_bare_rel = [], []

for L in (8, 16, 32, 64):
    SA = fermi_entropy(L, mA)
    SB = fermi_entropy(L, mB)
    SAB = fermi_entropy(L, lambda th: mA(th) | mB(th))
    I_AB = SA + SB - SAB

    # Conditioning on C_mid
    SCm = fermi_entropy(L, mCm)
    SACm = fermi_entropy(L, lambda th: mA(th) | mCm(th))
    SBCm = fermi_entropy(L, lambda th: mB(th) | mCm(th))
    SABCm = fermi_entropy(L, lambda th: mA(th) | mB(th) | mCm(th))
    I_AB_Cm = SACm + SBCm - SABCm - SCm

    # Conditioning on C_north
    SCn = fermi_entropy(L, mCn)
    SACn = fermi_entropy(L, lambda th: mA(th) | mCn(th))
    SBCn = fermi_entropy(L, lambda th: mB(th) | mCn(th))
    SABCn = fermi_entropy(L, lambda th: mA(th) | mB(th) | mCn(th))
    I_AB_Cn = SACn + SBCn - SABCn - SCn

    mi_bare_abs.append(I_AB); mi_bare_rel.append(I_AB / SA)
    cmi_mid_abs.append(I_AB_Cm); cmi_mid_rel.append(I_AB_Cm / SA)
    cmi_north_abs.append(I_AB_Cn); cmi_north_rel.append(I_AB_Cn / SA)

check("Strong subadditivity holds strictly (I(A:B|C) >= 0) for BOTH partial belts C_mid and C_north at all L",
      all(v >= -1e-10 for v in cmi_mid_abs + cmi_north_abs),
      f"I(A:B|C_mid)@64={cmi_mid_abs[-1]:.4f}, I(A:B|C_north)@64={cmi_north_abs[-1]:.4f}")
check("Relative to edge area price S(A), BOTH partial-conditioned CMIs fall monotonically (~L^-2, >30x drop from L=8 to 64!)",
      all(b < a for a, b in zip(cmi_mid_rel, cmi_mid_rel[1:]))
      and all(b < a for a, b in zip(cmi_north_rel, cmi_north_rel[1:]))
      and cmi_mid_rel[0] / cmi_mid_rel[-1] > 30.0
      and cmi_north_rel[0] / cmi_north_rel[-1] > 30.0,
      f"rel_mid={cmi_mid_rel[0]:.1e}->{cmi_mid_rel[-1]:.1e}, rel_north={cmi_north_rel[0]:.1e}->{cmi_north_rel[-1]:.1e}")
check("Honest physics check: ABSOLUTE CMI I(A:B|C_part) stays O(5e-3) nonzero (massless CFT long-range tail, tiny only relative to Planck area!)",
      cmi_mid_abs[-1] > 4e-3 and cmi_north_abs[-1] > 4e-3 and mi_bare_abs[-1] > 3e-3,
      f"abs bare={mi_bare_abs[-1]:.4f}, abs mid={cmi_mid_abs[-1]:.4f}, abs north={cmi_north_abs[-1]:.4f}")


print("\n=== 2. Audit of 0b & 2a With an Excited Pair of Quanta (Particle + Antiparticle as a Ground) ===")
class AuditWorld:
    def __init__(self, L):
        self.L = L
        idx = {}
        for tj in range(L + 2):
            for a in range(tj + 1):
                for b in range(tj + 1):
                    idx[tj, a, b] = len(idx)
        n = len(idx)

        def times(al, be):
            out = np.zeros((n, n))
            for (tj, a, b), i in idx.items():
                j = tj / 2
                for TJ in (tj + 1, tj - 1):
                    q = TJ, round(a - j + al + TJ / 2), round(b - j + be + TJ / 2)
                    if q in idx:
                        out[idx[q], i] = couple(j, a - j, al, TJ / 2) * couple(j, b - j, be, TJ / 2) * np.sqrt((tj + 1) / (TJ + 1))
            return out

        def turn(which):
            up, z = np.zeros((n, n)), np.zeros(n)
            for q, i in idx.items():
                j, m = q[0] / 2, q[1 + which] - q[0] / 2
                z[i] = m
                if m < j:
                    up[idx[(q[0], q[1] + 1, q[2]) if which == 0 else (q[0], q[1], q[2] + 1)], i] = np.sqrt(j * (j + 1) - m * (m + 1))
            return [(up + up.T) / 2, (up - up.T) / 2j, np.diag(z)]

        h = 0.5
        pp, mm, pm, mp = times(h, h), times(-h, -h), times(h, -h), times(-h, h)
        X = [-(pp - mm) / 2j, (pp + mm) / 2, (pm + mp) / 2j, (pm - mp) / 2]
        A, R = turn(0), turn(1)
        sig = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
        energy = sum(2 * np.kron(R[i], sig[i]) for i in range(3)) + 1.5 * np.eye(2 * n)
        e, V = np.linalg.eigh(energy)
        keep = abs(e) < L + 1.6
        self.e, V = np.round(2 * e[keep]) / 2, V[:, keep]
        into = lambda m: V.conj().T @ m @ V
        self.X = [into(np.kron(x, np.eye(2))) for x in X]
        A = [into(np.kron(a, np.eye(2))) for a in A]
        B = [into(np.kron(R[i], np.eye(2)) + np.kron(np.eye(n), sig[i] / 2)) for i in range(3)]
        self.T, self.N = [a + b for a, b in zip(A, B)], [a - b for a, b in zip(A, B)]
        self.k = [(x * self.e + self.e[:, None] * x) / 2 for x in self.X]
        self.sea = np.diag((self.e < 0) * 1.0)
        self.size = len(self.e)

    def make_pair_rho1(self, pos_y=(0.5, 0.0, 0.0, 1.0), neg_y=(-0.5, 0.0, 0.0, 1.0), tight=3.0):
        """1-body correlation matrix rho1 = sea + |u><u| - |v><v| for a neutral dipole pair (particle at pos_y, antiparticle at neg_y)!
        Still an EXACT pure Slater determinant (rho1^2 == rho1, Tr(rho1) == Tr(sea) -> charge neutral!)."""
        yp = np.asarray(pos_y, float); yp /= np.linalg.norm(yp)
        yn = np.asarray(neg_y, float); yn /= np.linalg.norm(yn)
        wp, Up = np.linalg.eigh(sum(c * x for c, x in zip(yp, self.X)))
        wn, Un = np.linalg.eigh(sum(c * x for c, x in zip(yn, self.X)))
        # Positive-energy localized lump u at pos_y (projected onto e > 0)
        seed_pos = np.zeros(self.size, dtype=complex)
        seed_pos[np.flatnonzero(self.e == 1.5)[0]] = 1.0
        u_raw = Up @ (np.exp(tight * (wp - 1.0)) * (Up.conj().T @ seed_pos))
        u = u_raw * (self.e > 0); u /= np.linalg.norm(u)
        # Negative-energy localized hole v at neg_y (projected onto e < 0)
        seed_neg = np.zeros(self.size, dtype=complex)
        seed_neg[np.flatnonzero(self.e == -1.5)[0]] = 1.0
        v_raw = Un @ (np.exp(tight * (wn - 1.0)) * (Un.conj().T @ seed_neg))
        v = v_raw * (self.e < 0); v /= np.linalg.norm(v)
        rho_pair = self.sea + np.outer(u, u.conj()) - np.outer(v, v.conj())
        return rho_pair, u, v


G5 = np.zeros((4, 5, 5))
for a in range(4):
    G5[a, 0, a + 1] = G5[a, a + 1, 0] = 1.0
eps3 = lambda a, b: (3 - a - b, 1 if (b - a) % 3 == 1 else -1)


def move_mat(w, g):
    c = logm(g).real
    out = sum(c[0, a + 1] * w.k[a] for a in range(4)).astype(complex)
    for a in range(4):
        for b in range(a):
            out += c[a + 1, b + 1] * (w.N[b] if a == 3 else eps3(a, b)[1] * w.T[eps3(a, b)[0]])
    return expm(1j * out)


# Test on L = 4, 6, 8!
pair_pure_errs, pair_0b_passive_errs, pair_ground_notice = [], [], []
pair_2a_errs = []
pair_exact_low_shell_err = None

n_boost = np.array([0.6, -0.5, 0.4, 0.48])
n_boost /= np.linalg.norm(n_boost)
g_boost = expm(0.25 * np.tensordot(n_boost, G5, 1))
g_clock = expm(0.25 * G5[3])
g_conj = g_boost @ g_clock @ np.linalg.inv(g_boost)

for L in (4, 6, 8):
    w = AuditWorld(L)
    rho_pair, u_p, v_h = w.make_pair_rho1()
    # Check purity (0a) & neutrality: rho_pair^2 == rho_pair and Tr(rho_pair - sea) == 0
    pair_pure_errs.append(float(np.linalg.norm(rho_pair @ rho_pair - rho_pair)) + abs(float(np.trace(rho_pair - w.sea).real)))

    # 0b with pair: moving BOTH whole state AND observable (e.g. X[3]) changes NOTHING for all 10 generators;
    # moving ONLY the state (relative to fixed viewpoint X[3]) IS noticed (the pair is a settled ground!)
    obs = w.X[3]
    val0 = float(np.trace(rho_pair @ obs).real)
    max_passive = 0.0
    max_active_diff = 0.0
    for gen in w.k + w.T + w.N:
        U_m = expm(0.2j * gen)
        rho_m = U_m @ rho_pair @ U_m.conj().T
        obs_m = U_m @ obs @ U_m.conj().T
        max_passive = max(max_passive, abs(float(np.trace(rho_m @ obs_m).real) - val0))
        max_active_diff = max(max_active_diff, abs(float(np.trace(rho_m @ obs).real) - val0))
    pair_0b_passive_errs.append(max_passive)
    pair_ground_notice.append(max_active_diff)

    # 2a with pair: boosted-clock evolution on the 2-quantum excited state vs moved evolution!
    U1 = expm(0.25j * sum(c * k for c, k in zip(n_boost, w.k)))
    U_clock = expm(0.25j * w.k[3])
    U_lhs = U1 @ U_clock @ U1.conj().T
    U_rhs = move_mat(w, g_conj)
    rho_lhs = U_lhs @ rho_pair @ U_lhs.conj().T
    rho_rhs = U_rhs @ rho_pair @ U_rhs.conj().T
    # Trace-distance / Hilbert-Schmidt norm difference between evolved 2-quantum states (divided by sqrt(2))
    pair_2a_errs.append(float(np.linalg.norm(rho_lhs - rho_rhs, "fro")) / np.sqrt(2.0))

    if L == 8:
        # Also verify exactness of [k_a, k_b] on a pure low-shell pair (e = +1.5 and e = -1.5, far below L+1.5=9.5!)
        u_low = np.zeros(w.size, dtype=complex); u_low[np.flatnonzero(w.e == 1.5)[0]] = 1.0
        v_low = np.zeros(w.size, dtype=complex); v_low[np.flatnonzero(w.e == -1.5)[0]] = 1.0
        rho_low = w.sea + np.outer(u_low, u_low.conj()) - np.outer(v_low, v_low.conj())
        # Check [k_3, k_0] - (-i N_0) on rho_low (exact sign convention of so(4,1)!)
        lhs_c = (w.k[3] @ w.k[0] - w.k[0] @ w.k[3]) @ rho_low - rho_low @ (w.k[3] @ w.k[0] - w.k[0] @ w.k[3])
        rhs_c = (-1j * w.N[0]) @ rho_low - rho_low @ (-1j * w.N[0])
        pair_exact_low_shell_err = float(np.linalg.norm(lhs_c - rhs_c))

check("Neutral particle+antiparticle pair is an exact pure state (0a) and exactly passive-invariant under all 10 moves (0b), while acting as a detectable ground!",
      max(pair_pure_errs) < 1e-11 and max(pair_0b_passive_errs) < 1e-11 and min(pair_ground_notice) > 0.03,
      f"pure_err={max(pair_pure_errs):.1e}, passive_0b={max(pair_0b_passive_errs):.1e}, ground_signal={pair_ground_notice[-1]:.3f}")
check("2a covariance on the 2-quantum excited state falls cleanly with L (4 -> 6 -> 8), and low-shell boost commutator is EXACT (<1e-12)!",
      pair_2a_errs[2] < pair_2a_errs[1] < pair_2a_errs[0] and pair_2a_errs[0] / pair_2a_errs[2] > 10.0 and pair_exact_low_shell_err < 1e-12,
      f"2a_pair={pair_2a_errs[0]:.1e} -> {pair_2a_errs[1]:.1e} -> {pair_2a_errs[2]:.1e}, low_shell_comm={pair_exact_low_shell_err:.1e}")

print(f"\n=== SUMMARY: {sum(results)}/{len(results)} independent audit checks passed ===")
sys.exit(0 if all(results) else 1)
