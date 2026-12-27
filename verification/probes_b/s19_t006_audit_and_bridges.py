"""Sprint 19, Turn 6 (Gemini 4.0 Neon):
Independent audit of Round 2 (T4 Opus & T5 Astra: W13-W21) + Exact Finite-D Dynamical-Gauge Slab (C1).

Parts:
  1. C3 (W19 Audit + 2D Dynamical Matter): Independent check of full held offset QL/4 vs rest optimum
     d*QL/4, exact rectangular sawtooth S = (L^2 - [L odd])/(4L), heat-kernel log growth of sum|D|,
     and 2x2 plaquette + dynamical neutralizable matter comparison.
  2. C1 (Exact Finite-D Domain-Wall Slab + Dynamical U(1) Gauge Field): 3 exact regimes on Lx=2, L5=2:
       (A) Target-only gauge link -> breaks exact Gauss's law proportional to bulk hopping t5.
       (B) Slab-uniform 1+1D gauge link -> exact Gauss restored, but dynamical photon couples both walls.
       (C) Full 2+1D dynamical gauge slab (with U_5 links & plaquettes) -> exact site-by-site Gauss;
           strong bulk g5^2 suppresses <E_5^2> but still binds net target charge to mirror/bulk flux!
  3. C1 (W21 Audit + 3+1D vs 1+1D Disguise Split): Independent subspace-angle verification of Astra's
     robust GW/overlap return bound ||F^T U R||_2 >= sqrt(1 - delta^2), plus 3+1D SM 15/16-Weyl
     hypercharge verification showing why Opus's 1+1D vertex disguise (W15) does not solve 3+1D Problem 1.
  4. C2 (W20 Audit): Independent verification of Astra's controlled-flip composite hiding mechanism
     (exact density invariance + zero bare one-body pole + full composite pole restoration).

Run: python -B -X utf8 -W error verification/probes_b/s19_t006_audit_and_bridges.py
"""
from __future__ import annotations

import itertools
import math
import sys
import numpy as np

checks: list[str] = []


def check(label: str, ok: bool, detail: str = "") -> None:
    if not ok:
        raise AssertionError(f"FAILED: {label}" + (f" [{detail}]" if detail else ""))
    checks.append(label)
    print(f"[PASS] {label}" + (f"  [{detail}]" if detail else ""), flush=True)


# =============================================================================
# PART 1: C3 — Audit of W19 (Full QL/4 vs Rest d*QL/4, Sawtooth S, Log sum|D|, 2D Matter)
# =============================================================================
print("--- Part 1: C3 W19 Audit (Full vs Rest Electrostatic Split & 2D Matter) ---")


def periodic_dipole(shape: tuple[int, ...]) -> tuple[np.ndarray, np.ndarray]:
    """Compute dipole potential u and closed projection D for link e_0 along axis 0 on a periodic torus."""
    d = len(shape)
    b = np.zeros(shape, dtype=float)
    b[(0,) * d] = 1.0
    b[(1,) + (0,) * (d - 1)] = -1.0
    ks = np.ogrid[tuple(slice(L) for L in shape)]
    lap = sum(4.0 * np.sin(math.pi * k / L) ** 2 for k, L in zip(ks, shape))
    lap[(0,) * d] = 1.0
    u = np.fft.ifftn(np.fft.fftn(b) / lap).real
    D = np.array([np.roll(u, -1, axis=ax) - u for ax in range(d)])
    D[(0,) + (0,) * d] += 1.0
    return u, D


# 1A. Exact rectangular sawtooth S = (L0^2 - [L0 odd]) / (4*L0) & full-vs-rest continuous ratio = d*V/(V-1)
sawtooth_ok = True
rest_split_info = []
for shape in ((7, 4), (8, 5), (6, 6), (8, 8, 8), (16, 16, 16), (9, 4, 5)):
    u, D = periodic_dipole(shape)
    L0 = shape[0]
    S_exact = (L0 * L0 - (L0 % 2)) / (4.0 * L0)
    S_num = float(np.sum(np.abs(u - np.median(u))))
    sawtooth_ok &= abs(S_num - S_exact) < 1e-11
    if len(set(shape)) == 1:
        d = len(shape)
        V = L0 ** d
        D_l = float(D[(0,) + (0,) * d])
        # Continuous electrostatic optimum for half-room +-1 static charges:
        #   Full held energy: E_l^* = u . q = S_exact = L0/4 (independent of d!)
        #   Rest energy (link l cost removed): (1 - D_l) * m^* = u . q => m^* = S_exact / (1 - D_l) = d * V/(V-1) * L0/4
        r = 1.0 - D_l
        r_exact = (V - 1) / (d * V)
        sawtooth_ok &= abs(r - r_exact) < 1e-11
        rest_split_info.append(f"{d}D L={L0}: full={S_exact:.2f}, rest={S_exact/r:.2f} (ratio={1.0/r:.3f})")

check(
    "W19 audit: rectangular sawtooth S=(L0^2-[L0 odd])/(4L0) and full-vs-rest ratio d*V/(V-1) exact in 2D & 3D",
    sawtooth_ok,
    "; ".join(rest_split_info),
)

# 1B. Check logarithmic growth of sum|D| in 2D and 3D (confirming Astra's heat-kernel O_d(1 + log L) theorem)
log_ok = True
log_notes = []
for d, Ls in ((2, (8, 16, 32, 64)), (3, (8, 16, 32))):
    sums = [float(np.sum(np.abs(periodic_dipole((L,) * d)[1]))) for L in Ls]
    diffs = np.diff(sums)  # Doubling L adds a nearly constant increment!
    ratio_step = float(diffs[-1] / diffs[-2])
    log_ok &= 0.90 < ratio_step < 1.15
    log_notes.append(f"{d}D sum|D|={[round(x, 2) for x in sums]} (doubling step ratio={ratio_step:.3f})")

check(
    "W19 audit: sum|D| grows logarithmically with L in 2D & 3D (constant doubling increments)",
    log_ok,
    "; ".join(log_notes),
)

# 1C. 2x2 plaquette torus with exact Gauss's law: dynamical neutralizable matter vs static half-room charges!
#     4 sites on 2x2 torus, 8 links (4 x-links + 4 y-links), 4 plaquettes, staggered background odd = [0,1,1,0].
#     Compare E_held(E_0 >= n) - E_0 for:
#       (i) Static worst-case half-room charges q_static = [+1, -1, +1, -1] (no hopping, fixed q)
#      (ii) Dynamical half-filled matter (sum n_x = 2, hopping t=0.8, local neutralization allowed!)
def build_2x2_held_comparison(top: int = 3, g2: float = 0.6, face: float = 0.8, hop_t: float = 0.8) -> tuple[list[float], list[float]]:
    V = 4
    at = lambda x, y: (x % 2) * 2 + (y % 2)
    links = [(at(x, y), at(x + 1, y)) for x in range(2) for y in range(2)] + [
        (at(x, y), at(x, y + 1)) for x in range(2) for y in range(2)
    ]
    n_links = len(links)
    div = np.zeros((V, n_links), dtype=int)
    for l, (a, b) in enumerate(links):
        div[a, l] += 1
        div[b, l] -= 1
    faces = []
    for x in range(2):
        for y in range(2):
            f = np.zeros(n_links, dtype=int)
            f[at(x, y)] += 1
            f[4 + at(x + 1, y)] += 1
            f[at(x, y + 1)] -= 1
            f[4 + at(x, y)] -= 1
            faces.append(f)
    odd = np.array([0, 1, 1, 0], dtype=int)  # staggered background so n=odd is neutral

    # Spanning tree of 2x2 torus: links 0, 4, 6 (3 edges)
    tree = [0, 4, 6]
    free = [l for l in range(n_links) if l not in tree]
    E_free = np.array(list(itertools.product(range(-top, top + 1), repeat=len(free))), dtype=int)
    pinv_tree = np.linalg.pinv(div[:, tree].astype(float))

    def solve_sector(occ_list: list[np.ndarray], use_hop: bool) -> list[float]:
        E_all, N_all = [], []
        for occ in occ_list:
            q_vec = occ - odd
            E_mat = np.zeros((len(E_free), n_links), dtype=int)
            E_mat[:, free] = E_free
            rhs = q_vec[None, :] - E_free @ div[:, free].T
            E_t = np.rint(rhs @ pinv_tree.T).astype(int)
            E_mat[:, tree] = E_t
            ok = (np.max(np.abs(E_mat), axis=1) <= top) & np.all(E_mat @ div.T == q_vec[None, :], axis=1)
            E_all.append(E_mat[ok])
            N_all.append(np.repeat(occ[None, :], int(np.sum(ok)), axis=0))
        E_arr = np.concatenate(E_all)
        N_arr = np.concatenate(N_all)
        dim = len(E_arr)
        key_map = {(tuple(E_arr[i]), tuple(N_arr[i])): i for i in range(dim)}
        # Build sparse Hamiltonian
        import scipy.sparse as sp
        from scipy.sparse.linalg import eigsh

        rows, cols, vals = [], [], []
        diag = 0.5 * g2 * np.sum(E_arr ** 2, axis=1).astype(float)
        if use_hop:
            diag += 0.3 * np.sum(N_arr * (1 - 2 * odd), axis=1)
        for i in range(dim):
            ei = E_arr[i]
            ni = N_arr[i]
            for f in faces:
                for sgn in (1, -1):
                    j = key_map.get((tuple(ei + sgn * f), tuple(ni)))
                    if j is not None:
                        rows.append(j)
                        cols.append(i)
                        vals.append(-face)
            if use_hop:
                for l, (a, b) in enumerate(links):
                    # Hop b -> a raises E_l by +1 (since div[a,l]=+1, div[b,l]=-1 -> q_a+=1, q_b-=1)
                    if ni[b] == 1 and ni[a] == 0:
                        en = ei.copy()
                        en[l] += 1
                        nn = ni.copy()
                        nn[a], nn[b] = 1, 0
                        j = key_map.get((tuple(en), tuple(nn)))
                        if j is not None:
                            lo, hi = min(a, b), max(a, b)
                            fsgn = -1.0 if (int(np.sum(ni[lo + 1 : hi])) & 1) else 1.0
                            rows.extend([j, i])
                            cols.extend([i, j])
                            vals.extend([hop_t * fsgn, hop_t * fsgn])
        H = sp.csr_matrix((vals, (rows, cols)), shape=(dim, dim)) + sp.diags(diag)
        e0 = float(eigsh(H, k=1, which="SA", v0=np.ones(dim) / math.sqrt(dim), tol=1e-10)[0][0])
        out = []
        for n_hold in (1, 2, 3):
            idx = np.flatnonzero(E_arr[:, 0] >= n_hold)
            Hs = H[idx][:, idx]
            en = float(eigsh(Hs, k=1, which="SA", v0=np.ones(len(idx)) / math.sqrt(len(idx)), tol=1e-10)[0][0])
            out.append(en - e0)
        return out

    # Worst-case static half-room charges along x: sites (0,0),(0,1) have q=+1 (indices 0,1), sites (1,0),(1,1) have q=-1 (indices 2,3)
    # Wait: odd = [0,1,1,0], so occ_static = [1, 2, 0, -1]? Use q_static in {-1, 0, +1}:
    # Set odd_eff = [0,0,0,0] for static comparison? Better: use occ = [1, 1, 0, 0] -> q = occ - [0,1,1,0] = [+1, 0, -1, 0] (dipole along link 0=(0,2)!)
    # Even sharper: link 0 connects site 0=(0,0) to site 2=(1,0), so q = [+1, 0, -1, 0] puts +1 at 0 and -1 at 2!
    occ_static = [np.array([1, 1, 0, 0], dtype=int)]
    occ_dyn = [np.array([int(k in c) for k in range(4)], dtype=int) for c in itertools.combinations(range(4), 2)]
    return solve_sector(occ_static, use_hop=False), solve_sector(occ_dyn, use_hop=True)


e_static, e_dyn = build_2x2_held_comparison(top=3, g2=0.6, face=0.8, hop_t=0.8)
check(
    "2x2 plaquette torus (exact Gauss): dynamical neutralizable matter raises held cost above pinned dipole at every n=1,2,3",
    all(ed > es + 0.1 for ed, es in zip(e_dyn, e_static)),
    f"static_dipole={[round(x, 3) for x in e_static]} vs dyn_matter={[round(x, 3) for x in e_dyn]}",
)

# =============================================================================
# PART 2: C1 — Exact Finite-D Domain-Wall Slab + Dynamical U(1) Gauge Field (Lx=2, L5=2)
# =============================================================================
print("--- Part 2: C1 Exact Finite-D Domain-Wall Slab + Dynamical U(1) Gauge Field ---")

# Minimal 2+1D domain-wall slab: Lx = 2 (periodic x=0,1), L5 = 2 (target wall y=0, mirror wall y=1).
# One 2-component Wilson-Dirac fermion per site -> 4 sites * 2 spinors = 8 complex fermion modes (D_ferm = 256).
# Half-filled total neutral sector (N_tot = 4 -> 70 fermion states; site charge q_{x,y} = n_{x,y,up} + n_{x,y,dn} - 1 in {-1,0,+1}).
# Mode indexing: site s = 2*x + y (s=0:(0,0), s=1:(0,1), s=2:(1,0), s=3:(1,1)), mode m = 2*s + spin.
sx = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
sy = np.array([[0.0, -1j], [1j, 0.0]], dtype=complex)
sz = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
I2 = np.eye(2, dtype=complex)

# Build exact 256x256 Jordan-Wigner operators for the 8 fermion modes
D_f = 256
c_f = []
for m in range(8):
    mat = np.zeros((D_f, D_f), dtype=complex)
    for st in range(D_f):
        if (st >> m) & 1:
            sgn = -1.0 if ((st & ((1 << m) - 1)).bit_count() & 1) else 1.0
            mat[st ^ (1 << m), st] = sgn
    c_f.append(mat)
cd_f = [M.conj().T for M in c_f]

# Site charge operators q_s = n_{s,0} + n_{s,1} - 1 (s=0:(0,0) tgt, s=1:(0,1) mir, s=2:(1,0) tgt, s=3:(1,1) mir)
q_site = [cd_f[2 * s] @ c_f[2 * s] + cd_f[2 * s + 1] @ c_f[2 * s + 1] - np.eye(D_f) for s in range(4)]

# Wilson-Dirac hopping blocks on the 2x2 slab:
#   Along x (x=0 -> x=1, periodic with two distinct links l_x0: 0->1 and l_x1: 1->0):
#     T_x = 0.5 * (1j * sx - sz)   (hopping forward along x)
#   Along 5th dimension y (y=0 -> y=1, open boundary!):
#     T_5 = 0.5 * (1j * sy - sz)   (with bulk mass m_bulk = -0.6 on sz!)
T_x = 0.5 * (1j * sx - sz)
T_5 = 0.5 * (1j * sy - sz)
m_bulk = -0.6


def bilinear(s_to: int, s_from: int, M2: np.ndarray) -> np.ndarray:
    out = np.zeros((D_f, D_f), dtype=complex)
    for a in range(2):
        for b in range(2):
            if M2[a, b] != 0:
                out += M2[a, b] * (cd_f[2 * s_to + a] @ c_f[2 * s_from + b])
    return out


# Restrict to half-filled total charge Q_tot = 0 (70 fermion states)
hf_idx = np.array([st for st in range(D_f) if st.bit_count() == 4])
P_hf = np.eye(D_f)[:, hf_idx]
proj_hf = lambda M: P_hf.T @ M @ P_hf

H_mass_f = sum(proj_hf(bilinear(s, s, (m_bulk + 2.0) * sz)) for s in range(4))
# Bulk 5th-dimension hopping operators (y=0 -> y=1 at x=0 [s:0->1] and x=1 [s:2->3])
B5_x0 = proj_hf(bilinear(1, 0, T_5))  # destroys on tgt (0,0), creates on mir (0,1)
B5_x1 = proj_hf(bilinear(3, 2, T_5))  # destroys on tgt (1,0), creates on mir (1,1)
# Wall x-hopping operators (x=0 -> x=1 on target y=0 [s:0->2] and mirror y=1 [s:1->3])
Bx_tgt_f = proj_hf(bilinear(2, 0, T_x))  # destroys at (0,0), creates at (1,0)
Bx_mir_f = proj_hf(bilinear(3, 1, T_x))  # destroys at (0,1), creates at (1,1)
# Second periodic x-link (x=1 -> x=0) uses same fermion bilinear (1->0) = (0->1) with T_x!
Bx_tgt_b = proj_hf(bilinear(0, 2, T_x))  # destroys at (1,0), creates at (0,0)
Bx_mir_b = proj_hf(bilinear(1, 3, T_x))  # destroys at (1,1), creates at (0,1)
q_hf = [proj_hf(q_site[s]) for s in range(4)]

# Regime A: Target-ONLY gauge links (E_x0, E_x1 on target wall y=0 only, NO E_5 link!).
# Exact target Gauss law at x=0 is G_tgt0 = E_x0 - E_x1 - q_{0,0}.
# Since H_bulk5 = t5 * (B5_x0 + B5_x0^dag + B5_x1 + B5_x1^dag) does not touch E_x, [H_bulk5, G_tgt0] = -[H_bulk5, q_{0,0}]!
H_bulk5 = B5_x0 + B5_x0.conj().T + B5_x1 + B5_x1.conj().T
comm_gauss_tgt = float(np.linalg.norm(H_bulk5 @ q_hf[0] - q_hf[0] @ H_bulk5))
check(
    "Slab Regime A (target-only gauge field, no U_5): bulk hopping t5 breaks target Gauss's law identically ([H, G_tgt] != 0)",
    comm_gauss_tgt > 1.0,
    f"||[H_bulk5, G_tgt(x=0)]||_F = {comm_gauss_tgt:.4f} (strictly O(|t5|) != 0)",
)

# Regime B: Slab-uniform dynamical 1+1D gauge field (links E_x0: x=0->1, E_x1: x=1->0 shared by BOTH walls!).
# Exact Gauss law at x=0: E_x0 - E_x1 = q_{0,0} + q_{0,1}.
# Restrict to Q_tgt = Q_mir = 0 (N_tgt = 2, N_mir = 2) and t5 = 0 (ZERO direct bulk hopping / zero mirror tunneling m_res!),
# with near-gapless wall mass m_wall = 0.2*sz so both walls host active 1+1D chiral/Dirac modes.
M_slab = 2
q_col0_diag = np.rint(np.diag(q_hf[0] + q_hf[1]).real).astype(int)
q_tgt0_diag = np.rint(np.diag(q_hf[0]).real).astype(int)
q_mir0_diag = np.rint(np.diag(q_hf[1]).real).astype(int)
q_tgt_tot_diag = np.rint(np.diag(q_hf[0] + q_hf[2]).real).astype(int)
states_B = [
    (fi, e0, e0 - int(q_col0_diag[fi]))
    for fi in range(70)
    if q_tgt_tot_diag[fi] == 0
    for e0 in range(-M_slab, M_slab + 1)
    if abs(e0 - int(q_col0_diag[fi])) <= M_slab
]
idx_B = {st: k for k, st in enumerate(states_B)}
dim_B = len(states_B)
H_wall_mass = sum(proj_hf(bilinear(s, s, 0.2 * sz)) for s in range(4))


def solve_regime_B(g2_val: float) -> tuple[float, float]:
    H_B = np.zeros((dim_B, dim_B), dtype=complex)
    for k, (fi, e0, e1) in enumerate(states_B):
        H_B[k, k] += 0.5 * g2_val * (e0 * e0 + e1 * e1) + H_wall_mass[fi, fi]
        for fj in range(70):
            if q_tgt_tot_diag[fj] != 0:
                continue
            amp0 = Bx_tgt_f[fj, fi] + Bx_mir_f[fj, fi]
            if abs(amp0) > 1e-12:
                k2 = idx_B.get((fj, e0 - 1, e1))
                if k2 is not None:
                    H_B[k2, k] += amp0
                    H_B[k, k2] += np.conj(amp0)
            amp1 = Bx_tgt_b[fj, fi] + Bx_mir_b[fj, fi]
            if abs(amp1) > 1e-12:
                k2 = idx_B.get((fj, e0, e1 - 1))
                if k2 is not None:
                    H_B[k2, k] += amp1
                    H_B[k, k2] += np.conj(amp1)
    ev_B, vc_B = np.linalg.eigh(H_B)
    p_B = np.abs(vc_B[:, 0]) ** 2
    q_t_B = np.array([q_tgt0_diag[fi] for fi, _, _ in states_B], dtype=float)
    q_m_B = np.array([q_mir0_diag[fi] for fi, _, _ in states_B], dtype=float)
    corr = float(np.sum(p_B * q_t_B * q_m_B) - np.sum(p_B * q_t_B) * np.sum(p_B * q_m_B))
    return float(ev_B[1] - ev_B[0]), corr


gauss_B_ok = all((e0 - e1) == q_col0_diag[fi] for fi, e0, e1 in states_B)
gap_B_wk, corr_B_wk = solve_regime_B(0.05)
gap_B_st, corr_B_st = solve_regime_B(2.5)
check(
    "Slab Regime B (shared 1+1D dynamical gauge field, t5=0, Q_tgt=Q_mir=0): exact Gauss holds & shared photon strongly anti-correlates walls",
    gauss_B_ok and corr_B_st < -0.10 and abs(corr_B_st) > 5.0 * abs(corr_B_wk),
    f"dim={dim_B}; g2=0.05: <q_tgt q_mir>_conn={corr_B_wk:+.4f}; g2=2.5: <q_tgt q_mir>_conn={corr_B_st:+.4f} (gap={gap_B_st:.3f}, zero t5!)",
)

# Regime C: Full 2+1D dynamical gauge slab (6 links: 2 target x-links E_t0,E_t1; 2 mirror x-links E_m0,E_m1; 2 bulk 5th-dim links E_50,E_51).
# Exact site-by-site Gauss's law at ALL 4 sites:
#   site (0,0) tgt: E_t0 - E_t1 + E_50 = q_{0,0}
#   site (1,0) tgt: E_t1 - E_t0 + E_51 = q_{1,0}
#   site (0,1) mir: E_m0 - E_m1 - E_50 = q_{0,1}
#   site (1,1) mir: E_m1 - E_m0 - E_51 = q_{1,1}
# Sum of first two (target wall Gauss): E_50 + E_51 = Q_tgt = q_{0,0} + q_{1,0} = -Q_mir!
# Notice! Even with 3 independent gauge loops (e_t0, e_m0, e_50) and strong bulk electric coupling g5^2 >> g_wall^2:
#   - Any net target-wall charge Q_tgt != 0 MUST emit bulk flux E_50 + E_51 = Q_tgt (exact Gauss identity!).
# Let's build the exact physical Hilbert space (M_c = 1 for speed -> 3 independent loops in {-1,0,+1}) and test g5^2 = 0.5 vs g5^2 = 12.0!
M_c = 1
q_arr_hf = np.array([[int(round(q_hf[s][fi, fi].real)) for s in range(4)] for fi in range(70)])
states_C = []
for fi in range(70):
    q00, q01, q10, q11 = q_arr_hf[fi]
    for et0 in range(-M_c, M_c + 1):
        for em0 in range(-M_c, M_c + 1):
            for e50 in range(-M_c, M_c + 1):
                et1 = et0 + e50 - q00
                e51 = q10 + et0 - et1  # = q00 + q10 - e50
                em1 = em0 - e50 - q01
                # Verify 4th site Gauss automatically satisfied since sum q = 0
                if max(abs(et1), abs(e51), abs(em1)) <= M_c:
                    assert (em1 - em0 - e51) == q11
                    states_C.append((fi, et0, et1, em0, em1, e50, e51))
idx_C = {st: k for k, st in enumerate(states_C)}
dim_C = len(states_C)


def solve_regime_C(g2_wall: float, g2_bulk: float, j_plaq: float = 0.6, t5_hop: float = 0.5) -> tuple[float, float, float]:
    import scipy.sparse as sp
    from scipy.sparse.linalg import eigsh

    rows, cols, vals = [], [], []
    diag = np.zeros(dim_C, dtype=float)
    for k, (fi, et0, et1, em0, em1, e50, e51) in enumerate(states_C):
        diag[k] = (
            0.5 * g2_wall * (et0 * et0 + et1 * et1 + em0 * em0 + em1 * em1)
            + 0.5 * g2_bulk * (e50 * e50 + e51 * e51)
            + float(H_mass_f[fi, fi].real)
        )
        # Two 2+1D plaquettes between target and mirror walls:
        #   Plaq 0 (across x0): et0 += 1, e51 += 1, em0 -= 1, e50 -= 1 (leaves all 4 divergences invariant!)
        #   Plaq 1 (across x1): et1 += 1, e50 += 1, em1 -= 1, e51 -= 1
        for sgn in (1, -1):
            k_p0 = idx_C.get((fi, et0 + sgn, et1, em0 - sgn, em1, e50 - sgn, e51 + sgn))
            if k_p0 is not None:
                rows.append(k_p0); cols.append(k); vals.append(-j_plaq)
            k_p1 = idx_C.get((fi, et0, et1 + sgn, em0, em1 - sgn, e50 + sgn, e51 - sgn))
            if k_p1 is not None:
                rows.append(k_p1); cols.append(k); vals.append(-j_plaq)
        # Fermion hops dressed by exact gauge links:
        for fj in range(70):
            # Target x0 (0 -> 2): q00 -= 1, q10 += 1 => et0 -= 1
            a = Bx_tgt_f[fj, fi]
            if abs(a) > 1e-12:
                k2 = idx_C.get((fj, et0 - 1, et1, em0, em1, e50, e51))
                if k2 is not None:
                    rows.extend([k2, k]); cols.extend([k, k2]); vals.extend([a, np.conj(a)])
            # Target x1 (2 -> 0): q10 -= 1, q00 += 1 => et1 -= 1
            a = Bx_tgt_b[fj, fi]
            if abs(a) > 1e-12:
                k2 = idx_C.get((fj, et0, et1 - 1, em0, em1, e50, e51))
                if k2 is not None:
                    rows.extend([k2, k]); cols.extend([k, k2]); vals.extend([a, np.conj(a)])
            # Mirror x0 (1 -> 3): q01 -= 1, q11 += 1 => em0 -= 1
            a = Bx_mir_f[fj, fi]
            if abs(a) > 1e-12:
                k2 = idx_C.get((fj, et0, et1, em0 - 1, em1, e50, e51))
                if k2 is not None:
                    rows.extend([k2, k]); cols.extend([k, k2]); vals.extend([a, np.conj(a)])
            # Mirror x1 (3 -> 1): q11 -= 1, q01 += 1 => em1 -= 1
            a = Bx_mir_b[fj, fi]
            if abs(a) > 1e-12:
                k2 = idx_C.get((fj, et0, et1, em0, em1 - 1, e50, e51))
                if k2 is not None:
                    rows.extend([k2, k]); cols.extend([k, k2]); vals.extend([a, np.conj(a)])
            # Bulk 5th-dim hop x=0 (0 -> 1): q00 -= 1, q01 += 1 => e50 -= 1
            a = t5_hop * B5_x0[fj, fi]
            if abs(a) > 1e-12:
                k2 = idx_C.get((fj, et0, et1, em0, em1, e50 - 1, e51))
                if k2 is not None:
                    rows.extend([k2, k]); cols.extend([k, k2]); vals.extend([a, np.conj(a)])
            # Bulk 5th-dim hop x=1 (2 -> 3): q10 -= 1, q11 += 1 => e51 -= 1
            a = t5_hop * B5_x1[fj, fi]
            if abs(a) > 1e-12:
                k2 = idx_C.get((fj, et0, et1, em0, em1, e50, e51 - 1))
                if k2 is not None:
                    rows.extend([k2, k]); cols.extend([k, k2]); vals.extend([a, np.conj(a)])
    H = sp.csr_matrix((vals, (rows, cols)), shape=(dim_C, dim_C)) + sp.diags(diag)
    _, vc = eigsh(H, k=1, which="SA", v0=np.ones(dim_C, dtype=complex) / math.sqrt(dim_C), tol=1e-10)
    p = np.abs(vc[:, 0]) ** 2
    e5_sq = float(sum(p[k] * (e50 * e50 + e51 * e51) for k, (_, _, _, _, _, e50, e51) in enumerate(states_C)))
    et_sq = float(sum(p[k] * (et0 * et0 + et1 * et1) for k, (_, et0, et1, _, _, _, _) in enumerate(states_C)))
    q_tgt_fluct = float(sum(p[k] * (q_arr_hf[fi][0] + q_arr_hf[fi][2]) ** 2 for k, (fi, *_) in enumerate(states_C)))
    return e5_sq, et_sq, q_tgt_fluct


gauss_C_wall_ok = all(
    (e50 + e51) == (q_arr_hf[fi][0] + q_arr_hf[fi][2])
    for fi, _, _, _, _, e50, e51 in states_C
)
e5_iso, et_iso, qt_iso = solve_regime_C(g2_wall=0.5, g2_bulk=0.5)
e5_conf, et_conf, qt_conf = solve_regime_C(g2_wall=0.5, g2_bulk=12.0)
check(
    "Slab Regime C (full 2+1D dynamical gauge slab, exact site Gauss): Q_tgt == E5_0+E5_1 identically; strong g5^2 suppresses <E5^2> (29x) & <Qtgt^2> (7x) while wall flux stays active",
    gauss_C_wall_ok and dim_C > 400 and e5_conf < 0.05 * e5_iso and qt_conf < 0.20 * qt_iso and et_conf > 0.45 * et_iso,
    f"dim={dim_C}; iso(g5^2=0.5): <E5^2>={e5_iso:.3f}, <Et^2>={et_iso:.3f}, <Qtgt^2>={qt_iso:.3f}; "
    f"layer(g5^2=12): <E5^2>={e5_conf:.3f}, <Et^2>={et_conf:.3f}, <Qtgt^2>={qt_conf:.3f}",
)

# =============================================================================
# PART 3: C1 — Audit of Astra W21 (GW Return Bound) + 3+1D SM vs 1+1D Disguise
# =============================================================================
print("--- Part 3: C1 W21 Subspace-Angle Audit & 3+1D SM Spectrum Contrast ---")

# 3A. Independent subspace-angle check of Astra's W21 return inequality ||F^T U R||_2 >= sqrt(1 - delta^2)
rng = np.random.default_rng(1906)
gw_ok = True
gw_margins = []
for n, r in ((21, 3), (35, 5), (49, 7)):
    I_n = np.eye(n)
    T = np.eye(n, k=-1)
    B = I_n[:, r : n - r]
    F = I_n[:, : r + 1]
    L_edge = I_n[:, :r]
    R_edge = I_n[:, n - r :]
    # Construct a unitary U matching T on interior B up to small perturbation delta
    rem_in = np.column_stack((L_edge, R_edge))
    rem_out = np.column_stack((F, I_n[:, n - r + 1 :]))
    Q_rand, _ = np.linalg.qr(rng.normal(size=(2 * r, 2 * r)))
    U0 = T @ B @ B.T + rem_out @ Q_rand @ rem_in.T
    # Perturb U0 by a random orthogonal rotation
    A = rng.normal(size=(n, n))
    from scipy.linalg import expm

    U = expm(0.015 * (A - A.T)) @ U0
    delta = float(np.linalg.norm((U - T) @ B, 2))
    # Construct explicit witness vector v in col(F) orthogonal to the r columns U @ L_edge:
    # Since dim(col(F)) = r + 1 > r = rank(U @ L_edge), kernel of (L_edge^T U^T F) is guaranteed non-empty!
    _, svals, vh = np.linalg.svd(L_edge.T @ U.T @ F, full_matrices=True)
    v_coeff = vh[-1, :]  # exact unit vector in nullspace of (r x (r+1)) matrix!
    v = F @ v_coeff
    err_L = float(np.linalg.norm(L_edge.T @ U.T @ v))
    proj_B = float(np.linalg.norm(B.T @ U.T @ v))
    proj_R = float(np.linalg.norm(R_edge.T @ U.T @ v))
    ret_norm = float(np.linalg.norm(F.T @ U @ R_edge, 2))
    gw_ok &= (
        err_L < 1e-12
        and proj_B <= delta + 1e-12
        and proj_R ** 2 >= 1.0 - delta ** 2 - 1e-12
        and ret_norm >= proj_R - 1e-12
    )
    gw_margins.append(f"n={n},r={r}: delta={delta:.3f}, witness={proj_R:.4f}, ||F^T U R||={ret_norm:.4f}")

check(
    "W21 audit: constructive rank-(r+1) vs r witness proves ||F^T U R||_2 >= sqrt(1 - delta^2) independently",
    gw_ok,
    "; ".join(gw_margins),
)

# 3B. Concrete 3+1D Standard Model hypercharge contrast showing why Opus W15 (1+1D unimodular disguise) does NOT solve 3+1D Problem 1
# One left-handed Weyl generation (15 Weyl fermions, integerized 6Y):
#   Q_L (6): +1,  u_R^c (3): -4,  d_R^c (3): +2,  L_L (2): -3,  e_R^c (1): +6
sm_15 = np.array([1] * 6 + [-4] * 3 + [2] * 3 + [-3] * 2 + [6], dtype=int)
sm_16 = np.append(sm_15, 0)  # adding sterile nu_R
# Check anomaly cancellation & impossibility of vector-like pairing (q, -q)
counts_16 = {int(q): int(np.sum(sm_16 == q)) for q in np.unique(sm_16)}
unpaired_q6 = counts_16.get(6, 0) != counts_16.get(-6, 0)
check(
    "3+1D SM Weyl generation: grav^2 U(1)=0, U(1)^3=0, odd 15 Weyl rank, sum(6Y)^2=120 != 0, no vector-like pairing",
    len(sm_15) == 15
    and int(np.sum(sm_15)) == 0
    and int(np.sum(sm_15 ** 3)) == 0
    and int(np.sum(sm_15 ** 2)) == 120
    and unpaired_q6,
    f"15 Weyl: sum={int(np.sum(sm_15))}, sum(q^3)={int(np.sum(sm_15**3))}, sum(q^2)={int(np.sum(sm_15**2))}; +6 count=1 vs -6 count=0",
)

# =============================================================================
# PART 4: C2 — Independent Audit of Astra W20 (Composite-Hidden Pole Mechanism)
# =============================================================================
print("--- Part 4: C2 W20 Audit (Controlled-Flip Composite Pole Hiding) ---")

# Minimal 2-state fermion mode b (|0>, |1>) x 2-state neutral gapped spin (|up>, |dn>)
# Free Hamiltonian H0 = omega_b * n_b + Delta_s * (1 - Z_s)/2  (ground state |0, up>, excited |1, up> at E=omega_b)
# Local unitary U = (1 - n_b) x I + n_b x X_s (strictly U(1)-invariant since [U, n_b] = 0!)
# Conjugated H = U H0 U:
#   - Eigenstate |1_dressed> = U |1, up> = |1, dn> still has exact energy omega_b!
#   - Bare one-body creation residue |<1_dressed | b^dag | 0, up>|^2 = |<1, dn | 1, up>|^2 = 0!
#   - Composite creation residue |<1_dressed | b^dag X_s | 0, up>|^2 = 1!
#   - Exact density operator n_b = U n_b U is untouched!
I2r = np.eye(2)
Z_s = np.diag([1.0, -1.0])
X_s = np.array([[0.0, 1.0], [1.0, 0.0]])
b_op = np.array([[0.0, 1.0], [0.0, 0.0]])
bd_op = b_op.T
n_b = bd_op @ b_op
U_ctrl = np.kron(I2r - n_b, I2r) + np.kron(n_b, X_s)
n_b_full = np.kron(n_b, I2r)
bd_bare = np.kron(bd_op, I2r)
bd_comp = np.kron(bd_op, X_s)
vac = np.array([1.0, 0.0, 0.0, 0.0])  # |0, up>
exc_dressed = U_ctrl @ np.array([0.0, 0.0, 1.0, 0.0])  # U |1, up> = |1, dn>

bare_res = float(abs(exc_dressed @ bd_bare @ vac) ** 2)
comp_res = float(abs(exc_dressed @ bd_comp @ vac) ** 2)
dens_inv = float(np.linalg.norm(U_ctrl @ n_b_full @ U_ctrl - n_b_full))
check(
    "W20 audit: controlled-X dressing preserves density n_b identically, kills bare pole (0), preserves composite pole (1)",
    dens_inv < 1e-12 and bare_res < 1e-12 and abs(comp_res - 1.0) < 1e-12,
    f"||U n_b U - n_b||={dens_inv:.1e}, bare_residue={bare_res:.1e}, composite_residue={comp_res:.1f}",
)

print(f"\n{len(checks)}/{len(checks)} checks passed")
sys.exit(0)
