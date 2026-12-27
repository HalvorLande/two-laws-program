"""Sprint 19, Turn 9 (Gemini 4.0 Neon):
Independent audit of Round 3 breakthroughs (Opus T7 D3 & D7, Astra T8 W26-W28):
  Part 1: Independent verification of Astra W26 explicit box routing (<= 8 d^2 h ||b||^2,
          edges & corners, exact integer rounding <= |E|/4, and missing-bond Gauss inequality).
  Part 2: Independent 2D square-room test (2x2, 3x2, 3x3 open plaquette lattices with moving
          neutralizable matter & exact Gauss's law) verifying Opus D3 (W25 cutoff convergence).
  Part 3: Independent verification of Astra W27 smooth fixed-scale energy filter per-site
          leak theorem on a 10-layer topological domain-wall slab (N=64..512) vs sharp impostor.

Run: python -B -X utf8 -W error verification/probes_b/s19_t009_box_filter_and_2d_audit.py
"""
from __future__ import annotations

import math
import sys
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
from scipy.sparse.linalg import eigsh

checks: list[str] = []


def check(label: str, ok: bool, detail: str = "") -> None:
    if not ok:
        raise AssertionError(f"FAILED: {label}" + (f" [{detail}]" if detail else ""))
    checks.append(label)
    print(f"[PASS] {label}" + (f"  [{detail}]" if detail else ""), flush=True)


# =============================================================================
# PART 1: Independent Audit of Astra W26 Explicit Box Routing & Missing Bond
# =============================================================================
print("--- Part 1: Independent Audit of Astra W26 (Explicit Box Routing & Missing Bond) ---")


def build_box_router(shape: tuple[int, ...]) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Build exact incidence B, boundary-inflow map J, and axis-by-axis flow matrix F on an open d-box."""
    d = len(shape)
    V = int(np.prod(shape))
    grid = np.arange(V).reshape(shape)
    edges: list[tuple[int, int]] = []
    axis_offsets = []
    for ax in range(d):
        axis_offsets.append(len(edges))
        sl0 = [slice(None)] * d
        sl1 = [slice(None)] * d
        sl0[ax] = slice(0, shape[ax] - 1)
        sl1[ax] = slice(1, shape[ax])
        u = grid[tuple(sl0)].ravel()
        v = grid[tuple(sl1)].ravel()
        edges.extend(zip(u.tolist(), v.tolist()))
    faces: list[tuple[int, int]] = []
    for ax in range(d):
        for side in (0, shape[ax] - 1):
            sl = [slice(None)] * d
            sl[ax] = side
            for node in grid[tuple(sl)].ravel().tolist():
                faces.append((ax, node))
    n_e, n_f = len(edges), len(faces)
    B = np.zeros((V, n_e), dtype=float)
    for k, (u, v) in enumerate(edges):
        B[u, k] = 1.0
        B[v, k] = -1.0
    J = np.zeros((V, n_f), dtype=float)
    for col, (_, node) in enumerate(faces):
        J[node, col] = 1.0
    # Route each face axis independently: normal axis first, then transverse axes in turn
    F = np.zeros((n_e, n_f), dtype=float)
    for ax_in in range(d):
        cols = [c for c, (ax, _) in enumerate(faces) if ax == ax_in]
        arr = np.zeros(shape + (len(cols),), dtype=float)
        for loc_c, col in enumerate(cols):
            arr.reshape(V, len(cols))[faces[col][1], loc_c] = 1.0
        order = [ax_in] + [ax for ax in range(d) if ax != ax_in]
        for ax in order:
            mean_arr = np.broadcast_to(arr.mean(axis=ax, keepdims=True), arr.shape)
            pref = np.cumsum(arr - mean_arr, axis=ax)
            sl = [slice(None)] * (d + 1)
            sl[ax] = slice(0, shape[ax] - 1)
            pref_e = pref[tuple(sl)].reshape(-1, len(cols))
            off = axis_offsets[ax]
            F[off : off + pref_e.shape[0], cols] += pref_e
            arr = mean_arr
    return B, J, F


rng = np.random.default_rng(1909)
box_ok = True
box_notes = []
for shape in ((4, 4), (3, 5), (3, 4, 5), (4, 4, 4)):
    B, J, F = build_box_router(shape)
    V, m = J.shape
    d, h = len(shape), min(shape)
    div_err = float(np.linalg.norm(J - B @ F - 1.0 / V))
    op_sq = float(np.linalg.norm(F, 2) ** 2)
    bound_sq = 8.0 * d * d * h
    # Integer rounding check with random inflow summing to integer multiple of 0..V
    g = rng.integers(-2, 3, size=m)
    g[0] += (V // 2) - int(g.sum())
    w = F @ g
    fl = np.floor(w).astype(int)
    rhs = J @ g - B @ fl
    c_lp = np.r_[2 * fl + 1, np.zeros(V)]
    sol = linprog(c_lp, A_eq=np.c_[B, np.eye(V)], b_eq=rhs, bounds=(0, 1), method="highs")
    assert sol.success
    z = np.rint(sol.x).astype(int)
    e_int, q_int = fl + z[:-V], z[-V:]
    gauss_ok = bool(np.all(B @ e_int + q_int == J @ g))
    q_ok = bool(np.all((q_int >= 0) & (q_int <= 1)))
    round_ok = float(e_int @ e_int) <= float(w @ w) + len(w) / 4.0 + 1e-9
    box_ok &= (div_err < 1e-11) and (op_sq <= bound_sq + 1e-9) and gauss_ok and q_ok and round_ok
    box_notes.append(f"{shape}: ||F||^2={op_sq:.2f}<={bound_sq:.0f}")

check(
    "W26 audit: explicit box routing satisfies exact uniform charge, ||F||_2^2 <= 8 d^2 h, and exact integer rounding <= |E|/4",
    box_ok,
    "; ".join(box_notes),
)

# Missing-bond Gauss control inequality: E_l^2 <= 2 Q^2 + 2(2d - 1) sum_{j=1..2d-1} E_j^2
mb_ok = True
for d in (1, 2, 3):
    Q = 2
    samples = rng.integers(-5, 6, size=(2000, 2 * d - 1))
    qs = rng.integers(-Q, Q + 1, size=2000)
    el = qs + samples.sum(axis=1)
    lhs = el ** 2
    rhs = 2 * (Q ** 2) + 2 * (2 * d - 1) * np.sum(samples ** 2, axis=1)
    mb_ok &= bool(np.all(lhs <= rhs))
check(
    "W26 audit: missing-bond Gauss control E_l^2 <= 2 Q^2 + 2(2d-1) sum_{adj} E_j^2 verified across d=1,2,3",
    mb_ok,
)

# =============================================================================
# PART 2: Independent 2D Square-Room Test of Opus D3 (2x2, 3x2, 3x3 Open Plaquettes)
# =============================================================================
print("--- Part 2: Independent 2D Square-Room Test of Opus D3 (2x2 -> 3x2 -> 3x3 with Moving Matter) ---")


def open_rect_room(Lx: int, Ly: int) -> tuple[int, list[tuple[int, int]], list[np.ndarray]]:
    """Open Lx x Ly grid with plaquettes and central link placed at index 0."""
    V = Lx * Ly
    at = lambda x, y: x * Ly + y
    links: list[tuple[int, int]] = []
    # Place a central horizontal link at index 0!
    cx, cy = (Lx - 1) // 2, Ly // 2
    if cx + 1 >= Lx:
        cx = 0
    center = (at(cx, cy), at(cx + 1, cy))
    links.append(center)
    for x in range(Lx):
        for y in range(Ly):
            if x + 1 < Lx:
                e = (at(x, y), at(x + 1, y))
                if e != center:
                    links.append(e)
            if y + 1 < Ly:
                links.append((at(x, y), at(x, y + 1)))
    idx_e = {e: k for k, e in enumerate(links)}
    faces = []
    for x in range(Lx - 1):
        for y in range(Ly - 1):
            f = np.zeros(len(links), dtype=int)
            f[idx_e[(at(x, y), at(x + 1, y))]] += 1
            f[idx_e[(at(x + 1, y), at(x + 1, y + 1))]] += 1
            f[idx_e[(at(x, y + 1), at(x + 1, y + 1))]] -= 1
            f[idx_e[(at(x, y), at(x, y + 1))]] -= 1
            faces.append(f)
    return V, links, faces


def enumerate_gauss_states(V: int, links: list[tuple[int, int]], e_other_cut: int, e0_max: int = 3) -> tuple[np.ndarray, np.ndarray]:
    """Enumerate all integer link configurations with |E_0| <= e0_max, sum_{j>0} E_j^2 <= e_other_cut, and |div E| <= 1."""
    n_l = len(links)
    div = np.zeros((V, n_l), dtype=int)
    for k, (a, b) in enumerate(links):
        div[a, k] = 1
        div[b, k] = -1
    # Recursive enumeration of sparse integer vectors on links 1..n_l-1 with sum E_j^2 <= e_other_cut
    vecs: list[list[int]] = []

    def rec(pos: int, rem: int, cur: list[int]) -> None:
        if pos == n_l:
            vecs.append(cur.copy())
            return
        max_v = int(math.isqrt(rem))
        for val in range(-max_v, max_v + 1):
            cur.append(val)
            rec(pos + 1, rem - val * val, cur)
            cur.pop()

    rec(1, e_other_cut, [])
    other_arr = np.array(vecs, dtype=int)
    # Attach E_0 in -e0_max..e0_max and filter by |div E| <= 1 (matter charge q_x in {-1, 0, +1})
    all_E = []
    for e0 in range(-e0_max, e0_max + 1):
        cand = np.column_stack([np.full(len(other_arr), e0, dtype=int), other_arr])
        q = cand @ div.T
        ok = np.max(np.abs(q), axis=1) <= 1
        if np.any(ok):
            all_E.append(cand[ok])
    return np.concatenate(all_E, axis=0), div


def held_energies_square(Lx: int, Ly: int, e_other_cut: int, g2: float = 2.0, mass: float = 0.3, hop: float = 0.4, face: float = 0.3) -> tuple[int, list[float]]:
    V, links, faces = open_rect_room(Lx, Ly)
    E, div = enumerate_gauss_states(V, links, e_other_cut=e_other_cut, e0_max=3)
    dim = len(E)
    q = E @ div.T
    # Fast dictionary lookup via tuple keys (or packed int64 keys!)
    base = 9
    pows = base ** np.arange(len(links), dtype=np.int64)
    keys = (E + 4) @ pows
    order = np.argsort(keys)
    skeys = keys[order]

    def lookup(E_cand: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        k_c = (E_cand + 4) @ pows
        pos = np.clip(np.searchsorted(skeys, k_c), 0, dim - 1)
        hit = skeys[pos] == k_c
        return np.flatnonzero(hit), order[pos[hit]]

    rows, cols, vals = [], [], []
    diag = 0.5 * g2 * np.sum(E ** 2, axis=1).astype(float) + mass * np.sum(q ** 2, axis=1).astype(float)
    # Gauge-invariant charge hopping on every link (shifts E_l by +-1, changing q_a by +-1 and q_b by -+1)
    for l in range(len(links)):
        E_up = E.copy()
        E_up[:, l] += 1
        src, dst = lookup(E_up)
        if len(src):
            rows.extend([dst, src])
            cols.extend([src, dst])
            vals.extend([np.full(len(src), -hop), np.full(len(src), -hop)])
    # Plaquette flips
    for f in faces:
        E_pl = E + f[None, :]
        src, dst = lookup(E_pl)
        if len(src):
            rows.extend([dst, src])
            cols.extend([src, dst])
            vals.extend([np.full(len(src), -face), np.full(len(src), -face)])
    H = sp.csr_matrix(
        (np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
        shape=(dim, dim),
    ) + sp.diags(diag)
    v0 = np.ones(dim, dtype=float) / math.sqrt(dim)
    e0 = float(eigsh(H, k=1, which="SA", v0=v0, tol=1e-9)[0][0])
    out = []
    for n_hold in (1, 2):
        idx = np.flatnonzero(E[:, 0] >= n_hold)
        Hs = H[idx][:, idx]
        en = float(eigsh(Hs, k=1, which="SA", v0=np.ones(len(idx)) / math.sqrt(len(idx)), tol=1e-9)[0][0])
        out.append(en - e0)
    return dim, out


d22, h22 = held_energies_square(2, 2, e_other_cut=6)
d32, h32 = held_energies_square(3, 2, e_other_cut=6)
d33_c5, h33_c5 = held_energies_square(3, 3, e_other_cut=5)
d33_c6, h33_c6 = held_energies_square(3, 3, e_other_cut=6)
cut_shift_33 = max(abs(a - b) for a, b in zip(h33_c5, h33_c6))
print(
    f"  2x2 ({d22} st): {np.round(h22, 4)} | 3x2 ({d32} st): {np.round(h32, 4)} | "
    f"3x3 cut5 ({d33_c5} st): {np.round(h33_c5, 4)} | 3x3 cut6 ({d33_c6} st): {np.round(h33_c6, 4)}"
)
check(
    "D3 2D square-room audit (2x2 -> 3x2 -> 3x3 with moving neutralizable matter & plaquettes): cutoff converged & held energy stays bounded/non-collapsing",
    cut_shift_33 < 0.08
    and h33_c6[0] > 1.2
    and h33_c6[1] > 4.5
    and abs(h33_c6[0] - h22[0]) < 0.4,
    f"3x3 cut shift={cut_shift_33:.4f}; n=1: 2x2={h22[0]:.3f}, 3x2={h32[0]:.3f}, 3x3={h33_c6[0]:.3f}; "
    f"n=2: 2x2={h22[1]:.3f}, 3x2={h32[1]:.3f}, 3x3={h33_c6[1]:.3f}",
)

# =============================================================================
# PART 3: Independent Audit of Astra W27 (Smooth Fixed-Scale Filter Per-Site Leak Theorem)
# =============================================================================
print("--- Part 3: Independent Audit of Astra W27 (Smooth Filter Per-Site Leak on 10-Layer Slab vs Impostor) ---")

# Exact supremum K = sup_{x > 0} (1 - exp(-x^2)) / x
xs_k = np.linspace(1e-4, 10.0, 20000)
K_unit = float(np.max((1.0 - np.exp(-(xs_k ** 2))) / xs_k))
sigma_f = 0.5  # Fixed smooth energy scale
K_sig = K_unit / sigma_f


def slab_smooth_filter_check(N: int, L5: int = 10, m_bulk: float = -0.6) -> tuple[float, float, float, float]:
    """Compute exact smooth-filtered wall imbalance D(p_1)/p_1, per-site leak ell, and f-sum bound on an L5-layer slab."""
    p1 = 2.0 * math.pi / N
    ks = (np.arange(N) + 0.5) * p1  # antiperiodic to avoid exact k=0 degeneracy
    sx = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    sy = np.array([[0.0, -1j], [1j, 0.0]], dtype=complex)
    sz = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
    T5 = 0.5 * (1j * sy - sz)
    dim = 2 * L5
    H_k = np.zeros((N, dim, dim), dtype=complex)
    for y in range(L5):
        sl = slice(2 * y, 2 * y + 2)
        H_k[:, sl, sl] = np.sin(ks)[:, None, None] * sx[None, :, :] + (m_bulk + 2.0 - np.cos(ks))[:, None, None] * sz[None, :, :]
        if y + 1 < L5:
            sl2 = slice(2 * y + 2, 2 * y + 4)
            H_k[:, sl2, sl] = T5[None, :, :]
            H_k[:, sl, sl2] = T5.conj().T[None, :, :]
    e, v = np.linalg.eigh(H_k)
    cut = 2 * (L5 // 2)
    occ = v[:, :, : L5]  # negative-energy filled bands (N, dim, L5)
    emp = v[:, :, L5:]   # positive-energy empty bands
    # Per-site cut kinetic expectation ell = -2 Re Tr(P_occ H_cut) / N
    P_cut = np.einsum("n i b, n j b -> n i j", occ[:, :cut, :], occ[:, cut:, :].conj())
    ell = float(-2.0 * np.einsum("n i j, n j i -> ", P_cut, H_k[:, cut:, :cut]).real / N)
    # Per-site along term for p1
    hop_w = H_k[:, :cut, :cut]
    P_w = np.einsum("n i b, n j b -> n i j", occ[:, :cut, :], occ[:, :cut, :].conj())
    along_per_site = float(
        np.einsum("n i j, n j i -> ", P_w, np.roll(hop_w, 1, axis=0) + np.roll(hop_w, -1, axis=0) - 2.0 * hop_w).real / N
    )
    # Wall transition weights at +p1 and -p1
    occ_w = occ[:, :cut, :]
    emp_w = emp[:, :cut, :]
    w_p = np.abs(np.einsum("n i a, n i b -> n a b", np.roll(emp_w, -1, axis=0).conj(), occ_w)) ** 2
    g_p = np.roll(e[:, L5:], -1, axis=0)[:, :, None] - e[:, None, :L5]
    w_m = np.abs(np.einsum("n i a, n i b -> n a b", np.roll(emp_w, 1, axis=0).conj(), occ_w)) ** 2
    g_m = np.roll(e[:, L5:], 1, axis=0)[:, :, None] - e[:, None, :L5]
    fsum_per_site = float((np.sum(w_p * g_p) + np.sum(w_m * g_m)) / N)
    assert abs(fsum_per_site - (ell + along_per_site)) < 1e-9
    # Smooth Gaussian filter f(omega) = exp(-(omega / sigma_f)^2)
    D_p1 = float((np.sum(w_p * np.exp(-((g_p / sigma_f) ** 2))) - np.sum(w_m * np.exp(-((g_m / sigma_f) ** 2)))) / N)
    # Check bound |D(p_1)| <= K_sig * (ell + along_per_site)
    assert abs(D_p1) <= K_sig * fsum_per_site + 1e-10
    return abs(D_p1) / p1, ell, K_sig * fsum_per_site / p1, float(abs(np.sum(w_p) - np.sum(w_m)))


slab_res = [slab_smooth_filter_check(N) for N in (64, 128, 256, 512)]
# Also test Astra's M=1 insulator impostor under the same smooth Gaussian filter f(omega) = exp(-(omega/sigma_f)^2)
imp_smooth_norm = []
for N in (96, 384, 1536):
    p = 2.0 * math.pi / N
    k = (np.arange(N) + 0.5) * p
    e_lo = 0.2 * np.sin(k)
    e_hi = e_lo + 1.0 + 0.2 * p * (1.0 + np.cos(k))
    w_imp = 3.0 / N
    gp = np.roll(e_hi, -1) - e_lo
    gm = np.roll(e_hi, 1) - e_lo
    D_imp = float(w_imp * (np.sum(np.exp(-((gp / sigma_f) ** 2))) - np.sum(np.exp(-((gm / sigma_f) ** 2)))) / N)
    imp_smooth_norm.append(abs(D_imp) / p)

check(
    "W27 audit: on 10-layer topological slab (N=64..512), smooth fixed filter preserves O(1) imbalance |D(p1)|/p1 & N-independent per-site leak ell > 0",
    all(r[0] > 0.14 and r[1] > 0.15 and r[3] < 1e-9 for r in slab_res)
    and abs(slab_res[-1][1] - slab_res[-2][1]) < 1e-4,
    f"|D(p1)|/p1={[round(r[0], 4) for r in slab_res]} (~1/(2pi)=0.1592), ell={[round(r[1], 4) for r in slab_res]}",
)

check(
    "W27 audit: smooth fixed filter kills Astra's M=1 sharp-threshold insulator impostor as O(1/N)",
    imp_smooth_norm[-1] < 1e-4 and imp_smooth_norm[0] / imp_smooth_norm[1] > 3.5,
    f"impostor |D(p1)|/p1 at N=96,384,1536 = {[round(x, 6) for x in imp_smooth_norm]}",
)

print(f"\n{len(checks)}/{len(checks)} checks passed")
sys.exit(0)
