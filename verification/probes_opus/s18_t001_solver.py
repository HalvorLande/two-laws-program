"""Sprint 18, turn 1 (Opus). Shared by s18_t001_reach_price.py and s18_t001_reach_and_edges.py. No checks of its own."""
import numpy as np


def least(rho, T, n2, L, it=2500, tol=1e-6):
    """least |A W - psi| over ALL A with |A| <= L. rho = X X+, T = Y X+ for W -> X, psi -> Y (part x rest). Returns value and certificate"""
    w, U = np.linalg.eigh(rho)
    w, T = np.clip(w, 0, None), T @ U
    mu = max(np.sqrt(w.max() * max(w.min(), 1e-14)), 1e-3 * w.max() / max(L, 1))
    Z, D, up, lo = np.zeros_like(T), np.zeros_like(T), np.sqrt(n2), 0.
    for i in range(it):
        A, Z0 = (T + mu * (Z - D)) / (w + mu), Z
        u, s, v = np.linalg.svd(A + D)
        Z = (u * np.minimum(s, L)) @ v
        D = D + A - Z
        if i % 25 == 24:
            ov = np.real(np.sum(Z.conj() * T))
            e = np.sqrt(max(0, np.sum(abs(Z) ** 2 * w) - 2 * ov + n2))
            up = min(up, e)
            if e > 1e-12:
                lo = max(lo, (n2 - ov - L * np.linalg.svd(T - Z * w, compute_uv=False).sum()) / e)
            if up - lo < tol:
                break
            q = np.linalg.norm(A - Z) / (np.linalg.norm(Z - Z0) + 1e-300)
            if q > 10:
                mu, D = 2 * mu, D / 2
            elif q < .1:
                mu, D = mu / 2, 2 * D
    return up, lo


def one(s, c, rest, L):
    f = lambda m: np.sum(s ** 2 * c / (s ** 2 + m) ** 2)
    lo, hi = 1e-32, 1e6
    if f(lo) <= L * L:
        return np.sqrt(rest)
    for _ in range(120):
        mid = np.sqrt(lo * hi)
        lo, hi = (mid, hi) if f(mid) > L * L else (lo, mid)
    return np.sqrt(rest + np.sum(c * (hi / (s ** 2 + hi)) ** 2))


def chain(L, g, hz):
    i = np.arange(2 ** L)
    z = [1. - 2 * ((i >> (L - 1 - j)) & 1) for j in range(L)]
    H = np.diag(-sum(z[j] * z[j + 1] for j in range(L - 1)) - hz * sum(z))
    for j in range(L):
        H[i, i ^ (1 << (L - 1 - j))] -= g
    return H, z[0]
