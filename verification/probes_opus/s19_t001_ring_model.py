"""Sprint 19, turn 1 (Opus). Shared model, no checks of its own: matter on a ring whose links carry a force like electricity.

Places x = 0 .. N-1, link x sits between x and x+1. Level e_x is a whole number. Gauss: e_x - e_(x-1) = q_x + r_x, exactly, in every basis state.
  flavours = 1:  q_x = n_x - (x odd).    flavours = 2:  q_x = n_x + n'_x - 1.    r_x are charges that stand still.
Rule:  H = sum (g2/2)(e_x + theta)^2 + mass sum (-1)^x n_x + V sum (q_x)^2 + t sum over flavours (c+_x U_x c_(x+1) + h.c.)
The signs at the end of the ring are absorbed by the holonomy, since the numbers of the two flavours are equal.
Only the states that obey Gauss are listed: the matter and the level of link N-1. So the room is finite as soon as |e| <= top.
"""
import itertools

import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh


class Ring:
    def __init__(self, N, top, flavours=1, still=None, low=None):
        self.N, self.top, self.F = N, top, flavours
        low = -top if low is None else low
        still = np.zeros(N, int) if still is None else np.array(still)
        masks = np.array([sum(1 << i for i in c) for c in itertools.combinations(range(N), N // 2)], dtype=np.int64)
        if flavours == 2:
            masks = (masks[:, None] + (masks[None, :] << N)).ravel()
        x = np.arange(N)
        n = (masks[:, None] >> x) & 1
        q = n - x % 2 if flavours == 1 else n + ((masks[:, None] >> (x + N)) & 1) - 1
        run = np.cumsum(q + still, axis=1)
        keep, lev = [], []
        for e0 in range(low, top + 1):                                              # level of link N-1
            f = run + e0
            ok = (f.max(1) <= top) & (f.min(1) >= low)
            keep.append(np.stack([masks[ok], np.full(ok.sum(), e0)], 1))
            lev.append(f[ok])
        keep, self.e = np.concatenate(keep), np.concatenate(lev)
        self.mask, self.last = keep[:, 0], keep[:, 1]
        self.n = ((self.mask[:, None] >> np.arange(N * flavours)) & 1)
        self.q = self.n - x % 2 if flavours == 1 else self.n[:, :N] + self.n[:, N:] - 1
        self.low = low
        self.dim = len(self.mask)
        key = self.mask * (top - low + 1) + (self.last - low)
        order = np.argsort(key)
        self._key, self._order = key[order], order
        self.hops = [self._hop(x) for x in range(N)]

    def find(self, mask, last):
        key = mask * (self.top - self.low + 1) + (last - self.low)
        at = np.clip(np.searchsorted(self._key, key), 0, len(self._key) - 1)
        good = (self._key[at] == key) & (last >= self.low) & (last <= self.top)
        return np.where(good, self._order[at], -1)

    def _hop(self, x):
        """sum over flavours of c+_x U_x c_(x+1): raises e_x by one"""
        N, rows, cols = self.N, [], []
        y = (x + 1) % N
        for f in range(self.F):
            a, b = x + f * N, y + f * N
            i = np.nonzero((self.n[:, b] == 1) & (self.n[:, a] == 0))[0]
            j = self.find(self.mask[i] - (1 << b) + (1 << a), self.last[i] + (x == N - 1))
            good = j >= 0
            rows.append(j[good]); cols.append(i[good])
        rows, cols = np.concatenate(rows), np.concatenate(cols)
        return sp.csr_matrix((np.ones(len(rows)), (rows, cols)), (self.dim, self.dim))

    def diagonal(self, g2, mass=0., V=0., theta=0., cost=None):
        w = g2 / 2 * (self.e + theta) ** 2
        if cost is not None:
            w = w * np.asarray(cost)
        s = (-1.) ** np.arange(self.N)
        m = self.n[:, :self.N] + (self.n[:, self.N:] if self.F == 2 else 0)
        return w.sum(1) + mass * (m * s).sum(1) + V * (self.q ** 2).sum(1)

    def H(self, g2, t=1., mass=0., V=0., theta=0., cost=None, hop=None):
        """cost and hop: optional weights for each link"""
        K = sum((1. if hop is None else hop[x]) * self.hops[x] for x in range(self.N))
        return (t * (K + K.T) + sp.diags(self.diagonal(g2, mass, V, theta, cost))).tocsr()


def lowest(H, k=1):
    """k lowest levels and states, with a fixed starting vector so that the run is repeatable"""
    d = H.shape[0]
    if d <= 600:
        e, v = np.linalg.eigh(H.toarray())
        return e[:k], v[:, :k]
    e, v = eigsh(H, k=k, which="SA", v0=np.random.default_rng(1).normal(size=d), tol=1e-13, ncv=max(40, 4 * k))
    o = np.argsort(e)
    return e[o], v[:, o]
