"""Sprint 19, Turn 7 (Opus). Helper, no checks: rooms with answering matter.

A place holds a charge -1, 0 or +1. The charge is what the field lines say:
q = lines out minus lines in. So a list of link levels is a full basis state.
H = (g2/2) sum E^2 + mass sum q^2 - hop sum (step on one link) - face sum (loops).
"""
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh


def ring(N):
    """Links x: place x to x+1."""
    return N, [(x, (x + 1) % N) for x in range(N)], []


def ladder(L):
    """Two rows, closed along the rows. Links: row 0, row 1, rungs."""
    links = [(x + L * r, (x + 1) % L + L * r) for r in (0, 1) for x in range(L)]
    links += [(x, x + L) for x in range(L)]
    faces = [{x: 1, 2 * L + (x + 1) % L: 1, L + x: -1, 2 * L + x: -1} for x in range(L)]
    return 2 * L, links, faces


def states(V, links, most, first=None):
    """All integer link levels with |charge| <= 1 everywhere and sum E^2 <= most.

    With first given, link 0 runs from -first to first and does not count in the sum."""
    top = int(np.sqrt(most))
    tops = [top if first is None or l else first for l in range(len(links))]
    top = max(tops)
    div = np.zeros((V, len(links)), int)
    for l, (a, b) in enumerate(links):
        div[a, l] += 1
        div[b, l] -= 1
    room = np.abs(div[:, ::-1]).cumsum(1)[:, ::-1]        # links not yet set, per place
    E = np.zeros((1, 0), int)
    for l in range(len(links)):
        E = np.concatenate([np.c_[E, np.full(len(E), e)] for e in range(-tops[l], tops[l] + 1)])
        used = (E[:, 0 if first is None else 1:] ** 2).sum(1)
        E = E[used <= most]
        left = room[:, l + 1] if l + 1 < len(links) else np.zeros(V, int)
        q = E @ div[:, :l + 1].T
        cap = 1 + left * top
        E = E[(np.abs(q) <= cap).all(1)]
    return E, div


def hamiltonian(E, div, faces, g2, mass, hop, face):
    top = int(np.abs(E).max()) + 1
    code = (2 * top + 1) ** np.arange(E.shape[1], dtype=np.int64)
    key = (E + top) @ code
    order = np.argsort(key)
    q = E @ div.T
    H = sp.diags(g2 / 2 * (E ** 2).sum(1) + mass * (q ** 2).sum(1)).tocsr()
    steps = [({l: 1}, hop) for l in range(E.shape[1])] + [(f, face) for f in faces]
    n = len(E)
    for f, amp in steps:
        if amp == 0:
            continue
        shift = sum(s * code[l] for l, s in f.items())
        at = np.searchsorted(key[order], key + shift)
        at[at == n] = 0
        to = order[at]
        ok = key[to] == key + shift
        # a shift must not carry over from one digit to the next
        for l, s in f.items():
            ok &= E[to, l] == E[:, l] + s
        i = np.flatnonzero(ok)
        S = sp.csr_matrix((np.full(len(i), -amp), (to[i], i)), shape=(n, n))
        H = H + S + S.T
    return H


def lowest(H):
    if H.shape[0] < 60:
        w, v = np.linalg.eigh(H.toarray())
        return w[0], v[:, 0]
    w, v = eigsh(H, k=1, which="SA", v0=np.ones(H.shape[0]), tol=1e-10)
    return w[0], v[:, 0]
