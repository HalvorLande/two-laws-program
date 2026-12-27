"""Sprint 19, Turn 7 (Opus). Held energy on ladders with answering matter, exact.

Two rows closed along their length L. A link of row 0 is held at level n or more.
The basis keeps every state with sum E^2 <= most on the links that are not held.
The cut is varied.
"""
import sys
import numpy as np
from s19_t007_flux_basis import ladder, states, hamiltonian, lowest

done = []


def check(label, ok, note=""):
    print("PASS" if ok else "FAIL", label, note, flush=True)
    done.append(bool(ok))


par = dict(g2=2., mass=.3, hop=.4, face=.3)
table = {}
for L, most in ((3, 8), (3, 12), (4, 8), (4, 10), (5, 8)):
    V, links, faces = ladder(L)
    E, div = states(V, links, most, first=3)
    H = hamiltonian(E, div, faces, **par)
    e0 = lowest(H)[0]
    out = [0]
    for n in (1, 2):
        k = np.flatnonzero(E[:, 0] >= n)
        out.append(lowest(H[k][:, k])[0] - e0)
    table[L, most] = np.array(out)
    print(f"L={L} others<={most}: {len(E)} states, held energies {np.round(out[1:], 4)}", flush=True)
shift = max(np.abs(table[3, 8] - table[3, 12]).max(), np.abs(table[4, 8] - table[4, 10]).max())
check("the cut of the basis is not what we see", shift < .06, f"(largest change {shift:.4f})")
a, b, c = (table[L, 8] for L in (3, 4, 5))
check("held energy does not fall as the room grows, and it settles", np.all(b[1:] >= a[1:]) and np.all(c[1:] >= b[1:])
      and np.all((c - b)[1:] < .25 * (b - a)[1:]), f"(steps {np.round((b - a)[1:], 4)}, then {np.round((c - b)[1:], 4)})")
print(f"{sum(done)}/{len(done)} checks passed")
raise SystemExit(0 if all(done) else 1)
