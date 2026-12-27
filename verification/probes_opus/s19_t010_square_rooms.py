"""Sprint 19, Turn 10 (Opus). Held energy in open rooms up to 4 x 3, cut varied.

Same rule as turn 9 (g2 = 2, mass .3, hop .4, face .3), other program.
Question: is the slow fall 7.66, 7.62, 7.54 with size real, or the cut?
"""
import sys
import numpy as np
from s19_t007_flux_basis import states, hamiltonian, lowest

done = []


def check(label, ok, note=""):
    print("PASS" if ok else "FAIL", label, note, flush=True)
    done.append(bool(ok))


def room(Lx, Ly):
    at = lambda x, y: x * Ly + y
    cx, cy = (Lx - 1) // 2, Ly // 2
    links = [(at(cx, cy), at(cx + 1, cy))]
    for x in range(Lx):
        for y in range(Ly):
            for e in ([(at(x, y), at(x + 1, y))] if x + 1 < Lx else []) + ([(at(x, y), at(x, y + 1))] if y + 1 < Ly else []):
                if e not in links:
                    links.append(e)
    no = {e: i for i, e in enumerate(links)}
    faces = [{no[at(x, y), at(x + 1, y)]: 1, no[at(x + 1, y), at(x + 1, y + 1)]: 1,
              no[at(x, y + 1), at(x + 1, y + 1)]: -1, no[at(x, y), at(x, y + 1)]: -1}
             for x in range(Lx - 1) for y in range(Ly - 1)]
    return Lx * Ly, links, faces


jobs = {(2, 2): (6, 12), (3, 2): (6, 12), (3, 3): (5, 6, 8), (4, 3): (4, 5, 6)}
table = {}
for (Lx, Ly), cuts in jobs.items():
    V, links, faces = room(Lx, Ly)
    for most in cuts:
        E, div = states(V, links, most, first=3)
        H = hamiltonian(E, div, faces, 2., .3, .4, .3)
        e0 = lowest(H)[0]
        out = []
        for n in (1, 2):
            k = np.flatnonzero(E[:, 0] >= n)
            out.append(lowest(H[k][:, k])[0] - e0)
        table[Lx, Ly, most] = out
        print(f"{Lx}x{Ly} others<={most}: {len(E)} states, held at 1 and 2: {out[0]:.4f} {out[1]:.4f}", flush=True)
nine = {(2, 2, 6): (1.8855, 7.6604), (3, 2, 6): (1.8965, 7.6167), (3, 3, 5): (1.9570, 7.6056), (3, 3, 6): (1.9594, 7.5443)}
check("the numbers of turn 9 come out of a second program", all(np.abs(np.subtract(table[k], v)).max() < 1e-4 for k, v in nine.items()))
best = {k[:2]: table[k] for k in sorted(table)}
print("best cut:", {k: np.round(v, 3).tolist() for k, v in best.items()})
move = lambda a, b, n: abs(best[a][n] - best[b][n])
check("best cuts: from 2x2 to 3x3 the held energies move by less than 5 %",
      all(move((2, 2), (3, 3), n) < .05 * best[2, 2][n] for n in (0, 1)))
print(f"{sum(done)}/{len(done)} checks passed")
raise SystemExit(0 if all(done) else 1)
