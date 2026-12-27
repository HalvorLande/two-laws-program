"""Sprint 19, turn 4 (Opus). C2: the even count at any strength of the forces, as far as it is exact.

Pairs with two partners sit at places. Any rule that respects the turns at each place, with a field on the links that stands still.
STATEMENT. Lead the field from nothing to a pure turn g_x g_y+ by any road. The rule at the end is the rule at the start, turned place by place, and a turn keeps odd and even.
So along the road the lowest state changes its oddness an even number of times, at any strength of the forces.
For free waves each left-handed pair changes it once. That is the old result. For strong forces the count of changes is the thing that is even, and not a number of pairs.
Four places, 256 ways, no notion of handedness here: this tests the exact half of the argument and not the count of pairs.

Run:  python -B -X utf8 -W error s19_t004_oddness.py
"""
import numpy as np

pi, results = np.pi, []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


n_places, modes = 4, 8
dim = 1 << modes
low = [np.zeros((dim, dim)) for _ in range(modes)]
for m in range(modes):
    for st in range(dim):
        if st >> m & 1:
            low[m][st ^ (1 << m), st] = (-1) ** bin(st & ((1 << m) - 1)).count("1")
odd = np.array([bin(st).count("1") % 2 for st in range(dim)])
num = [low[2 * x].T @ low[2 * x] + low[2 * x + 1].T @ low[2 * x + 1] for x in range(n_places)]
eps = np.array([[0, 1], [-1, 0]])
rng = np.random.default_rng(6)


def turn(v):
    """exp(i v.sigma)"""
    r = np.linalg.norm(v)
    s = np.array([[v[2], v[0] - 1j * v[1]], [v[0] + 1j * v[1], -v[2]]])
    return np.cos(r) * np.eye(2) + 1j * np.sin(r) / r * s if r > 1e-12 else np.eye(2, dtype=complex)


hop = {(x, y): [[low[2 * x + a].T @ low[2 * y + b] for b in (0, 1)] for a in (0, 1)] for x in range(n_places) for y in range(x)}
pair = {(x, y): [[low[2 * x + a] @ low[2 * y + b] for b in (0, 1)] for a in (0, 1)] for x in range(n_places) for y in range(x)}


# every term as numbers on the 256 ways, once and for all: rows of (link, a, b)
L = list(hop)
HOP = np.array([[[hop[l][a][b] for b in (0, 1)] for a in (0, 1)] for l in L])
PAIR = np.array([[[pair[l][a][b] for b in (0, 1)] for a in (0, 1)] for l in L])
SEE = np.array([np.diag(num[l[0]]) for l in L])


def still(c):
    """the part that does not see the field"""
    d = [np.diag(x) for x in num]
    H = np.diag(sum(c["mu"][x] * d[x] + c["u"][x] * d[x] ** 2 for x in range(n_places)) + sum(c["w"][x, y] * d[x] * d[y] for x, y in L)).astype(complex)
    P = sum(c["d"][x] * low[2 * x] @ low[2 * x + 1] for x in range(n_places))       # a pair at one place feels no turn
    return H + P + P.conj().T


def rule(U, c, H0):
    A = np.zeros((dim, dim), complex)
    for i, l in enumerate(L):
        u, ue = U[l], eps @ U[l]                                                    # psi_x^T eps U psi_y feels no turn
        T = c["t"][l] * np.tensordot(u, HOP[i], 2) + c["p"][l] * np.tensordot(ue, PAIR[i], 2)
        A += T * (1 + c["v"][l] * SEE[i])[None, :]                                  # and a hop that looks at how many are there
    return H0 + A + A.conj().T


switch, back, mixed = [], 0., 0.
for trial in range(24):
    force = rng.uniform(.5, 4)
    z = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
    c = dict(mu=2 * rng.normal(size=4), u=force * rng.normal(size=4), w=force * rng.normal(size=(4, 4)), d=z(4), t=z(4, 4), p=z(4, 4), v=force / 2 * z(4, 4))
    g = [turn(rng.normal(size=3) * 1.5) for _ in range(4)]
    bend = {l: rng.normal(size=3) * 2 for l in hop}
    ends = {}
    for (x, y) in hop:                                                              # a road from no field to the pure turn g_x g_y+, with a detour through real fields
        G = g[x] @ g[y].conj().T
        ang = np.arccos(np.clip(G.trace().real / 2, -1, 1))
        ends[x, y] = np.real(np.array([G[0, 1] + G[1, 0], 1j * (G[0, 1] - G[1, 0]), G[0, 0] - G[1, 1]]) / 2j) * (ang / np.sin(ang) if ang > 1e-9 else 1)
    diff, H0 = [], still(c)
    for s in np.linspace(0, 1, 41):
        H = rule({l: turn(s * ends[l]) @ turn(np.sin(pi * s) * bend[l]) for l in hop}, c, H0)
        mixed = max(mixed, np.linalg.norm(H[np.ix_(odd == 0, odd == 1)]))
        lo = [np.linalg.eigvalsh(H[np.ix_(odd == o, odd == o)]) for o in (0, 1)]
        if s == 0:
            first = lo
        diff.append(lo[1][0] - lo[0][0])
    back = max(back, abs(lo[0] - first[0]).max(), abs(lo[1] - first[1]).max())
    switch.append(int((np.diff(np.sign(diff)) != 0).sum()))
check("At the end of the road all levels are back, even ones as even and odd ones as odd, at any strength", back < 1e-9 and mixed < 1e-12, f"24 random rules with 256 ways, misfit {back:.0e}")
check("The lowest state changes its oddness 0, 2, 4 ... times", all(s % 2 == 0 for s in switch) and max(switch) >= 2, f"times: {sorted(switch)}")

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
