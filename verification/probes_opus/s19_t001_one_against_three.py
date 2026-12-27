"""Sprint 19, turn 1 (Opus). C2: "With a sea at all lengths one left-handed kind of charge 1 can stand against a right-handed one of charge 3" (Physics III, balance). In 1+1.

Each place has one mode of charge 1, energy 2t sin k, and one of charge 3, energy -2t sin k. So at k = 0 charge 1 goes right and charge 3 goes left; at k = pi the other way round.
A sea of charge 2 turns 3 into 1 and back, with strength D (1 + cos k)/2: full at k = 0, none at k = pi. What stays light: charge 1 to the left, charge 3 to the right.

Part 1  The sea as a given field, large rooms. Where are the missing 9 - 1 = 8?
Part 2  Flux with the sea held fast: levels that cross. A sea that is wound.
Part 3  The books close if the sea's own wave is counted: b^2 - a^2 = 2 x (charge of the sea) x (charge of one turn of it).
Part 4  The sea as part of the room: 0 or 1 pairs at each place, all charges kept exactly, up to 18 modes.

Run:  python -B -X utf8 -W error s19_t001_one_against_three.py
"""
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh

pi, results = np.pi, []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


print("--- 1. The sea as a given field")


def count(N, a=1., b=3., t=.5, D=1.):
    """weights of the density wave at +-p, times 2 pi/(N p), light and heavy, and the double commutator over N"""
    k, p, out = 2 * pi * (np.arange(N) + .5) / N, 2 * pi / N, []

    def two(k):
        x, y = 2 * t * np.sin(k), D * (1 + np.cos(k)) / 2
        E, h = np.hypot(x, y), np.arctan2(y, x) / 2
        return E, np.array([np.cos(h), np.sin(h)]), np.array([-np.sin(h), np.cos(h)])

    for s in (1, -1):
        E0, _, low = two(k)
        E1, up, _ = two(k + s * p)
        w, E = (up * np.array([[a], [b]]) * low).sum(0) ** 2, E0 + E1
        light = E < 3 * t * p
        out.append((w[light].sum(), w[~light].sum(), (w * E).sum() / N))
    return out


rows = {N: count(N) for N in (200, 2000, 20000, 200000)}
for N, (r, l) in rows.items():
    print(f"     N = {N:6d}: light right {r[0]:.4f}, light left {l[0]:.4f}, heavy right - left {r[1] - l[1]:.4f}, all right - all left {r[0] + r[1] - l[0] - l[1]:.0e}, double commutator/N {r[2] + l[2]:.3f}")
r, l = rows[200000]
check("Light: 9 to the right, 1 to the left. The count of all states is still even", abs(r[0] - 9) < 1e-3 and abs(l[0] - 1) < 1e-3 and all(abs(r[0] + r[1] - l[0] - l[1]) < 1e-6 * r[1] for r, l in rows.values()))
check("The missing 8 is in heavy pairs", abs(r[1] - l[1] + 8) < .02, f"{r[1] - l[1]:.4f}")
check("That is how the theorem fails: the given sea does not keep the charge, so the double commutator does not fall as p^2", rows[200000][0][2] > .9 * rows[2000][0][2] > .1)
free = count(20000, D=0.)
check("Without the sea: 1 + 9 on both sides", abs(free[0][0] - 10) < 1e-9 and abs(free[1][0] - 10) < 1e-9)

print("--- 2. Flux, and a wound sea")


def room(N, phi=0., wind=0, a=1, b=3, t=.5, D=1.):
    H = np.zeros((2 * N, 2 * N), complex)
    for x in range(N):
        y, bc = (x + 1) % N, -1 if x == N - 1 else 1
        H[x, y] += -1j * t * bc * np.exp(-1j * a * phi / N)
        H[N + x, N + y] += 1j * t * bc * np.exp(-1j * b * phi / N)
        sea = lambda z: D * np.exp(2j * pi * wind * z / N)
        H[x, N + x] += sea(x) / 2
        H[x, N + y] += sea(x + .5) / 4 * bc * np.exp(-1j * (a + b) / 2 * phi / N)
        H[y, N + x] += sea(x + .5) / 4 * bc * np.exp(1j * (a + b) / 2 * phi / N)
    return H + H.conj().T


N, below, up, down = 40, None, 0, 0
for phi in np.linspace(0, 2 * pi, 121):
    e = np.linalg.eigvalsh(room(N, phi))
    now = e < 0
    if below is not None:
        up, down = up + max(below - now.sum(), 0), down + max(now.sum() - below, 0)
    below = now.sum()
end = np.linalg.eigvalsh(room(N, 2 * pi))
near = {w: abs(end - np.linalg.eigvalsh(room(N, 0., w))).max() for w in (-2, 0, 2)}
check("One unit of flux with the sea held fast: 3 levels cross one way and 1 the other", {up, down} == {1, 3}, f"{up} up, {down} down")
check("The end is not the old rule but the rule with a sea wound twice", min(near.values()) == near[2] < 1e-12 and near[0] > .1, f"misfit {near[2]:.0e} to the sea wound twice, {near[0]:.2f} to the old one")
neg = {w: int((np.linalg.eigvalsh(room(N, 0., w)) < 0).sum()) for w in range(-3, 4)}
check("Each turn of the sea moves one level through zero, exactly", all(neg[w] - neg[0] == w for w in neg), str(neg))

print("--- 3. The books with the sea in them")
txt, ok = [], True
for a, b in ((1, 3), (1, 2), (3, 4), (1, 5), (0, 5)):
    r, l = count(100000, a, b)
    Q = {}
    for w in (0, 1):
        e, u = np.linalg.eigh(room(60, 0., w, a, b))
        f = (abs(u[:, e < 0]) ** 2).sum(1)
        Q[w] = a * f[:60].sum() + b * f[60:].sum()
    turn = Q[1] - Q[0]
    ok &= abs(turn - (a + b) / 2) < 1e-9 and abs(r[0] - l[0] - 2 * (b - a) * turn) < .01
    txt.append(f"{a},{b}: light {r[0] - l[0]:.3f}, sea 2 x {b - a} x {turn:.2f}")
check("One turn of the sea carries (a+b)/2. So b^2 - a^2 = 2 (b-a) (a+b)/2: the wave of the sea has what is missing", ok, "; ".join(txt))

print("--- 4. The sea as part of the room")
bits = np.array([bin(i).count("1") for i in range(1 << 9)])


class Sea:
    """modes: charge 1 at 0..N-1, charge 3 at N..2N-1, sea pairs (charge 2, none or one) at 2N..3N-1. Kept: number of ones and threes together, and threes plus pairs"""

    def __init__(s, N, F, M):
        full, L = np.arange(1 << N), []
        for n3 in range(N + 1):
            if 0 <= F - n3 <= N and 0 <= M - n3 <= N:
                a, b, d = (full[bits[:1 << N] == k] for k in (F - n3, n3, M - n3))
                L.append((a[:, None, None] + (b[None, :, None] << N) + (d[None, None, :] << 2 * N)).ravel())
        s.N, s.st = N, np.sort(np.concatenate(L))
        s.d = len(s.st)
        s.n = ((s.st[:, None] >> np.arange(3 * N)) & 1)

    def term(s, make, take, amp, to=None):
        to, ok = to or s, np.ones(s.d, bool)
        for m in take: ok &= s.n[:, m] == 1
        for m in make: ok &= s.n[:, m] == 0
        i = np.nonzero(ok)[0]
        f = sorted(m for m in make + take if m < 2 * s.N)
        sign = (-1.) ** s.n[i][:, (f[0] + 1 if len(f) == 2 else 0):f[-1]].sum(1) if f else np.ones(len(i))
        j = np.searchsorted(to.st, s.st[i] + sum(1 << m for m in make) - sum(1 << m for m in take))
        return sp.csr_matrix((amp * sign, (j, i)), (to.d, s.d), dtype=complex)

    def H(s, t, D, J, phi=0.):
        N, h = s.N, sp.csr_matrix((s.d, s.d), dtype=complex)
        for x in range(N):
            y, bc, g = (x + 1) % N, -1 if x == N - 1 else 1, np.exp(-1j * phi / N)
            h = h + s.term([x], [y], -1j * t * bc * g) + s.term([N + x], [N + y], 1j * t * bc * g ** 3) + s.term([2 * N + x], [2 * N + y], -J * g ** 2)
            h = h + s.term([2 * N + x, x], [N + x], D / 2) + s.term([2 * N + x, x], [N + y], D / 4 * bc * g ** 3) + s.term([2 * N + x, y], [N + x], D / 4 * bc / g)
        return (h + h.getH()).tocsr()


def bottom(H):
    if H.shape[0] < 700:
        e, v = np.linalg.eigh(H.toarray())
        return e[:3], v[:, 0]
    e, v = eigsh(H, k=3, which="SA", v0=np.random.default_rng(1).normal(size=H.shape[0]) + 0j, tol=1e-12)
    o = np.argsort(e)
    return e[o], v[:, o[0]]


S = Sea(4, 4, 4)
A, B = S.H(.2, 1., 1.).toarray(), S.H(.2, 1., 1., 2 * pi).toarray()
q = np.repeat([1, 3, 2], 4)
turn = np.exp(2j * pi / 4 * (S.n * q * np.tile(np.arange(4), 3)).sum(1))
check("Now the charge is exact, and one unit of flux is a relabeling again (4 places)", np.linalg.norm(B - turn[:, None] * A * turn.conj()[None, :]) < 1e-12)
cost, side = {}, []
for N in (4, 6):
    S, S1, q, X = Sea(N, N, N), Sea(N, N + 1, N), np.repeat([1, 3, 2], N), np.tile(np.arange(N), 3)
    for D in (0., 1.):
        H, H1 = S.H(.1, D, 1.), S1.H(.1, D, 1.)
        e, psi = bottom(H)
        for name, k in (("left", pi - pi / N), ("right", pi / N)):
            f = sum(S.term([x], [], np.exp(1j * k * x) / np.sqrt(N), S1) @ psi for x in range(N))
            cost[N, D, name] = np.vdot(f, H1 @ f).real / np.vdot(f, f).real - e[0]
        s = [np.linalg.norm((S.n * q * np.exp(2j * pi * i / N * X)).sum(1) * psi) for i in (1, -1)]
        side.append(abs(s[0] - s[1]))
check("Adding a charge 1 that goes left stays cheap, one that goes right becomes dear", all(cost[N, 1., "right"] > 2.5 * cost[N, 1., "left"] and abs(cost[N, 0., "right"] - cost[N, 0., "left"]) < 1e-9 for N in (4, 6)), "; ".join(f"N = {N}: left {cost[N, 1., 'left']:.3f}, right {cost[N, 1., 'right']:.3f}, without the sea both {cost[N, 0., 'left']:.3f}" for N in (4, 6)))
check("And the density waves of the whole charge, sea included, are even on both sides", max(side) < 1e-12)

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
