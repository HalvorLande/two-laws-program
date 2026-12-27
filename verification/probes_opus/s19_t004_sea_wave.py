"""Sprint 19, turn 4 (Opus). C2, answer to W10: does the sea's own wave carry the missing 8?

Turn 1: charge 1 and charge 3 at each place, a sea of charge 2 that turns one into the other at k = 0 and not at k = pi. The sea was a given field, or part of a room too small to see waves.
Here the sea is made of things that move, all charges are kept, and small waves of everything are followed together (pairs of matter and the wave of the sea, to second order. This is an approximation, good for a dense sea.)
Then each light wave is a separate level with its own speed, and its weight in the density of the whole charge can be read off.

Run:  python -B -X utf8 -W error s19_t004_sea_wave.py
"""
import numpy as np

pi, results = np.pi, []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""), flush=True)


def waves(N, m=1, t=.5, D=1., J=3., U=3., n0=4., q=(1., 3.)):
    """levels and weights at momentum +p and -p. n0: things of the sea at each place, J its hop, U its own force"""
    k, p, a, b = 2 * pi * (np.arange(N) + .5) / N, 2 * pi * m / N, *q
    s = b - a                                                                       # charge of the sea
    form = lambda x, y: D * (.5 + .25 * (np.cos(x) + np.cos(y)))

    def two(k):
        x, y = 2 * t * np.sin(k), form(k, k)
        h = np.arctan2(y, x) / 2
        return np.hypot(x, y), np.array([np.cos(h), np.sin(h)]), np.array([-np.sin(h), np.cos(h)])

    E, up, dn = two(k)
    tau = (form(k, k) * dn[0] * dn[1]).sum() / N                                    # < 0. The sea is at rest if its own cost balances this
    to = lambda j: np.roll(np.arange(N), -j)
    Pp, Pm = to(m), to(-m)                                                          # k -> k + p, k - p
    root = np.sqrt(n0 * N)
    A, B, G = np.zeros((N + 1,) * 2), np.zeros((N + 1,) * 2), np.zeros((N + 1,) * 2)
    boson = 2 * J * (1 - np.cos(p)) - tau / n0 + U * n0
    for X, sh in ((A, Pp), (B, Pm)):                                                # pairs (k filled -> k +- p empty), then the sea
        X[np.arange(N), np.arange(N)] = E[sh] + E
        X[N, N] = boson
        X[N, :N] = X[:N, N] = form(k, k[sh]) * dn[0] * up[1][sh] / root             # b+_q dn+_k up_k'
    G[N, N] = U * n0
    G[N, :N] = form(k[Pm], k) * up[0][Pm] * dn[1] / root                            # b+_p with a pair of momentum -p
    G[:N, N] = form(k[Pp], k) * up[0][Pp] * dn[1] / root
    e, v = np.linalg.eig(np.block([[A, G], [-G.T, -B]]))
    if abs(e.imag).max() > 1e-6:
        raise ValueError("the sea is not stable")
    e, v = e.real, v.real
    X, Y = v[:N + 1], v[N + 1:]
    norm = (X ** 2).sum(0) - (Y ** 2).sum(0)
    r = np.append(a * up[0][Pp] * dn[0] + b * up[1][Pp] * dn[1], s * root)
    l = np.append(a * dn[0] * up[0][Pm] + b * dn[1] * up[1][Pm], s * root)          # taking away a pair of momentum -p
    w = (X.T @ r + Y.T @ l) ** 2 / abs(norm) * 2 * pi / (N * p)
    right = e > 0
    out = []
    for side in (right, ~right):
        o = np.argsort(abs(e[side]))
        out.append((abs(e[side])[o] / p, w[side][o]))
    return out, boson


def parts(side):
    """the wave of the light matter (speed 2t = 1), the wave of the sea (largest weight among the rest, with what is within 3 percent of its speed), and all else"""
    v, w = side
    i = int(np.argmin(abs(v - 1)))
    rest = np.ones(len(v), bool); rest[i] = False
    j = np.flatnonzero(rest)[np.argmax(w[rest])]
    near = rest & (abs(v / v[j] - 1) < .03)
    return w[i], v[j], w[near].sum(), w[rest & ~near].sum()


print("--- 1. Light waves one by one (speed = energy/momentum)")
rows = {}
for J, U in ((3., 3.), (3., 1.), (12., 3.)):
    for N in (100, 200, 400):
        R, L = waves(N, J=J, U=U)[0]
        rows[J, U, N] = parts(R), parts(L), R[1].sum(), L[1].sum()
    r, l, a, b = rows[J, U, 400]
    print(f"     J = {J}, U = {U}, N = 400: matter {r[0]:.4f} right, {l[0]:.4f} left; sea at speed {r[1]:.2f} right {r[2]:.3f}, at {l[1]:.2f} left {l[2]:.3f}; all else {r[3]:.3f}, {l[3]:.3f}")
last = {key[:2]: r for key, r in rows.items() if key[2] == 400}
check("All weights at +p and -p agree", all(abs(r[2] - r[3]) < 1e-6 * r[2] for r in rows.values()))
rest = {(J, U): [rows[J, U, N][0][3] + rows[J, U, N][1][3] for N in (100, 200, 400)] for J, U in last}
check("Now that the charge is kept, what is neither light matter nor sea goes away with p", all(x[2] < .75 * x[1] < .75 ** 2 * x[0] for x in rest.values()), "; ".join(f"J {J:.0f}, U {U:.0f}: " + ", ".join(f"{y:.3f}" for y in x) for (J, U), x in rest.items()) + " for N = 100, 200, 400")

print("--- 2. The missing 8")
txt, off = [], []
for (J, U), (r, l, a, b) in last.items():
    off.append((abs(r[0] - 9), abs(l[0] - 1), abs(r[2] - l[2] + 8)))
    txt.append(f"J {J:.0f}, U {U:.0f}: matter {r[0] - l[0]:+.3f}, sea {r[2] - l[2]:+.3f}")
check("Matter 9 against 1, and the sea's wave has 8 more to the left than to the right", np.max(off) < .3, "; ".join(txt))
R, L = waves(400, J=12., U=3., q=(3., 4.))[0]
r, l = parts(R), parts(L)
check("The same with charges 3 and 4: 16 - 9 = 7", abs(r[0] - l[0] - 7) < .1 and abs(r[2] - l[2] + 7) < .3, f"matter {r[0] - l[0]:+.3f}, sea {r[2] - l[2]:+.3f}")

print(f"\n{sum(results)}/{len(results)} checks passed")
raise SystemExit(0 if all(results) else 1)
