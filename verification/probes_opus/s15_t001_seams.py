"""Sprint 15, turn 1. Where exactness ends: four small theorems, and a pair of worlds with a light cone.

Part 1  Finitely many levels and exact changes of speed: only the closed world in which time turns into space.
Part 2  Finitely many sharp places and all turns do not go together.
Part 3  A room of fixed size that the outside cannot touch cannot touch the outside. What that does to (E) and 2c.
Part 4  Worlds with a light cone, up to errors in the last shell: empty and massless, with a mass, with an ether.

Run:  python -B -X utf8 -W error s15_t001_seams.py
"""
import itertools
import math
import sys
from pathlib import Path

import numpy as np
from scipy.linalg import expm

rng = np.random.default_rng(15)
results = []
norm, dag = np.linalg.norm, lambda m: m.conj().T
com = lambda a, b: a @ b - b @ a
WIDE = 10.


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def herm(n):
    m = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return (m + dag(m)) / 2


print("--- 1. Exact changes of speed with finitely many levels")
# One axis: [K,H] = i a P, [K,P] = i b H, [H,P] = i c K. a and b are those of Physics I, equation (ab); c is the curvature of the room.
A, B, C = herm(7), herm(7), herm(7)
check("The trace of [A,B]C is that of A[B,C], in any finite size", abs(np.trace(com(A, B) @ C) - np.trace(A @ com(B, C))) < 1e-10)
# So  a tr P^2 = c tr K^2  and  b tr H^2 = -c tr K^2.
worlds = {"light cone": (1, 1), "Newton": (1, 0), "nothing can go anywhere": (0, 1), "time turns into space": (1, -1)}
left = {}
for name, (a, b) in worlds.items():
    for c in (-1, 0, 1):
        # which of the three can differ from zero? squares are not negative
        alive = [(k, h, p) for k, h, p in itertools.product((0, 1), repeat=3) if any(
            abs(a * P2 - c * K2) < 1e-12 and abs(b * H2 + c * K2) < 1e-12 for K2, H2, P2 in itertools.product((0, 1), repeat=3) if (K2, H2, P2) == (k, h, p))]
        left[name, c] = (1, 1, 1) in alive
check("Speed, moment and place can all three do something only if time turns into space, in a closed room", [q for q, x in left.items() if x] == [("time turns into space", 1)], str([q for q, x in left.items() if x]))
s = [np.array([[0, 1], [1, 0]]) / 2, np.array([[0, -1j], [1j, 0]]) / 2, np.diag([.5, -.5])]
check("And there it is possible: the three halves of Pauli's matrices", max(norm(com(s[0], s[1]) - 1j * s[2]), norm(com(s[0], s[2]) + 1j * s[1]), norm(com(s[1], s[2]) - 1j * s[0])) < 1e-12)

print("--- 2. Sharp places and all turns")
turns = [m for p in itertools.permutations(range(3)) for g in itertools.product((1, -1), repeat=3) for m in [np.eye(3)[list(p)] * np.array(g)[:, None]] if np.linalg.det(m) > 0]
pts = rng.normal(size=(4000, 3))
pts /= norm(pts, axis=1)[:, None]
miss = []
for v in pts[:400]:
    orbit = np.array([m @ v for m in turns])
    miss.append(np.degrees(np.arccos(np.clip((pts @ orbit.T).max(axis=1), -1, 1))).max())
check("The 24 turns of the grid leave clear states that they do not reach", min(miss) > 20, f"by {min(miss):.0f} to {max(miss):.0f} degrees")
count = {p: sum(np.array_equal(m @ m.T % p, np.eye(3, dtype=int)) and round(np.linalg.det(m)) % p == 1 for m in (np.array(x).reshape(3, 3) for x in itertools.product(range(p), repeat=9))) for p in (3,)}
check("In the grid with three steps they are all the turns that its rule of motion has", count[3] == 24 == len(turns), f"{count[3]}")

print("--- 3. A room of fixed size")


def tells(U, m, n, way):
    """How much the one side can change what the other finds. way 0: the outside acts on the room."""
    W = U.reshape(m, n, m, n)
    worst = 0
    for _ in range(4):
        if way == 0:
            x = np.kron(herm(m), np.eye(n))
            y = dag(U) @ x @ U
            t = np.trace(y.reshape(m, n, m, n), axis1=1, axis2=3) / n
            worst = max(worst, norm(y - np.kron(t, np.eye(n))) / norm(y))
        else:
            x = np.kron(np.eye(m), herm(n))
            y = dag(U) @ x @ U
            t = np.trace(y.reshape(m, n, m, n), axis1=0, axis2=2) / m
            worst = max(worst, norm(y - np.kron(np.eye(m), t)) / norm(y))
    return worst


pairs = []
for m, n in ((2, 2), (3, 3), (3, 5), (4, 4)):
    for eps in (0., 1e-4, 1e-2, 1.):
        U = expm(-1j * eps * herm(m * n)) @ np.kron(expm(-1j * herm(m)), expm(-1j * herm(n)))
        pairs.append((eps, tells(U, m, n, 0), tells(U, m, n, 1)))
check("Whether the room acts on the outside and the outside on the room goes together, down to nothing", all((i < 1e-10) == (o < 1e-10) for _, i, o in pairs) and all(.05 < i / o < 20 for e, i, o in pairs if e), "ratios " + ", ".join(f"{i / o:.2f}" for e, i, o in pairs if e))
perm = np.zeros((4, 4))
perm[[0, 1, 3, 2], range(4)] = 1
check("Also for a step that seems to go one way only: 'flip there if yes here'", tells(perm, 2, 2, 0) > .1 and tells(perm, 2, 2, 1) > .1, f"{tells(perm, 2, 2, 0):.2f} and {tells(perm, 2, 2, 1):.2f}")
D = 6
whole = np.eye(D) / math.sqrt(D)
S = lambda v: float(-(v[v > 1e-14] * np.log(v[v > 1e-14])).sum())
shared = 2 * S(np.linalg.svd(whole, compute_uv=False) ** 2)
check("An open room and its twin share 2 log D, and never touch", abs(shared - 2 * math.log(D)) < 1e-12, f"{shared:.3f}")

print("--- 4. Worlds with a light cone")
src = (Path(__file__).parent / "s3_t013_one_world.py").read_text(encoding="utf-8")
ns = dict(np=np, norm=norm, dag=dag, pi=np.pi)
exec(src[src.index("class Rays"):src.index("w8 = W[8]")], ns)                        # the same sphere, sorted by spin about the pole
exec(src[src.index("def couple"):src.index("sizes = [4")], ns)                              # the finite sphere of Sprint 3, as it was
World = ns["World"]
t1, t3 = np.array([[0, 1], [1, 0.]]), np.diag([1., -1])


def empty(mass, top):
    """Angle a of the state that is filled in shell nu, positive hand: (cos a/2, sin a/2). All moves fit if a(nu+1) = 2 b(nu) - a(nu),
    tan b = mass / (nu + 1/2). Of these the one that goes over into the lowest state for short waves."""
    nu = np.arange(1.5, 200000.)
    b = np.arctan2(mass, nu + .5)
    tail = np.zeros(len(nu) + 1)
    tail[-1] = b[-1]                                               # a(nu) - pi = 2 b(nu) - (a(nu+1) - pi), from far out inwards
    for i in range(len(nu) - 1, -1, -1):
        tail[i] = 2 * b[i] - tail[i + 1]
    return nu[:top], np.pi + tail[:top]


def world(L, mass=0., fill=0.):
    """Two copies of the massless sphere, joined by the mass. Returns the ten moves, the place along the pole, and the filled states."""
    w = World(L)
    n = w.size
    K = [np.kron(t3, k) + mass * np.kron(t1, x) for k, x in zip(w.k, w.X)]
    turn = [np.kron(np.eye(2), t) for t in w.T + w.N]
    nu, a = empty(mass, L + 1)
    sea = np.zeros((2 * n, 2 * n))
    for i, e in enumerate(w.e):
        c = a[int(abs(e) - 1.5)]
        v = np.array([math.cos(c / 2), math.sin(c / 2)])
        v = v if e > 0 else v[::-1]
        sea[np.ix_([i, n + i], [i, n + i])] = np.outer(v, v)
    if fill:
        sea = np.kron(np.diag([1., 0]), np.diag((w.e < fill) * 1.)) + np.kron(np.diag([0., 1]), np.diag((-w.e < fill) * 1.))
    return w, K, turn, sea


def misfit(w, K, turn):
    inner = np.tile(abs(w.e) < w.L + 1.4, 2)
    low = top = 0.
    for a in range(4):
        for b in range(a):
            want = -1j * (turn[3 + b] if a == 3 else (1 if (b - a) % 3 == 1 else -1) * turn[3 - a - b])
            bad = abs(com(K[a], K[b]) - want)
            low, top = max(low, bad[:, inner].max()), max(top, bad[:, ~inner].max())
    return low, top


def openness(P, sea):
    v = np.clip(np.linalg.eigvalsh(dag(P) @ sea @ P), 1e-15, 1 - 1e-15)
    return float(-(v * np.log(v) + (1 - v) * np.log(1 - v)).sum()), float(min(v.min(), 1 - v.max()))


MASS = 8.
rows = {}
for name, arg in (("empty, no mass", {}), ("empty, with a mass", dict(mass=MASS)), ("with an ether", dict(fill=2.))):
    for L in (3, 5):
        w, K, turn, sea = world(L, **arg)
        e, V = np.linalg.eigh(np.kron(np.eye(2), w.X[3]))
        room = V[:, e > 0]
        rows[name, L] = dict(fit=misfit(w, K, turn), clear=norm(sea @ sea - sea), turned=max(abs(com(t, sea)).max() for t in turn), pushed=max(abs(com(k, sea)).max() for k in K),
                             rare=openness(room, sea)[1], half=abs(openness(room, sea)[0] / openness(V[:, e <= 0], sea)[0] - 1))
get = lambda q, name: [rows[name, L][q] for L in (3, 5)]
names = ["empty, no mass", "empty, with a mass", "with an ether"]
check("The same law of moves in all three: two pushes make the right turn, up to the last shell", all(max(x[0] for x in get("fit", n)) < 1e-10 for n in names), ", ".join(f"{max(x[0] for x in get('fit', n)):.0e}" for n in names))
check("The whole is settled, turns and shifts leave it alone, and a room is as open as the rest", all(max(get("clear", n) + get("turned", n) + get("half", n)) < 1e-8 for n in names))
check("Both empty states are left alone by all four pushes, too: with a mass as well as without", max(get("pushed", names[0]) + get("pushed", names[1])) < 1e-9, f"{max(get('pushed', names[0])):.0e}, {max(get('pushed', names[1])):.0e}")
check("The ether is not. Its rest is found by whoever moves. The law of moves is the same", min(get("pushed", names[2])) > .5, f"{min(get('pushed', names[2])):.1f}")
check("Nothing in a room of the empty states is settled: no odds are zero or one", min(get("rare", names[0]) + get("rare", names[1])) > 1e-14, ", ".join(f"{x:.0e}" for n in names[:2] for x in get("rare", n)))


def shared(L, mass):
    """What two ends of the world share, and that against the price of one edge, from the blocks sorted by spin about the pole."""
    _, a = empty(mass, L + 1)
    cost = both = 0.
    for lam in range(1, L + 2):
        r = ns["Rays"](L, lam)
        n = len(r.e)
        c = a[(abs(r.e) - 1.5).round().astype(int)] / 2
        up, down = np.where(r.e > 0, np.cos(c), np.sin(c)), np.where(r.e > 0, np.sin(c), np.cos(c))
        filled = np.vstack([np.diag(up), np.diag(down)])               # one filled state for each wave
        side = lambda take: np.kron(np.eye(2), r.U[:, take])
        f = lambda P: openness(P, filled @ filled.T)[0] if P.shape[1] else 0.
        cost += 2 * lam * f(side(r.w > math.cos(1.)))
        both += 2 * lam * (f(side(r.w > math.cos(1.))) + f(side(r.w < -math.cos(1.))) - f(side(abs(r.w) > math.cos(1.))))
    return both, both / cost


SIZES = (8, 16, 32)
ends = {m: [shared(L, m) for L in SIZES] for m in (0., MASS)}
check("What two ends share, against the price of an edge, falls as the world grows, with a mass as well as without", all(x[1] > 1.5 * y[1] for e in ends.values() for x, y in zip(e, e[1:])), "; ".join(", ".join(f"{x[1]:.0e}" for x in e) for e in ends.values()))
check("With the mass the two ends share far less: that is its length", ends[MASS][-1][0] < .1 * ends[0.][-1][0], f"{ends[MASS][-1][0]:.1e} against {ends[0.][-1][0]:.1e}")


def window(mass, top):
    """Lengths in units of the radius: 1/top is the smallest. The mass shows where the filled state is half turned."""
    nu, a = empty(mass, top)
    turned = a - np.pi
    own = [1 / nu[np.argmin(abs(np.tan(np.clip(turned, 0, 1.5)) - 1))]] if mass and turned.max() > np.pi / 4 else []
    marks = [1 / nu[-1], *own, 1.]
    return max(y / x for x, y in zip(marks, marks[1:])), marks


free, held = window(0., 60), window(MASS, 60)
check("With 60 shells: a wide window without the mass, none with it", free[0] >= WIDE > held[0], f"widest {free[0]:.0f} and {held[0]:.1f}; the mass shows at {held[1][1]:.2f} of the radius")
edge = window(40., 60), window(1., 60)
check("But a mass near the smallest or the largest length leaves a wide window", min(e[0] for e in edge) >= WIDE, ", ".join(f"{e[0]:.0f}" for e in edge))

print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
