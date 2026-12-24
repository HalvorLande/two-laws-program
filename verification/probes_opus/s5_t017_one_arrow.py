"""Sprint 5, turn 17. Light, memory and heat are one arrow, and it needs no condition.

Part 1  Light: rooms so far lie inside each other. Where one is really larger, there is no way back.
Part 2  Memory: what shares has a past in common. A film run backwards breaks this.
Part 3  Heat: what is open place by place is never less than at the beginning. The difference is all that is shared.
Part 4  What does not turn the arrow: an old hole, a world that shrinks. And what takes it away: a world that lasts for ever.

Run:  python -B -X utf8 -W error s5_t017_one_arrow.py [seed]
"""
import sys
from itertools import combinations

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


norm = np.linalg.norm


def turn(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / abs(np.diag(r)))


def act(op, state, where):
    k = len(where)
    return np.moveaxis(np.tensordot(op.reshape((2,) * (2 * k)), state, (range(k, 2 * k), where)), range(k), where)


def openness(state, where):
    """How open the places in the list are, in bits."""
    where = list(where)
    rest = [i for i in range(state.ndim) if i not in where]
    s = np.linalg.svd(np.transpose(state, where + rest).reshape(2 ** len(where), -1), compute_uv=False) ** 2
    s = s[s > 1e-14]
    return float(-(s * np.log2(s)).sum())


def blank(n):
    state = np.zeros((2,) * n, complex)
    state[(0,) * n] = 1
    return state


shared = lambda s, a, b: openness(s, a) + openness(s, b) - openness(s, list(a) + list(b))

# ---------------------------------------------------------------- 1
print("--- 1. Light")
N = 260
points = rng.uniform(-1, 1, (N, 2))                                            # a random world: places in space and time, light at 45 degrees
points = points[np.argsort(points[:, 1])]
dx, dt = points[:, 0][:, None] - points[:, 0], points[:, 1][:, None] - points[:, 1]
reach = (dt.T >= abs(dx)) & ~np.eye(N, dtype=bool)                             # reach[a, b]: a can have reached b
loops = np.ones((40, 40), bool)                                                # another one, where every moment comes again
rooms = lambda r: r | np.eye(len(r), dtype=bool)
nested, no_return, circle = True, True, True
for r in (rooms(reach), rooms(loops)):
    size = r.sum(0)
    a, b = np.nonzero(r)
    nested &= all((r[:, x] <= r[:, y]).all() for x, y in zip(a[::7], b[::7]))  # if x can have reached y, then all that reached x has reached y
    grew = r & (size[None, :] > size[:, None])
    no_return &= not (grew & r.T).any()
check("If one moment can have reached another, its room so far lies inside the other's. This is only the joining of two ways", nested)
check("Where the room has really grown, there is no way back. Nobody has to put this in. In a circle of time no room grows, and there is no arrow", no_return and (rooms(loops).sum(0) == 40).all())

# ---------------------------------------------------------------- 2
print("--- 2. Memory")
n = 11


def layers(depth):
    return [[((i, i + 1), turn(4)) for i in range(d % 2, n - 1, 2)] for d in range(depth)]


def cones(steps):
    """For each place now: the places at the start that can have reached it."""
    past = [{i} for i in range(n)]
    for step in steps:
        for (a, b), _ in step:
            past[a] = past[b] = past[a] | past[b]
    return past


apart, together, back = [], [], []                                              # back: where the film starts when it runs backwards
for _ in range(6):
    steps = layers(3)
    s = blank(n)
    for i in range(n):
        s = act(turn(2), s, (i,))
    start = s
    for step in steps:
        for where, u in step:
            s = act(u, s, where)
    past = cones(steps)
    for a, b in combinations(range(n), 2):
        i = shared(s, [a], [b])
        (together if past[a] & past[b] else apart).append(i)
        back.append(i)
check("Two places that share have a past in common. Those without one share nothing", max(apart) < 1e-9 and max(together) > .05, f"{len(apart)} pairs without: {max(apart):.0e}; {len(together)} pairs with: up to {max(together):.2f} bits")
check("The same film backwards starts with places that share and have not touched yet. So this tells the two directions apart", max(back) > .05 and max(shared(start, [a], [b]) for a, b in combinations(range(n), 2)) < 1e-9, f"{max(back):.2f} bits")
# a torn note: I hold one half, the other half comes later. And a choice that is made fresh, later
s = blank(6)                                                                   # 0 mine, 1 the other half, 2 3 the later choice and who is told of it, 4 5 me then
s = act(np.array([[1, 1], [1, -1]]) / 2 ** .5, s, (0,))
cnot = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])
s = act(cnot, s, (0, 1))
torn = shared(s, [0], [1])
before = openness(s, [0])
s = act(turn(2), s, (2,))
s = act(cnot, s, (2, 3))
check("I can know something about what comes later, but only by a common past (a torn note). About a choice that is made fresh I know nothing", torn > 1.9 and shared(s, [0, 1], [2, 3]) < 1e-9 and openness(s, [2]) > .01, f"torn note {torn:.1f} bits, fresh choice {abs(shared(s, [0, 1], [2, 3])):.0e}")
check("When the other half comes, the room is less open than before. The room so far has still grown", before > .99 and openness(s, [0, 1]) < 1e-9, f"{before:.1f} bits before, {abs(openness(s, [0, 1])):.1f} after")

# ---------------------------------------------------------------- 3
print("--- 3. Heat")
gap, least, dips, tops = [], [], 0, []
for _ in range(8):
    m = 5                                                                      # five places that are partly open at the start, by partners outside that nobody touches
    s = blank(2 * m)
    for i in range(m):
        x = rng.uniform(.02, .3)
        s = act(np.array([[x ** .5, -(1 - x) ** .5], [(1 - x) ** .5, x ** .5]]), s, (i,))
        s = act(cnot, s, (i, m + i))
    local = lambda v: sum(openness(v, [i]) for i in range(m))
    first, whole = local(s), openness(s, range(m))
    old = first
    for t in range(40):
        a, b = rng.choice(m, 2, replace=False)
        s = act(turn(4), s, (int(a), int(b)))
        now = local(s)
        all_shared = now - openness(s, range(m))
        gap.append(abs(now - first - all_shared))
        least.append(all_shared)
        dips += now < old - 1e-9
        old = now
    tops.append((first, now))
check("What is open place by place = what was open at the beginning + all that is shared now. Shared is never less than nothing, so it is never below the beginning", max(gap) < 1e-9 and min(least) > -1e-9, f"{len(gap)} steps, largest error {max(gap):.0e}")
check("It can go down for a while. What it cannot do is to go below the beginning. This is the arrow of heat", dips > 10 and all(b > a for a, b in tops), f"{dips} of {len(gap)} steps go down; from {np.mean([a for a, _ in tops]):.1f} to {np.mean([b for _, b in tops]):.1f} bits of {m}")
k = 5
s = act(np.array([[1, -1], [1, 1]]) / 2 ** .5, blank(k + 1), (0,))
heat = []
for i in range(1, k + 1):
    s = act(cnot, s, (0, i))
    heat.append((sum(openness(s, [j]) for j in range(k + 1)), shared(s, [0], [i])))
check("Memory and heat are paid in the same coin: each copy of a fact on a blank paper makes one bit more open, place by place", np.allclose([h for h, _ in heat], range(2, k + 2)) and min(x for _, x in heat) > .99, ", ".join(f"{h:.0f}" for h, _ in heat) + " bits after each copy")
even = np.eye(4) / 4
after = cnot @ even @ cnot.T
check("On paper that is open already the copy makes no heat, and no memory", norm(after - even) < 1e-12)

# ---------------------------------------------------------------- 4
print("--- 4. What does not turn it, and what takes it away")
n = 12
s = act(turn(2 ** 8), blank(n), tuple(range(8)))
s = act(turn(2 ** 8), s, tuple(range(4, 12)))
s = act(turn(2 ** 8), s, (0, 1, 2, 3, 8, 9, 10, 11))
out_open, out_local, out_shared = [], [], []
for k in range(1, n + 1):                                                      # the hole gives off one place after the other
    out_open.append(openness(s, range(k)) if k < n else 0.)
    out_local.append(sum(openness(s, [i]) for i in range(k)))
    out_shared.append(out_local[-1] - out_open[-1])
peak = int(np.argmax(out_open)) + 1
check("An old hole: what came out gets more open and then less, down to nothing", abs(peak - n / 2) <= 1 and out_open[0] > .9 and out_open[-2] < 1.01, " ".join(f"{x:.1f}" for x in out_open))
check("But place by place it only goes up, and so does all that is shared. So the arrow does not turn at half time", (np.diff(out_local) > 0).all() and (np.diff(out_shared) > -1e-9).all(), "shared: " + " ".join(f"{abs(x):.1f}" for x in out_shared))
t = np.linspace(.01, .99, 400)
a = np.sin(np.pi * t)                                                          # a world that gets larger and then smaller again
far = np.concatenate([[0], np.cumsum((1 / a[1:] + 1 / a[:-1]) / 2 * np.diff(t))])
check("A world that gets smaller again: what light can have reached goes on growing. Lengths are no arrow", (np.diff(far) > 0).all() and (np.diff(a)[250:] < 0).all())
m = 8
H = rng.normal(size=(2 ** m, 2 ** m))
e, V = np.linalg.eigh(H + H.T)
p = abs(V[0]) ** 2                                                             # the world does not grow and lasts for ever: all moments count alike
mean = (V * p) @ V.T
mu = np.linalg.eigvalsh(mean)
left = m + float((mu[mu > 1e-15] * np.log2(mu[mu > 1e-15])).sum())


def one_place(rho, i):
    r = rho.reshape(2 ** i, 2, 2 ** (m - i - 1), 2 ** i, 2, 2 ** (m - i - 1))
    return np.einsum("aibajb->ij", r)


local = 0
for i in range(m):
    x = np.linalg.eigvalsh(one_place(mean, i))
    local -= float((x * np.log2(x)).sum())
check("A world that lasts for ever in one finite room: every place is as open as it can be. Heat has nowhere to go, and the arrow is gone", local > .97 * m and left < 1.2, f"{local:.2f} of {m} bits open place by place, order left {left:.2f}")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
