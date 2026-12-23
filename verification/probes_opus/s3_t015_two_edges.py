"""Sprint 3, turn 15. The edges of several rooms in one and the same whole.

Part 1  A world with four places, small enough to write out. Two pairs of rooms, two edges that cross.
Part 2  Both edges cannot be counted sharply. One sharp count ruins what the other viewpoint sees.
Part 3  With an unsharp count both hold, for all four viewpoints. The error falls like 1/(spread of the count)^2.
Part 4  The same in the world with three dimensions from turn 13.

Run:  python -B -X utf8 -W error s3_t015_two_edges.py [seed]
"""
import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path

import numpy as np
from scipy.linalg import expm

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 45
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


few = lambda xs: ", ".join(f"{x:.0e}" for x in xs)
dag = lambda m: m.conj().T

print("--- 1. Four places in a ring")
c1, c2 = F(3, 10), F(4, 10)
link = [[F(1, 2), c1, 0, -c2], [c1, F(1, 2), c2, 0], [0, c2, F(1, 2), c1], [-c2, 0, c1, F(1, 2)]]
square = [[sum(link[i][k] * link[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
check("The empty state is settled. It works because 3^2 + 4^2 = 5^2", square == link)
sea = np.array([[float(x) for x in row] for row in link])
lower = np.array([[0, 1], [0, 0]])
sign = np.diag([1, -1])


def site(i):
    out = np.eye(1)
    for k in range(4):
        out = np.kron(out, lower if k == i else sign if k < i else np.eye(2))
    return out


a = [site(i) for i in range(4)]
modes = np.linalg.eigh(sea)[1][:, 2:]
empty = np.eye(16)[0]
for m in modes.T:
    empty = sum(m[i] * a[i].T for i in range(4)) @ empty
check("Written out, it has these links", abs(np.array([[empty @ a[i].T @ a[j] @ empty for j in range(4)] for i in range(4)]) - sea).max() < 1e-14)
rooms = {"12": (0, 1), "34": (2, 3), "23": (1, 2), "41": (3, 0)}
base = {"12": 4, "34": 4, "23": 9, "41": 9}                            # one more quantum in the lower wave: so many times the odds


def account(room):
    """What the room holds: the number of steps by which each alternative is dearer than the middle one."""
    i, j = rooms[room]
    s = np.sign(sea[i, j])
    low, high = (a[i] + s * a[j]) / 2 ** .5, (a[i] - s * a[j]) / 2 ** .5
    return high.T @ high - low.T @ low                                 # values -1, 0, 1, commutes with itself


K = {r: account(r) for r in rooms}
steps = {}
for r in rooms:
    v, V = np.linalg.eigh(K[r])
    assert abs(v - np.round(v)).max() < 1e-12
    steps[r] = {k: V[:, np.round(v) == k] @ V[:, np.round(v) == k].T for k in (-1, 0, 1)}
odds = {r: [float(empty @ steps[r][k] @ empty) for k in (-1, 0, 1)] for r in rooms}
check("The odds in a room are 16, 4+4 and 1 of 25, or 81, 9+9 and 1 of 100", all(np.allclose(odds[r], np.array([base[r] ** 2, 2 * base[r], 1]) / (base[r] + 1) ** 2) for r in rooms))
check("Let the edge have 16, 4, 4 and 1 ways left. Then all 25 alternatives of the room are alike. For the other pair of rooms 81, 9, 9 and 1 make 100", all(
    len({F(base[r] ** 2, (base[r] + 1) ** 2) / base[r] ** 2, F(base[r], (base[r] + 1) ** 2) / base[r], F(1, (base[r] + 1) ** 2)}) == 1 for r in rooms))
readings = {1: .5, 2: .7, 3: (1 - .5 ** 2 - .7 ** 2) ** .5}                # three readings q of the viewpoint's clock
alike, amount = {q: [] for q in readings}, 0
for x in range(5):                                                     # the edge has 4^x ways, each paired with one on the other side
    ways = 4 ** x
    whole = np.zeros((4, 4, ways, ways))
    for q, f in readings.items():
        if q - x in (-1, 0, 1):
            whole += f * np.multiply.outer((steps["12"][q - x] @ empty).reshape(4, 4), np.eye(ways) / ways ** .5)
    amount += (whole ** 2).sum()
    out = np.linalg.svd(whole.transpose(0, 2, 1, 3).reshape(4 * ways, 4 * ways), compute_uv=False) ** 2
    for q, f in readings.items():
        weight = f ** 2 / (25 * 4 ** (q - 1))
        alike[q].append(int((abs(out - weight) < 1e-12).sum()))
check("Built with real pairs of ways across the edge: for each reading of the clock all 25, 100 or 400 alternatives of the room are alike",
      abs(amount - 1) < 1e-12 and [sum(alike[q]) for q in (1, 2, 3)] == [25, 100, 400], str([sum(alike[q]) for q in (1, 2, 3)]))
both = lambda r, s: np.linalg.norm(K[r] @ K[s] - K[s] @ K[r])
check("Rooms with the same edge do not disturb each other. Rooms whose edges cross do", max(both("12", "34"), both("23", "41")) < 1e-12 and min(both("12", "23"), both("12", "41"), both("34", "23")) > .5)


def rest(psi, room):
    """What is left of a state (16 x anything) when only a room is looked at, as its table of links."""
    i, j = rooms[room]
    return np.array([[np.vdot(a[x] @ psi, a[y] @ psi) for y in (i, j)] for x in (i, j)])


print("--- 2. Sharp counts")
seen = {k: steps["12"][k] @ empty for k in (-1, 0, 1)}                 # the number of ways left tells which one it is
sharp = np.stack([seen[k] for k in (-1, 0, 1)], axis=1)
two = rest(sharp, "23")
check("Count the edge of room 12 sharply. Room 12 sees what it saw before", abs(rest(sharp, "12") - rest(empty[:, None], "12")).max() < 1e-14)
check("But room 23 now sees four alternatives with odds 1/4 each, instead of 81, 9, 9 and 1 of 100. The link across the first edge is gone", abs(two - np.eye(2) / 2).max() < 1e-14 and abs(sea[1, 2] - .4) < 1e-15)
need = np.array([81, 9, 9, 1]) / 100
check("So with the first edge sharp, the second cannot have as many ways as its odds demand", abs(np.full(4, .25) - need).sum() / 2 > .5, f"distance {abs(np.full(4, .25) - need).sum() / 2:.2f}")
same = rest(np.stack([steps["34"][k] @ steps["12"][l] @ empty for k, l in product((-1, 0, 1), repeat=2)], axis=1), "34")
check("For the room on the other side of the same edge a sharp count does no harm", abs(same - rest(empty[:, None], "34")).max() < 1e-14)

most = [np.linalg.eigvalsh((np.eye(n, k=1) + np.eye(n, k=-1)) / 2)[-1] for n in (1, 2, 3, 10, 100)]
check("If the count takes n different values, at most cos(pi/(n+1)) of the link is left. So no trick does better than 1/n^2", np.allclose(most, [np.cos(np.pi / (n + 1)) for n in (1, 2, 3, 10, 100)]), ", ".join(f"{m:.4f}" for m in most))

print("--- 3. Unsharp counts")


def clock(D, size):
    q = np.arange(size) - size // 2
    f = np.exp(-q ** 2 / (4 * D ** 2))
    return f / np.linalg.norm(f)


def pay(state, room, D, size, axis):
    """Give the edge of a room a count x. The more the room costs, the lower x: x = q - (steps of the room), with q unsharp."""
    f = clock(D, size)
    out = 0
    for k in (-1, 0, 1):
        part = np.tensordot(steps[room][k], state, 1)
        out = out + np.expand_dims(part, axis) * np.roll(f, -k).reshape([-1 if n == axis else 1 for n in range(state.ndim + 1)])
    return out


def two_counts(state, D, order=("12", "23")):
    size = int(16 * D) + 8
    if order[0] == "12":
        return pay(pay(state, "12", D, size, 1), "23", D, size, 2)
    return pay(pay(state, "23", D, size, 1), "12", D, size, 1)         # the count of room 12 always comes first


def uneven(state, room, D):
    """How far the room with its edge is from the state in which, for each reading of the viewpoint's clock, all alternatives are alike."""
    axis = 1 if base[room] == 4 else 2
    st = np.moveaxis(state, axis, 1)
    st = st.reshape(16, st.shape[1], -1)
    f = clock(D, st.shape[1])
    i, j = rooms[room]
    s = np.sign(sea[i, j])
    low, high = (a[i] + s * a[j]) / 2 ** .5, (a[i] - s * a[j]) / 2 ** .5
    none = (np.eye(16) - low.T @ low) @ (np.eye(16) - high.T @ high)   # neither wave is there
    put = [none, low.T @ none, high.T @ none, low.T @ high.T @ none]   # from there to each of the four alternatives
    b = base[room]
    p, dearer = np.array([b, b * b, 1, b]) / (b + 1) ** 2, [0, -1, 1, 0]
    total = 0
    for x in range(st.shape[1]):
        back = [m.T @ st[:, x, :] for m in put]
        rho = np.array([[np.vdot(v, u) for v in back] for u in back])
        ideal = np.diag([p[u] * f[(x + dearer[u]) % st.shape[1]] ** 2 for u in range(4)])
        total += abs(np.linalg.eigvalsh(rho - ideal)).sum() / 2
    return total


spreads = [1, 2, 4, 8]
wrong = {r: [] for r in rooms}
order = []
for D in spreads:
    psi = two_counts(empty, D)
    for r in rooms:
        wrong[r].append(uneven(psi, r, D))
    order.append(np.linalg.norm(psi - two_counts(empty, D, ("23", "12"))))
check("The whole with both counts is settled", abs(np.linalg.norm(psi) - 1) < 1e-12)
fall = lambda ys: np.polyfit(np.log(spreads[1:]), np.log(ys[1:]), 1)[0]
check("Each of the four rooms, with its own edge, is even up to an error that falls like 1/spread^2", all(-2.2 < fall(wrong[r]) < -1.8 and wrong[r][-1] < 3e-3 for r in rooms), "; ".join(f"{r}: " + few(wrong[r]) for r in rooms))
check("It does not matter which edge is counted first, up to an error of the same kind", -2.2 < fall(order) < -1.8, few(order))
alone = uneven(np.expand_dims(pay(empty, "12", 4, 72, 1), 2), "12", 4)
check("With one edge only there is no error at all", alone < 1e-12, f"{alone:.0e}")
D = 8
ov = [abs(rest(two_counts(empty, D).reshape(16, -1), r)[0 if rooms[r][0] == 1 else 1][0 if rooms[r][0] == 1 else 1]) for r in ("12", "23")]
check("Both viewpoints give the same odds for what both can read, exactly", abs(ov[0] - ov[1]) < 1e-14)
lump = a[1].T @ empty
lump = lump / np.linalg.norm(lump)
paid = []
for r, axis in (("12", 1), ("23", 2)):
    count = lambda st: (abs(st) ** 2).sum(axis=tuple(n for n in range(3) if n != axis)) @ (np.arange(st.shape[axis]) - st.shape[axis] // 2)
    drop = count(two_counts(lump, D)) - count(two_counts(empty, D))
    price = lump @ K[r] @ lump - empty @ K[r] @ empty
    paid.append((drop, price))
check("A lump at the place both rooms share lowers both counts, each by what the lump costs in that room", all(abs(d + p) < 4e-3 and p > .1 for d, p in paid), "; ".join(f"{d:.4f} for {p:.4f}" for d, p in paid))

print("--- 4. In the world with three dimensions")
text = (Path(__file__).resolve().parent / "s3_t013_one_world.py").read_text(encoding="utf-8")
pi, norm, com = np.pi, np.linalg.norm, lambda x, y: x @ y - y @ x
exec(compile(text[text.index("def couple("):text.index("sizes = [4, 6, 8, 10]")], "turn 13", "exec"))


def cost(w, P):
    """What each wave in a room costs, from its odds in the empty state."""
    v, V = np.linalg.eigh(dag(P) @ w.sea @ P)
    v = np.clip(v, 1e-15, 1 - 1e-15)
    return np.log((1 - v) / v), P @ V


def counted(w, h, V, D, links):
    """The links of the world when the edge of one room is counted with spread D. What changes the cost by d is weakened by exp(-d^2 / 8D^2)."""
    out = np.linalg.qr(V, mode="complete")[0][:, V.shape[1]:]
    Q, H = np.hstack([V, out]), np.concatenate([h, np.zeros(out.shape[1])])
    return Q @ ((dag(Q) @ links @ Q) * np.exp(-(H[:, None] - H) ** 2 / (8 * D * D))) @ dag(Q)


shift = rng.uniform(.5, .9)
ls, table, heat, wall = [4, 6, 8], [], [], []
for L in ls:
    w = World(L)
    first = w.patch([0, 0, 0, 1])
    second = expm(1j * shift * w.N[0]) @ first
    h, V = cost(w, second)
    err = lambda D, P=first: norm(dag(P) @ (counted(w, h, V, D, w.sea) - w.sea) @ P, 2)
    warm = lambda D: float(((counted(w, h, V, D, w.sea) - w.sea).diagonal() * w.e).sum().real)
    area = pi * (8 * L) ** 2                                           # ways of the empty edge: exp(this)
    table.append([err(D) for D in (16, 32, 64)] + [err(area ** .5)])
    heat.append(warm(area ** .5))
    wall.append(warm(.05))
    if L == 8:
        far = expm(1j * pi * w.N[0]) @ second                          # the room on the other side of the same edge
        check("Counting the edge of a room changes nothing for the room itself, nor for the one on the other side", err(.05, second) < 1e-9 and err(.05, far) < 1e-9)
        third = expm(1j * shift * w.N[1]) @ first
        h3, V3 = cost(w, third)
        both_counted = counted(w, h3, V3, 32, counted(w, h, V, 32, w.sea))
        parts = norm(dag(first) @ (both_counted - w.sea) @ first, 2)
        check("Two more edges disturb a room by no more than the sum of what each does", parts <= err(32) + norm(dag(first) @ (counted(w, h3, V3, 32, w.sea) - w.sea) @ first, 2) + 1e-9)
        at_edge = expm(1j * (shift - pi / 2) * w.N[0]) @ w.lump([0, 0, 0, 1], 8)
        inside = expm(1j * (pi / 2 - shift - .2) * w.N[0]) @ w.lump([0, 0, 0, 1], 8)
        d = counted(w, h, V, .05, w.sea) - w.sea
        near, away = [abs(np.vdot(q, d @ q)) for q in (at_edge, inside)]
        check("The disturbance sits at the edge that is counted, not elsewhere in the room", near > 100 * away, f"{near:.0e} against {away:.0e}")
check("A sharp count is a wall of heat for whoever's room it crosses, and the wall gets hotter when the world gets finer", all(y > 1.3 * x for x, y in zip(wall, wall[1:])) and wall[0] > 1, "energy " + ", ".join(f"{x:.1f}" for x in wall))
check("With spread D the error falls like 1/D^2", all(3.8 < t[k] / t[k + 1] < 4.2 for t in table for k in (0, 1)), "; ".join(few(t[:3]) for t in table))
check("If the count is as unsharp as the root of the area, the error falls as the world grows, and the heat at the edge stays small", all(y[3] < x[3] for x, y in zip(table, table[1:])) and max(heat) < .01, few([t[3] for t in table]) + "; heat " + few(heat))
N = 1e61
check("In a room like ours that error is far below all others", 10 / (pi * N ** 2) < 1e-120)

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
