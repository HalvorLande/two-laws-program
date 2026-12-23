"""Sprint 4, turn 5. What is left of the long road to relativity, and four attacks on 'cone'.

Part 1  What reaches far, without speaking of particles.
Part 2  Things that meet only through the ripples themselves: at second order, at every place.
Part 3  A room with dark energy: ripples with a mass of the size of the room.
Part 4  The flow of a side is the boost: a short proof in place of steps 10 and 11.
Part 5  The chain.

Run:  python -B -X utf8 -W error s4_t005_the_short_road.py [seed]
"""
import itertools
import sys
from math import erf

import numpy as np

from s3_pages import SPRINT3

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 71
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def kernel(rows, sizes):
    """How many independent solutions a linear condition has. Every column is measured against the size of its own terms."""
    a = np.concatenate(rows) / np.concatenate(sizes).max(0)
    return int((np.linalg.svd(a, compute_uv=False) < 1e-9).sum())


print("--- 1. What reaches far")
mu, wm = np.polynomial.legendre.leggauss(4000)
mu, wm = (mu + 1) * 30, wm * 30                                                        # masses from 0 to 60
slopes = []
for _ in range(20):
    atom, spread = rng.uniform(.2, 2), rng.uniform(.5, 3)                              # odds for mass zero, and a smooth spread of masses
    power_ = rng.uniform(.3, 2)
    pull = lambda r: atom + spread * (wm * mu ** (power_ - 1) * np.exp(-mu * r)).sum()  # r x influence at distance r
    slopes.append(np.log((pull(4.) - atom) / (pull(8.) - atom)) / np.log(2) - power_)
check("An influence is a sum over masses with odds that are never negative (C and rel, no particles). Only the odds for mass zero give 1/r. All the rest falls off faster",
      max(abs(np.array(slopes))) < .02, f"the rest falls with one more power for each power in the odds, to {max(abs(np.array(slopes))):.0e}")

print("--- 2. Things that meet only through ripples")
where = rng.uniform(-1.5, 1.5, (3, 3))
width = rng.uniform(.4, .8, 3)
f = rng.uniform(.3, 2, 3)


def lump(i, x):
    d = np.linalg.norm(x - where[i], axis=-1)
    return np.exp(-d ** 2 / (2 * width[i] ** 2)) / (2 * np.pi * width[i] ** 2) ** 1.5


def field(x, f):
    d = np.linalg.norm(x[..., None, :] - where, axis=-1)
    return -(f * np.vectorize(erf)(d / (np.sqrt(2) * width)) / d).sum(-1)


e = 2e-3 * np.eye(3)


def slope(x, f):
    return np.stack([(8 * (field(x + e[i], f) - field(x - e[i], f)) - field(x + 2 * e[i], f) + field(x - 2 * e[i], f)) / (12 * 2e-3) for i in range(3)], -1)


def stress(x, f):
    s = slope(x, f)
    return (s[..., :, None] * s[..., None, :] - np.eye(3) * (s ** 2).sum(-1)[..., None, None] / 2) / (4 * np.pi)


spots = rng.uniform(-1.5, 1.5, (12, 3))


def leak(f, own):
    """How far the source of the ripples is from being kept, at every place: every thing i counts with f_i, the field with `own`."""
    s = slope(spots, f)
    forces = np.array([-f[i] * lump(i, spots)[:, None] * s for i in range(3)])         # what the field does to each thing
    wind = sum((stress(spots + 5 * e[i], f)[:, i] - stress(spots - 5 * e[i], f)[:, i]) / (10 * 2e-3) for i in range(3))
    return np.linalg.norm(np.tensordot(f, forces, 1) + own * wind) / np.linalg.norm(forces)


g = 1.3
cases = {"all like the field": leak(np.full(3, g), g), "one feels nothing": leak(np.array([g, 0, g]), g), "alike, but not like the field": leak(np.full(3, .8), g), "all different": leak(f, g)}
check("At second order the source must be kept at every place, with the field's own share. That works only if every thing has the strength with which the field acts on itself, or none at all. No collisions, no flying past",
      max(list(cases.values())[:2]) < 1e-3 and min(list(cases.values())[2:]) > .02, "; ".join(f"{k}: {v:.0e}" for k, v in cases.items()))
F0 = rng.normal(size=3)
both = [abs(f1 * f1 * f2 * F0 - f2 * f1 * f2 * F0).max() for f1, f2 in ((g, g), (g, 1.5 * g))]
check("Summed over two bodies the field's share drops out, and Gemini's rule comes back: the total is kept only for equal strengths", both[0] == 0 and both[1] > 0)

print("--- 3. A room with dark energy")
eps5 = np.zeros((5,) * 5)
for perm in itertools.permutations(range(5)):
    eps5[perm] = round(np.linalg.det(np.eye(5)[list(perm)]))
low5 = np.diag([1., -1, -1, -1, -1])


def bivector(n):
    a = rng.normal(size=(n, n))
    return a - a.T


def room_forms(L):
    """Everything a room with dark energy can make of the ten totals L of a body, up to a high power. As a vector with 5 parts, and as a table like L itself."""
    Ld = low5 @ L @ low5
    u = np.einsum("abcde,bc,de->a", eps5, Ld, Ld)
    c2, c4 = np.sum(L * Ld), u @ low5 @ u
    scal = [1, c2, c2 ** 2, c4]
    cube = L @ low5 @ L @ low5 @ L
    dual = np.einsum("abcde,c,de->ab", eps5, low5 @ u, Ld)
    return np.array([u * s for s in scal]).T, np.array([m.ravel() * s for m in (L, cube, dual) for s in scal]).T


rows, sizes, plain, plain_size = ([], []), ([], []), ([], []), ([], [])
for _ in range(40):
    a, b = bivector(5), bivector(5)
    parts = [room_forms(x) for x in (a + b, a, b)]
    for k in (0, 1):
        rows[k].append(parts[0][k] - parts[1][k] - parts[2][k])
        sizes[k].append(sum(abs(p[k]) for p in parts))
        plain[k].append(parts[1][k])
        plain_size[k].append(abs(parts[1][k]))
zero = [kernel(plain[k], plain_size[k]) for k in (0, 1)]                              # combinations that are nothing but zero, written in two ways
ways = [kernel(rows[k], sizes[k]) - zero[k] for k in (0, 1)]
check("Ripples without mass let the outside read ten numbers of a body in such a room. One way fits, the same strength for all, as in flat space. Ripples with the special mass sqrt(2)/room would let it read five. No way fits",
      ways == [0, 1], f"ways: {ways[1]} for ten numbers, {ways[0]} for five. Left out: {zero[1]} and {zero[0]} combinations that are zero for every body")
tau = np.linspace(-1, 1, 9)
heavy = np.array([np.sinh(tau), np.cosh(tau)])
light = np.array([tau, 1 + 0 * tau, tau])
change = lambda x: np.ptp(np.gradient(x, tau, axis=1, edge_order=2)[:, 1:-1], axis=1).max()
check("The five numbers exist only for matter without any size or mass, like light: for a flash they stay the same, for a heavy thing they change",
      change(light) < 1e-12 and change(heavy) > .3, "and such matter still feels one strength for all, so one cone")


def exchange(J1, J2, k, m2):
    """What two sources do to each other by ripples of mass m, times (k^2 - m^2)."""
    eta = np.diag([1., -1, -1, -1])
    P = eta - np.outer(k, k) / m2
    return np.einsum("ab,ac,bd,cd->", J1, P, P, J2) - np.einsum("ab,ab->", J1, P) * np.einsum("ab,ab->", J2, P) / 3


def extra(df, m, size=1.):
    """Extra pull compared to gravity when the strengths of two things differ by df, in a meeting of the given size."""
    k = np.array([.3, .8, .5, -.4]) / size
    u = np.array([1.2, .3, -.4, .2])
    J = np.outer(u, u)                                                                # the part that is not kept
    w = np.linalg.svd(k[None])[2][1:]
    clean = sum(np.outer(a, a) * c for a, c in zip(w, (1., .4, .7)))                  # a source that is kept: k_a J^ab = 0
    base = exchange(clean, clean, k, m ** 2)
    return abs(exchange(clean + df * J, clean + df * J, k, m ** 2) / base - 1)


ms = np.array([1e-2, 1e-3, 1e-4])
limit = []
for m in ms:
    lo, hi = -20., 0.
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if extra(10 ** mid, m) < 1 else (lo, mid)
    limit.append(10 ** lo)
power_law = np.polyfit(np.log(ms), np.log(limit), 1)[0]
check("Ripples with a tiny mass m may act a little differently on different things. But then they pull harder and harder at short distance. To stay weaker than gravity itself the difference must be below about (m x size)^2",
      abs(power_law - 2) < .02, f"power {power_law:.3f}; with m = 1.4/room and 1 metre: {limit[-1] / ms[-1] ** 2 * 2e-52:.0e}")

print("--- 4. The flow of a side is the boost")
eta = np.diag([1., -1, -1, -1])
eps4 = np.zeros((4,) * 4)
for perm in itertools.permutations(range(4)):
    eps4[perm] = round(np.linalg.det(np.eye(4)[list(perm)]))


def flat_forms(P, B):
    """Everything flat space can make of the ten totals of a body that looks like a set of boosts and turns."""
    Pd, Bd = eta @ P, eta @ B @ eta
    star = lambda m: np.einsum("abcd,cd->ab", eps4, eta @ m @ eta) / 2
    W = np.einsum("abcd,b,cd->a", eps4, Pd, Bd) / 2
    N_ = B @ Pd
    wedge = lambda a, b: np.outer(a, b) - np.outer(b, a)
    shapes = [B, star(B), wedge(P, W), star(wedge(P, W)), wedge(P, N_), star(wedge(P, N_))]
    return np.array([m.ravel() * s for m in shapes for s in (1, P @ Pd, W @ eta @ W)]).T


add, add_size, still, still_size, plain4, plain4_size = [], [], [], [], [], []
for _ in range(40):
    (P1, B1), (P2, B2) = ((rng.normal(size=4), bivector(4)) for _ in range(2))
    parts = [flat_forms(P1 + P2, B1 + B2), flat_forms(P1, B1), flat_forms(P2, B2)]
    add.append(parts[0] - parts[1] - parts[2])
    add_size.append(sum(abs(p) for p in parts))
    plain4.append(parts[1])
    plain4_size.append(abs(parts[1]))
    s = rng.normal(size=4)
    moved = flat_forms(P1, B1 + np.outer(s, P1) - np.outer(P1, s))
    still.append(moved - parts[1])
    still_size.append(abs(moved) + abs(parts[1]))
nothing = kernel(plain4, plain4_size)
adds, stays = kernel(add, add_size) - nothing, kernel(add + still, add_size + still_size) - nothing
check("Take the flow of a side minus the boost along it. It adds up over bodies, depends on the totals only, and does not change when the side is shifted. Nothing of that kind exists but zero. So the flow is the boost",
      (adds, stays) == (2, 0), f"{adds} ways that add up (the boosts and turns themselves, and their mirror partners), {stays} of them do not change under a shift. Left out: {nothing} combinations that are zero for every body")

print("--- 5. The chain")
text = (SPRINT3 / "1_chain.md").read_text(encoding="utf-8").split("## 3.")[1].split("## 4.")[0]
cells = [[c.strip() for c in l.strip("|").split("|")] for l in text.splitlines() if l.startswith("|")]
old = {r[0]: (r[2].split(), r[3].split(), r[4].split()) for r in cells if len(r) == 7 and r[0] != "Id" and not r[0].startswith("-")}


def with_cone(chain):
    new = {}
    for key, (laws, rests, under) in chain.items():
        if "(B)" in under:
            rests, under = rests + ["cone"], [c for c in under if c != "(B)"]
        new[key] = (laws, rests, under)
        if key == "H":
            new["rel"] = (["2a", "1b"], ["C", "H", "moves"], ["(E)"])
        if key == "S":
            new["cone"] = (["1a"], ["rel", "S", "P", "C"], ["(L)"])
    return new


def short(chain):
    """Steps 10 and 11 go. 'rel' takes the place of 11, and 'flow' says that the flow of a side is the boost."""
    new = {}
    for key, (laws, rests, under) in chain.items():
        if key in ("10", "11"):
            continue
        if key == "8":
            laws, rests, under = [], ["rel", "H", "6"], []
        elif "11" in rests:
            rests = [r for r in rests if r not in ("10", "11")] + ["rel"] + (["flow"] if key in ("9", "13", "16") else [])
        new[key] = (laws, rests, under)
        if key == "7":
            new["flow"] = ([], ["rel", "C", "P", "S", "5", "7"], [])
    return new


def follow(chain):
    needs, depth = {}, {}
    for key, (laws, rests, under) in chain.items():
        assert all(r in needs for r in rests), (key, [r for r in rests if r not in needs])
        needs[key] = set(laws) | set(under) | set().union(*(needs[r] for r in rests))
        depth[key] = 1 + max((depth[r] for r in rests), default=0)
    return needs, depth


chains = {"Sprint 3": old, "turn 3": with_cone(old), "short road": short(with_cone(old))}
sums = {}
for name, chain in chains.items():
    needs, depth = follow(chain)
    everything = set().union(*needs.values())
    sums[name] = (len(chain), len(everything), max(depth.values()), sum("(E)" in v for v in needs.values()), sum("(L)" in v for v in needs.values()), max(depth, key=depth.get))
    last = needs
check("Without steps 10 and 11 the chain still closes: no circle, the same 14 inputs, one row less",
      sums["turn 3"][:2] == (41, 14) and sums["short road"][:2] == (40, 14) and sums["Sprint 3"][:2] == (39, 15), "; ".join(f"{k}: {v[0]} rows, {v[1]} inputs, depth {v[2]}, (E) {v[3]}, (L) {v[4]}" for k, v in sums.items()))
same = {k: last[k] == follow(chains["turn 3"])[0][k] for k in last if k in chains["turn 3"]}
check("No result needs anything new. What each needs from the laws is the same or less",
      all(last[k] <= follow(chains["turn 3"])[0][k] for k in last if k in chains["turn 3"]), "less for: " + (" ".join(k for k, v in same.items() if not v) or "none"))
naive = dict(chains["short road"])
naive = {k: (l, [r for r in rs if r != "flow"], u) for k, (l, rs, u) in naive.items() if k != "flow"}
check("Without 'flow' the count is the same, so the count cannot show that it is needed. It is: 9 and 13 use that the flow of a side moves regions as a boost does", len(follow(naive)[0]) == 39)

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
