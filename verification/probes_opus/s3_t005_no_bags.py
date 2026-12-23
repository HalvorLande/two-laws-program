"""Sprint 3, turn 5. Can an old hole leave something small with many hidden ways?

Part 1  The price that gravity feels counts everything near an edge, also what hovers there.
Part 2  So a thing with many hidden ways would make area too expensive. (Susskind 1995, from our laws.)
Part 3  Losing facts for good takes an infinite room.
Part 4  The firewall puzzle in a small exact world: what fits and what does not.
Part 5  Exactly neutral neutrons: what this does not give.
Part 6  The chain with these changes.

Units: Planck length, Planck mass and hbar are 1. The price of area is 1/4.

Run:  python -B -X utf8 -W error s3_t005_no_bags.py [seed]
"""
import sys
from itertools import product

import numpy as np
from scipy.optimize import brentq

from s3_pages import SPRINT2

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 35
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


pi, eta = np.pi, .25

print("--- 1. What the price of area counts")


def odds_of_matter(cells, own, cost, kinds, per_unit=1, top=2):
    """Count every alternative one by one. Far away there are 0, 1 or 2 units of matter (3 ways for each unit).
    Each unit takes `per_unit` cells from the edge. A cell has `own` ways, and may hold one hovering thing of
    `kinds` kinds, which takes away all but 1/cost of the ways of that cell."""
    count = np.zeros(top + 1, dtype=object)
    for e in range(top + 1):
        for hover in product(range(kinds + 1), repeat=cells - per_unit * e):
            ways = 1
            for h in hover:
                ways *= own if h == 0 else own // cost
            count[e] += 3 ** e * ways
    return count


for own, cost, kinds in ((6, 3, 4), (4, 4, 9)):
    c = odds_of_matter(4, own, cost, kinds)
    felt = [np.log(3 * c[e] / c[e + 1]) for e in range(2)]           # what one unit of matter costs, seen from far away
    all_of_it, edge_only = np.log(own + kinds * own // cost), np.log(own)
    check("Seen from far away, the price of a cell counts its own ways and what hovers there", np.allclose(felt, all_of_it) and abs(felt[0] - edge_only) > .3,
          f"felt {felt[0]:.4f}, all {all_of_it:.4f}, edge alone {edge_only:.4f}")
    check("The edge has at least one way of its own, so what hovers can never have more than the whole price", np.log(1 + kinds / cost) <= felt[0] + 1e-12)

print("--- 2. No thing with many hidden ways")
most = lambda m, R: 2 * pi * m * R + eta * pi * R ** 2            # a thing of radius R takes up pi R^2 of the edge (Gemini, turn 6)


def area_loss(M, R, l):
    """Exact: a thin shell of mass M at rest at distance R from the edge of an empty room of size l. How much area/4 is lost?"""
    r = l * np.cos(R / l)
    root = np.sin(R / l) - M / r                                     # square root of the outer size of time, by Israel's rule
    mu = r * (np.sin(R / l) ** 2 - root ** 2) / 2
    if root <= 0 or 27 * mu ** 2 >= l ** 2:
        return None
    edge = brentq(lambda x: x - 2 * mu - x ** 3 / l ** 2, r, l)
    return pi * (l ** 2 - edge ** 2)


l = 1e4
loss = [area_loss(m, R, l) / (2 * pi * m * R) for m, R in ((1e-3, 50), (1e-3, 200), (1e-2, 200))]
check("A thing of mass m at distance R from the edge costs 2 pi m R. Exact solution for a light shell", max(abs(x - 1) for x in loss) < .01, ", ".join(f"{x:.4f}" for x in loss))
wall = 4 * l ** 2 / 250 ** 2
heaviest = brentq(lambda M: 1. if area_loss(M, 250, l) is None else -1., 1e-3, 1e4)
check("My first proof fails: a wall of them, one for each piece of edge, is too heavy to stay. One must count from the even state",
      area_loss(wall, 250, l) is None and heaviest < wall, f"wall {wall:.0f}, most {heaviest:.0f}")
hot = lambda S, m, R: np.logaddexp(0, S - 2 * pi * m * R) / (pi * R ** 2)      # visible openness for each unit of edge, one thing at most in each cell
grid = np.linspace(1, 2000, 400)
check("The rule log N <= 2 pi m R + pi R^2/4 is what 'hovering stuff has at most the whole price' says", all(hot(most(m, R), m, R) < eta * (1 + 1e-6) + 1 / R ** 2 and hot(most(m, R) + 2, m, R) > eta for m in (.5, 1, 5) for R in (10, 100, 1000)))
check("Holes themselves obey it, and only just: at the distance of their own radius nothing is to spare but pi R^2/4",
      all(abs(most(m, 2 * m) - 4 * pi * m ** 2 - pi * m ** 2) < 1e-9 * m ** 2 and np.all(most(m, 2 * m + grid) > 4 * pi * m ** 2) for m in (1, 10, 1e6)))
sun = 9.14e37
rows = [(R, most(1, R), np.sqrt(most(1, R) / pi)) for R in (10, 100, 1000)]
for R, S, r in rows:
    print(f"       counted at {R:>4} Planck lengths: at most {S:>8.0f} units of hidden openness, what a hole of radius {r:.0f} has")
check("A remnant of the Sun's hole would need 10^71 times more than allowed, also where all rules are safe", 4 * pi * sun ** 2 / rows[-1][1] > 1e71, f"{4 * pi * sun ** 2:.1e} against {rows[-1][1]:.1e}")
print(f"       in the middle of our room the same count would allow {2 * pi * 1e61:.0e}: only the edge gives a good limit")
stay, go = (lambda a, n: a * n / (1 + a * n)), .01
check("One who stays and one who jumps in must agree on the odds that a remnant is there. So both must count the hidden ways",
      abs(stay(go, 5) - stay(go, 5000)) > .5 and abs(brentq(lambda n: stay(go, n) - stay(go, 5000), 1, 1e5) - 5000) < 1e-3)

print("--- 3. Losing facts for good takes an infinite room")


def asked_from(step, look, ticks):
    """How many independent questions can be answered from moment t on, for each t."""
    n = len(step)
    out, power = [], np.eye(n)
    for t in range(ticks):
        rowsp, p = [], power
        for _ in range(n):
            rowsp.append(look @ p)
            p = p @ step
        out.append(int(np.linalg.matrix_rank(np.vstack(rowsp), tol=1e-7)))
        power = power @ step
    return out


n = 7
turn = np.linalg.qr(rng.normal(size=(n, n)))[0]
look = rng.normal(size=(1, n))
leak = turn @ np.diag([1.] * 5 + [0.] * 2) @ np.linalg.qr(rng.normal(size=(n, n)))[0]   # two directions fall into a closed world
a = asked_from(turn, look, 5)
check("All moments alike: what can be asked from now on can also be asked from any later moment on", len(set(a)) == 1 and a[0] == n, str(a))
c = asked_from(leak, look, 6)
check("If something is lost, later moments are poorer than earlier ones. In a finite room that has to end", c[0] > c[1] and len(set(c[1:])) == 1 and c[-1] == 5, str(c))
rowlen = {k: asked_from(np.eye(k, k=-1), np.eye(k)[-1:], k + 2) for k in (3, 6, 12)}
check("A row where each tick loses one fact can go on for as many ticks as it is long. Only an endless row can do it forever, with all moments alike",
      all(v == [k - t if t < k else 0 for t in range(k + 2)] for k, v in rowlen.items()))
wait = np.log(3e122) / 2
check("A life that ends is no way out: until some 140 sizes of the room before the end, the count is the same to less than one", 3e122 * np.exp(-2 * wait) <= 1.0001 and 130 < wait < 150, f"{wait:.0f}")

print("--- 4. The firewall puzzle")
ln2 = np.log(2)


def S(v, keep):
    """Openness of some parts of a settled whole."""
    m = np.moveaxis(v, keep, range(len(keep))).reshape(int(np.prod([v.shape[k] for k in keep])), -1)
    p = np.linalg.svd(m, compute_uv=False) ** 2
    p = p[p > 1e-15]
    return float(-(p * np.log(p)).sum())


bell = np.eye(2).reshape(-1) / 2 ** .5
P = np.outer(bell, bell)
both = np.kron(P, np.eye(2)) + np.kron(np.eye(2), P)
check("Three separate parts cannot do it: the outgoing quantum is not one with its partner inside AND with the early radiation", abs(np.linalg.eigvalsh(both)[-1] - 1.5) < 1e-12, "1.5 of 2 at best")


def hole(h, early):
    """Hole with 2^h ways. It has swallowed the partners of `early` old quanta and of one new. Parts: hole, early, new."""
    g = rng.normal(size=(2 ** max(h, early + 1),) * 2) + 1j * rng.normal(size=(2 ** max(h, early + 1),) * 2)
    v = np.linalg.qr(g)[0][:2 ** h, :2 ** (early + 1)]
    v = v / np.linalg.norm(v)
    return v.reshape(2 ** h, 2 ** early, 2)


def far_hand(v):
    """How well can one, by acting on the early radiation only, do what a flip of the partner inside does? 1 = perfectly."""
    flipped = v[:, :, ::-1]                                          # flip the partner inside = flip the label of the new pair
    x, y = (w.transpose(0, 2, 1).reshape(-1, v.shape[1]) for w in (v, flipped))
    return float(np.linalg.svd(x.conj().T @ y, compute_uv=False).sum())


young, old = hole(8, 1), hole(4, 8)
for name, v in (("young", young), ("old", old)):
    share = [S(v, [2]) + S(v, [k]) - S(v, [k, 2]) for k in (0, 1)]
    print(f"       {name}: new quantum open {S(v, [2]) / ln2:.3f} of 1, shares {share[0] / ln2:.3f} with the hole and {share[1] / ln2:.3f} with the early radiation, far hand {far_hand(v):.3f}")
    check(f"{name}: what the new quantum shares with the two others is exactly twice its own openness", abs(sum(share) - 2 * S(v, [2])) < 1e-9)
shared = lambda v, k: (S(v, [2]) + S(v, [k]) - S(v, [k, 2])) / ln2
check("From outside, a young and an old hole give the same heat, so the rule for heat does not care about the puzzle", min(S(young, [2]), S(old, [2])) > .98 * ln2)
check("But the partner has moved: young holes have it inside, old holes in the early radiation", shared(young, 0) > 1.9 and shared(old, 1) > 1.9)
check("The radiation is never more open than the hole has ways", S(old, [1, 2]) <= 4 * ln2 + 1e-9 < 9 * ln2)
gap = [np.mean([1 - far_hand(hole(3, e)) for _ in range(6)]) for e in range(4, 9)]
fall = np.exp(np.polyfit(range(5), np.log(gap), 1)[0])
check("The real problem: with an old hole, somebody far away could change what one meets inside, and each new old quantum halves the error. With a young hole not",
      .4 < fall < .6 and gap[-1] < .03 and far_hand(young) < .2, f"error {gap[0]:.3f} to {gap[-1]:.3f}, factor {fall:.2f} each")

print("--- 5. The neutron")
need = {q: np.log(2 * 46 / q) for q in (1e-21, 1e-23, 1e-28)}
small = {q: np.sqrt(s / 4 / pi) for q, s in need.items()}
print("       " + ", ".join(f"charge {q:.0e}: a hole of radius {2 * small[q]:.1f} must have more than {need[q]:.0f}" for q in need))
check("What a tiny charge needs is allowed by the limit in part 2. So exact neutrality still needs the area rule down to four Planck lengths",
      all(need[q] < min(most(small[q], R) for R in (6, 10)) for q in need) and all(3.5 < 2 * m < 5 for m in small.values()))

print("--- 6. The chain")
table = [[c.strip() for c in line.strip("|").split("|")] for line in (SPRINT2 / "1_chain.md").read_text(encoding="utf-8").split("## 3.")[1].split("## 4.")[0].splitlines()
         if line.startswith("|")][2:]
old_chain = {r[0]: (r[2].split(), r[3].split(), r[4].split()) for r in table}
new = {k: (list(a), list(b), [x for x in c if x not in ("(A)", "(v)")]) for k, (a, b, c) in old_chain.items()}
new["G"] = (["0a", "0b", "0c", "0e", "1a", "2a", "2c"], ["C", "H", "J2"], ["(E)", "(w)"])
new["7b"] = ([], ["7", "8", "11", "C", "J2", "P"], ["(L)", "(m)"])
new["kept"] = (["0c", "1a"], ["H"], ["(E)"])
new["hole"] = (["1a", "1b", "2a", "2b"], ["5", "7b", "C", "J", "Z"], ["(E)"])
new["17"] = ([], ["hole"], [])
new["18"] = (["0a"], ["P", "1", "hole", "kept"], [])


def roots(ch, k, path=()):
    assert k not in path, "circle"
    out = set(ch[k][0]) | set(ch[k][2])
    for above in ch[k][1]:
        out |= roots(ch, above, path + (k,))
    return out


was, now = {k: roots(old_chain, k) for k in old_chain}, {k: roots(new, k) for k in new}
codes = lambda t: sorted({c for v in t.values() for c in v if c[0] == "("})
clauses = {c for v in now.values() for c in v if c[0] != "("}
check("No circles, all 15 clauses in use, 8 conditions left", len(clauses) == 15 and set(codes(was)) - set(codes(now)) == {"(A)", "(b)", "(v)", "(u)"} and len(codes(now)) == 8)
gain = {k: now[k] - was[k] - {"(k)", "(m)"} for k in old_chain}
check("The new roads bring no condition that was not there, but (k) and (m) for the five from turn 3", not any(c[0] == "(" for v in gain.values() for c in v))
print("       " + ", ".join(f"{c} {sum(c in v for v in now.values())}" for c in codes(now)))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
