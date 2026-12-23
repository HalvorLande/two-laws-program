"""Sprint 3, turn 1. Can conditions (b) and (A) go? And must 2a have two lists?

Part 1  (A): what is neither seen nor on the edge. The price law holds exactly if its number
        of alternatives does not depend on what is seen. In a settled whole with contact it is 1.
Part 2  (b) as it was meant, a small ball as the patch of a short-lived viewpoint: false if the
        lifetime is held fixed, true if the volume is.
Part 3  (b) is not needed: cut the small region out and paste it into an empty room.
        What the pasting costs, and which condition is still needed.
Part 4  Viewpoints everywhere, facing every way: a law for the edge is a law for every place.
Part 5  One list for viewpoints and for alternatives? All 16 lists are tried.
Part 6  The chain with both conditions taken out.

Run:  python -B -X utf8 -W error s3_t001_cut_and_paste.py [seed]
"""
import re
import sys
from itertools import chain as both_of, combinations, permutations, product

import numpy as np
import sympy as sp
from scipy.linalg import eigh, expm

from s3_pages import SPRINT2

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 31
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


print("--- 1. (A): seen and edge make up the room")


def entropy(psi, keep):
    """Entropy of some of the parts X, K, O of a pure state (a fourth part, if any, is what is lost)."""
    axes = [i for i in range(psi.ndim) if i not in keep]
    m = np.transpose(psi, list(keep) + axes).reshape(int(np.prod([psi.shape[i] for i in keep])), -1)
    p = np.linalg.svd(m, compute_uv=False) ** 2
    p = p[p > 1e-14]
    return float(-(p * np.log(p)).sum())


def room(edge, hidden, partner):
    """All alternatives (seen m, edge e, hidden x) alike. partner: who knows x: the rest, nobody, or a random mix."""
    alts = [(m, e, x) for m in range(len(edge)) for e in range(edge[m]) for x in range(hidden[m])]
    K = sorted({(m, e) for m, e, _ in alts})
    n, h = len(alts), max(hidden)
    lost = 2 * h                                   # room for what has left the world, if it has
    mix = np.linalg.qr(rng.normal(size=(n * lost, n)))[0].T.reshape(n, n, lost)
    psi = np.zeros((h, len(K), n, lost))
    for i, (m, e, x) in enumerate(alts):
        k = K.index((m, e))
        if partner == "mix":
            psi[x, k] = mix[i] / n ** .5
        else:
            psi[x, k, i if partner == "rest" else k, 0 if partner == "rest" else m * h + x] = n ** -.5
    X, KK, O = 0, 1, 2
    S = lambda *a: entropy(psi, a)
    price = [np.log(edge[m]) - np.log(edge[m] * hidden[m] / n) for m in range(len(edge))]
    return {"whole": S(X, KK, O), "shared": S(X, KK) + S(KK, O) - S(X, KK, O) - S(KK),
            "law broken by": max(price) - min(price), "left": S(X, KK) - S(KK), "X": S(X)}


edges = [int(v) for v in rng.integers(2, 6, 2)]
ghosts = [1, int(rng.integers(2, 4))]
right = room(edges, [1, 1], "rest")
shared = room(edges, ghosts, "rest")
loose = room(edges, ghosts, "nobody")
even = room(edges, [2, 2], "rest")
check("Nothing hidden: the whole is settled, nothing is shared without touching, and the price law holds",
      max(abs(right[k]) for k in ("whole", "shared", "law broken by", "left")) < 1e-9)
check("Hidden alternatives that the rest knows about: the law breaks, and so does contact",
      shared["law broken by"] > .5 and shared["shared"] > .1 and abs(shared["whole"]) < 1e-9, f"law off by {shared['law broken by']:.2f} = log {ghosts[1]}")
check("Hidden alternatives that nobody knows about: the law breaks, and the whole is not settled",
      loose["law broken by"] > .5 and loose["whole"] > .1 and abs(loose["shared"]) < 1e-9)
check("Hidden alternatives that do not depend on what is seen do no harm", even["left"] > .5 and abs(even["law broken by"]) < 1e-9)
mixed = [(room(edges, [int(v) for v in rng.integers(1, 4, 2)], "mix")) for _ in range(12)]
check("In 12 random worlds: what is hidden never exceeds what the whole lacks + what is shared without touching. So with neither, nothing is hidden",
      all(-1e-9 < w["left"] <= w["whole"] + w["shared"] + 1e-9 for w in mixed + [shared, loose, even]) and max(w["left"] for w in mixed) > .5)

print("--- 2. (b) as it was meant: a small ball is the patch of a short-lived viewpoint")
t, l = sp.symbols("t l", positive=True)


def universe(p):
    """An even universe that grows like t^p. Curvature, energy (Einstein), and the exact area of the edge of a life from 1-l to 1+l."""
    a, H = t ** p, p / t
    clock = lambda x: x ** (1 - p) / (1 - p)
    reach, middle = (clock(1 + l) - clock(1 - l)) / 2, (clock(1 + l) + clock(1 - l)) / 2
    size = ((1 - p) * middle) ** (p / (1 - p)) * reach
    return sp.simplify(6 * (sp.diff(a, t, 2) / a + H ** 2)), 3 * H ** 2, sp.simplify((size / l) ** 2)


R_rad, E_rad, A_rad = universe(sp.Rational(1, 2))
R_dust, E_dust, A_dust = universe(sp.Rational(2, 3))
check("Radiation: the edge of a short life has exactly the area it has in empty space, although there is energy inside",
      sp.simplify(A_rad - 1) == 0 and E_rad.subs(t, 1) > 0)
check("Dust: the area falls by R l^2/18, as Gibbons and Solodukhin found (R tau^2/72)",
      sp.series(A_dust, l, 0, 4).removeO().coeff(l, 2) == -R_dust.subs(t, 1) / 18)

nodes, weights = np.polynomial.legendre.leggauss(8)
phi = np.arange(16) * np.pi / 8
sphere = [(np.array([np.sqrt(1 - z * z) * np.cos(f), np.sqrt(1 - z * z) * np.sin(f), z]), w / 32) for z, w in zip(nodes, weights) for f in phi]
eta = np.diag([-1., 1, 1, 1])


def curvature():
    """A random curvature with all the symmetries it should have."""
    R = np.zeros((4,) * 4)
    for _ in range(12):
        A = rng.normal(size=(4, 4))
        A = A + A.T
        R += rng.choice([-1, 1]) * (np.einsum("ac,bd->abcd", A, A) - np.einsum("ad,bc->abcd", A, A))
    return R / abs(R).max()


def ball(R):
    """First-order change of the area of the edge of a small ball (radius 1): same lifetime, and same volume."""
    u = np.array([1., 0, 0, 0])
    life = same = 0
    radius = volume = 0
    for n3, w in sphere:
        n = np.r_[0, n3]
        across = -np.einsum("acbd,ab,c,d", R, np.diag([0., 1, 1, 1]) - np.outer(n, n), n, n) / 3   # h on the sphere
        k = u + n
        delay = -np.einsum("acbd,a,b,c,d", R, k, k, u, u) / 3                                      # h along the ray, same on both cones
        life += w * (across / 2 + 2 * (-delay / 2))
        radius += w * across / 2                                                                   # same distance to the middle
        volume += w * across / 2 * 3 / 5                                                           # integral of r^4 against r^2
    same = radius - 2 / 3 * volume
    ric = np.einsum("ab,acbd->cd", eta, R)
    scalar = np.einsum("ab,ab", eta, ric)
    return life, same, scalar, ric[0, 0] + scalar / 2


R = curvature()
life, same, scalar, G00 = ball(R)
check("Any curvature, same lifetime: the area sees only R, not the energy", abs(life + scalar / 18) < 1e-12 and abs(scalar) > 1e-3)
check("Any curvature, same volume: the area falls by (energy part of Einstein's tensor)/15", abs(same + G00 / 15) < 1e-12 and abs(G00) > 1e-3)
r = sp.Symbol("r")
heat = sp.integrate(4 * sp.pi * r ** 2 * (1 - r ** 2) / 2, (r, 0, 1))
check("So 'area pays for energy' gives Einstein's equation with the volume held fixed, and is false with the lifetime held fixed",
      heat == 4 * sp.pi / 15 and sp.simplify((A_rad - 1) * E_rad) == 0)

print("--- 3. Cut and paste")


def smooth(x):
    x = np.clip(x, 0, 1)
    f = lambda y: np.where(y > 0, np.exp(-1 / np.maximum(y, 1e-9)), 0)
    return f(x) / (f(x) + f(1 - x))


ticks = np.linspace(-1, 1, 401)[1:-1]
bell = np.exp(-1 / (1 - ticks ** 2))
bell /= bell.sum()


def join(n, spin, gentle=True, look=False):
    """A free field in a ball of n cells. Inside it is the field of one empty world, beyond 2n that of another.
    Energy needed for each direction pattern 'spin', in units of hbar x speed / cell."""
    N = int(4.4 * n)
    j = np.arange(1, N + 1.)
    h = (j + .5) ** 2
    K = np.diag((h + np.r_[.25, h[:-1]] + spin * (spin + 1)) / j ** 2)
    K += np.diag(-h[:-1] / (j[:-1] * j[1:]), 1) + np.diag(-h[:-1] / (j[:-1] * j[1:]), -1)
    w2, V = eigh(K)
    w = np.sqrt(w2)
    tau = n / 4 if gentle else 0
    turn = smooth((j - n - tau) / (n - 2 * tau))
    T = V.T @ (turn[:, None] * V)
    s = np.sqrt(w)
    A, B = s[:, None] * T / s, T / s[:, None] * s
    g = lambda o: np.cos(o[..., None] * tau * ticks) @ bell
    al, be = (A + B) / 2 * g(w[:, None] - w), (A - B) / 2 * g(w[:, None] + w)
    M = expm(.5j * np.pi * np.block([[al, be], [be, al]]))
    cost = .5 * (w @ ((abs(M[:N, N:]) ** 2).sum(1) + (abs(M[N:, :N]) ** 2).sum(1)))
    if not look:
        return cost
    C = V / s / 2 ** .5
    new = C @ (M[:N] + M[N:])
    now, before = (new @ new.conj().T).real, 2 * C @ C.T
    i, o = slice(0, n), slice(2 * n, N)
    return abs(now[i, i] - before[i, i]).max() / abs(before).max(), abs(now[o, o] - before[o, o]).max() / abs(before).max(), abs(now[i, o]).max() / abs(before[i, o]).max()


inside, outside, between = join(20, 1, look=True)
check("After pasting, the inside is as before, the outside is empty, and they share nothing", max(inside, outside, between) < 1e-4, f"off by {max(inside, outside, between):.0e}")
total = {(n, g): n * sum((2 * q + 1) * join(n, q, g) for q in range(22)) for n in (8, 16, 24) for g in (True, False)}
price = total[24, True]
check("It costs a finite energy, about 6 hbar c / (size of the region), however fine the cells",
      5 < price < 7 and abs(total[24, True] / total[16, True] - 1) < .02, ", ".join(f"{total[n, True]:.2f}" for n in (8, 16, 24)))
check("A careless cut costs more and more with finer cells, so the gentle way matters", total[24, False] > 1.3 * total[16, False] > 1.6 * total[8, False])
kinds, planck = 118, 1.6e-35
worst = kinds * price * (planck / 1e-6) ** 2
check("For a region of a thousandth of a millimetre and 118 kinds of matter it bends space by less than one part in 10^50", worst < 1e-50, f"{worst:.0e}")


def metric(R, x):
    return eta - np.einsum("acbd,c,d->ab", R, x, x) / 3


def tensor(R4, g):
    gi = np.linalg.inv(g)
    ric = np.einsum("ab,acbd->cd", gi, R4)
    return ric - .5 * g * np.einsum("ab,ab", gi, ric)


def gap(R, x):
    """Difference between the full and the first-order Einstein tensor at x (the metric is quadratic: differences are exact)."""
    e = np.eye(4) / 2
    g = metric(R, x)
    d1 = np.array([metric(R, x + a) - metric(R, x - a) for a in e])
    d2 = np.array([[metric(R, x + a + b) - metric(R, x + a - b) - metric(R, x - a + b) + metric(R, x - a - b) for b in e] for a in e])
    first = .5 * (np.einsum("bcad->abcd", d2) + np.einsum("adbc->abcd", d2) - np.einsum("acbd->abcd", d2) - np.einsum("bdac->abcd", d2))
    low = .5 * (np.einsum("cab->abc", d1) + np.einsum("bac->abc", d1) - np.einsum("abc->abc", d1))
    gi = np.linalg.inv(g)
    full = first + np.einsum("ebc,ef,fad->abcd", low, gi, low) - np.einsum("ebd,ef,fac->abcd", low, gi, low)
    lopsided = max(abs(full + np.einsum("abdc->abcd", full)).max(), abs(full - np.einsum("cdab->abcd", full)).max())
    return abs(tensor(full, g) - tensor(first, eta)).max() / abs(tensor(R, eta)).max(), lopsided


points = rng.normal(size=(40, 4))
points /= np.linalg.norm(points, axis=1)[:, None]
runs = [[gap(R, size * p) for p in points] for size in (.16, .08, .04, .02)]
worst = [max(v for v, _ in run) for run in runs]
check("The full curvature has all the symmetries a curvature must have, also away from the middle", max(v for run in runs for _, v in run) < 1e-12)
check("Einstein: over the whole region the first-order law gets better, four times for each halving, whatever the curvature",
      all(3.4 < a / b < 4.6 for a, b in zip(worst, worst[1:])), ", ".join(f"{v:.1e}" for v in worst))

b, x = sp.symbols("b x")
F = x + b * x ** 3
p = sp.Rational(2, 3)
H, Rt = p / t, R_dust
d = [sp.diff(F, x, i).subs(x, Rt) for i in range(4)]
energy = 3 * H ** 2 * d[1] - (Rt * d[1] - d[0]) / 2 + 3 * H * d[2] * sp.diff(Rt, t)
work = -2 * sp.diff(H, t) * d[1] - d[3] * sp.diff(Rt, t) ** 2 - d[2] * (sp.diff(Rt, t, 2) - H * sp.diff(Rt, t))
off = sp.simplify(energy / (3 * H ** 2) - 1)
check("The world R + b R^3: its first-order law about empty space is Einstein's, and its energy is kept",
      sp.diff(F, x).subs(x, 0) == 1 and sp.diff(F, x, 2).subs(x, 0) == 0 and sp.simplify(sp.diff(energy, t) + 3 * H * work) == 0)
check("But inside matter it breaks Einstein's equation by an amount that no smaller region removes. Only (L) does: b is a built-in length",
      sp.simplify(off * t ** 4 / b).is_number and off != 0 and not off.has(l), f"off by {off}")

print("--- 4. Viewpoints everywhere, facing every way")
q = 5
cells = list(product(range(q), repeat=3))
ways = [v for v in cells if any(v) and next(c for c in v if c) == 1]
flat = lambda v, c: [float((np.dot(v, y) - c) % q == 0) for y in cells]
every = np.linalg.matrix_rank(np.array([flat(v, c) for v in ways for c in range(q)]))
one = np.linalg.matrix_rank(np.array([flat(v, 0) for v in ways]))
check("The law on all flat edges fixes it at every place. The edges of a single viewpoint do not", every == q ** 3 > 3 * one, f"{every} of {q ** 3} against {one}")

print("--- 5. One list for viewpoints and alternatives?")
ITEMS = ("odds", "reach", "apart", "next")


def link(n, right_, left_):
    return np.array([[right_[i] if k == (i + 1) % n else left_[i] if k == (i - 1) % n else 0 for k in range(n)] for i in range(n)], float)


def world(n, who, **own):
    full = 1 - np.eye(n)
    w = {"odds": np.eye(n), "reach": full, "apart": full, "next": np.eye(n)}
    w.update(own)
    return n, who, w


trade = abs(expm(-1j * np.pi / 4 * np.eye(4)[[0, 2, 1, 3]])) ** 2                 # two alike things change each other
flags = lambda n: [(i, k) for i in range(n) for k in ((i + 1) % n, (i - 1) % n)]    # a place, and a way to face
ones = lambda n: [(i,) for i in range(n)]
links4, links3 = link(4, [1] * 4, [1] * 4), link(3, [1] * 3, [1] * 3)
WORLDS = {  # name: (world, is it a viewpoint?, should 2a allow it?)
    "even ring": (world(4, flags(4), reach=links4, next=links4), True, True),
    "fast and slow links": (world(4, flags(4), reach=links4, next=link(4, [9, 1, 9, 1], [1, 9, 1, 9])), True, False),
    "one way round": (world(3, flags(3), reach=links3, next=link(3, [8] * 3, [1] * 3)), True, False),
    "fair die": (world(4, ones(4)), False, True),
    "two alike things trade places": (world(4, ones(4), next=trade), False, True),
    "loaded die": (world(4, ones(4), odds=np.diag([2., 1, 1, 1])), False, False),
    "die that gets stuck": (world(4, ones(4), reach=np.array([[0, 1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 1], [0, 0, 0, 0.]])), False, False),
    "the square": (world(4, [(i, k) for i in range(4) for k in range(4) if i != k], apart=np.array([[0, 1, 2, 1], [1, 0, 1, 2], [2, 1, 0, 1], [1, 2, 1, 0.]])), False, False),
}


def allowed(w, items):
    """Do the moves that keep these items turn any situation into any other?"""
    n, who, has = w
    seen = {who[0]}
    for s in permutations(range(n)):
        if all(np.allclose(has[i][np.ix_(s, s)], has[i]) for i in items):
            seen.add(tuple(s[c] for c in who[0]))
    return set(who) <= seen


lists = list(both_of.from_iterable(combinations(ITEMS, k) for k in range(5)))
verdict = {(name, L): allowed(w, L) for name, (w, _, _) in WORLDS.items() for L in lists}
good = lambda L, eye: all(verdict[name, L] == ok for name, (_, e, ok) in WORLDS.items() if e == eye)
for_eyes, for_answers = [L for L in lists if good(L, True)], [L for L in lists if good(L, False)]
check("No single list judges all eight worlds rightly", not set(for_eyes) & set(for_answers), f"{len(lists)} lists tried")
check("For viewpoints every right list has 'what comes next'. For alternatives exactly one list is right, and it does not",
      for_eyes and all("next" in L for L in for_eyes) and for_answers == [("odds", "reach", "apart")])

print("--- 6. The chain without (b) and (A)")
rows = [[c.strip() for c in line.strip("|").split("|")] for line in (SPRINT2 / "1_chain.md").read_text(encoding="utf-8").split("## 3.")[1].split("## 4.")[0].splitlines()
        if line.startswith("|")][2:]
old = {r[0]: (r[2].split(), r[3].split(), r[4].split()) for r in rows}
new = dict(old)
new["G"] = (old["G"][0] + ["0b", "1a", "2c"], old["G"][1], [c for c in old["G"][2] if c != "(A)"])
new["5"] = (old["5"][0], old["5"][1], [c for c in old["5"][2] if c != "(A)"])
new["7b"] = (["1a", "2b"], ["7", "P", "S", "Z"], ["(L)", "(x)"])


def roots(ch, k, path=()):
    assert k not in path, "circle"
    out = set(ch[k][0]) | set(ch[k][2])
    for up in ch[k][1]:
        out |= roots(ch, up, path + (k,))
    return out


need = {name: {k: roots(ch, k) for k in ch} for name, ch in (("old", old), ("new", new))}
count = lambda which, code: sum(code in v for v in need[which].values())
conditions = {which: sorted({c for v in need[which].values() for c in v if c[0] == "("}) for which in need}
check("The new chain has no circles, 10 conditions instead of 12, and the same 15 clauses",
      (len(conditions["old"]), len(conditions["new"])) == (12, 10) and set(conditions["old"]) - set(conditions["new"]) == {"(A)", "(b)"}
      and len({c for v in need["new"].values() for c in v if c[0] != "("}) == 15)
worse = {k: sorted(need["new"][k] - need["old"][k]) for k in old if need["new"][k] - need["old"][k]}
check("No result needs anything it did not need before", not worse, str(worse) if worse else "35 results compared")
print("       the conditions now: " + ", ".join(f"{c} {count('new', c)}" for c in conditions["new"]))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
