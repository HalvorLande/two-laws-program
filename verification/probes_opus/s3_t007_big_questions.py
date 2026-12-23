"""Sprint 3, turn 7. Two conditions about matter: (k) small parts, and (x) fields down to the blur.

Part 1  From any half space, empty space reaches everything, also if questions cannot be cut into small parts.
Part 2  Rings are different from balls, and it does no harm.
Part 3  What a least width needs, and what it does not.
Part 4  Old holes: nothing lost is not the same as given back soon. (Gemini, turn 6)
Part 5  The chain with these changes.

Run:  python -B -X utf8 -W error s3_t007_big_questions.py [seed]
"""
import sys

import numpy as np

from s3_pages import SPRINT2

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 37
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


pi = np.pi
print("--- 1. Big questions reach everything")
N, a, mass = 600, .1, 1.
p = 2 * pi * np.fft.fftfreq(N, a)
omega = np.sqrt(mass ** 2 + (2 / a * np.sin(p * a / 2)) ** 2)
x = a * (np.arange(N) - N // 2)


def question(center, size, shape):
    """A question that takes up `size` and has no smaller parts. Outside that stretch it is exactly nothing."""
    y = (x - center) / size
    inside = abs(y) < .5
    return np.where(inside, np.exp(-1 / np.maximum(.25 - y ** 2, 1e-9)) * np.exp(4) * (1 + shape * y), 0)


def acts(f, weight):
    """What asking f does to empty space: one quantum with these amplitudes. `weight` is how it depends on energy."""
    return np.fft.fft(f) * weight


def missed(targets, asked, fine=1e-11):
    """Which part of the targets cannot be reached by combining what is asked?"""
    q, s, _ = np.linalg.svd(np.array(asked).T, full_matrices=False)
    q = q[:, s > fine * s[0]]
    return [np.linalg.norm(t - q @ (q.conj().T @ t)) ** 2 / np.linalg.norm(t) ** 2 for t in targets]


size, shape = 2., rng.uniform(-1, 1)
far = lambda c, w: acts(question(c, size, shape), w)
half = np.arange(1.0, 14.0, a)                                      # all questions of size 2 that lie in x > 0
halves = [omega ** -.5, omega ** .5]                                # the field and how fast it changes
asked = [far(c, w) for c in half for w in halves]
targets = [far(-1 - d, halves[0]) for d in (0, .5, 1, 2)]            # the same question, asked on the other side
left = missed(targets, asked)
check("Questions of size 2 on one side reach the same question on the other side, though they have no smaller parts",
      left[0] < .02 and left[1] < .08 and left == sorted(left), "missed: " + ", ".join(f"{m:.1e}" for m in left))
better = [missed(targets[2:3], asked, f)[0] for f in (1e-2, 1e-4, 1e-6, 1e-8, 1e-11)]
check("The finer one combines them, the less is missed, also further away", better == sorted(better, reverse=True) and better[0] > 5 * better[-1], ", ".join(f"{m:.2f}" for m in better))
few = [missed(targets[1:2], [far(c, w) for c in half[:k] for w in halves])[0] for k in (5, 20, 60, 130)]
check("The more places on one side, the better", few == sorted(few, reverse=True) and few[0] > 5 * few[-1], ", ".join(f"{m:.1e}" for m in few))
none = missed(targets[1:], [far(c, w) for c in half for w in (np.ones(N), omega ** 2)])
check("It is positive energy that does it. Without it, nothing on the other side is reached", min(none) > .999, f"missed: {min(none):.4f}")
one_kind = missed(targets[:1], [far(c, halves[0]) for c in half])[0]
check("The field alone is not enough, one must also ask how fast it changes", one_kind > 20 * left[0], f"missed: {one_kind:.1e}")

print("--- 2. Rings and balls")


def rank2(rows):
    rows, r = [int("".join(map(str, v)), 2) for v in rows], 0
    while rows:
        top = max(rows)
        rows.remove(top)
        if top:
            r += 1
            bit = 1 << (top.bit_length() - 1)
            rows = [v ^ top if v & bit else v for v in rows]
    return r


def loops(cells):
    """Closed loops along the edges of some square cells: how many are there, and how many come from single cells?"""
    edges = sorted({e for i, j in cells for e in (("h", i, j), ("h", i, j + 1), ("v", i, j), ("v", i + 1, j))})
    points = sorted({q for k, i, j in edges for q in ((i, j), (i + 1, j) if k == "h" else (i, j + 1))})
    ends = np.zeros((len(points), len(edges)), int)
    for n, (k, i, j) in enumerate(edges):
        ends[points.index((i, j)), n] = ends[points.index((i + 1, j) if k == "h" else (i, j + 1)), n] = 1
    small = np.zeros((len(cells), len(edges)), int)
    for m, (i, j) in enumerate(cells):
        for e in (("h", i, j), ("h", i, j + 1), ("v", i, j), ("v", i + 1, j)):
            small[m, edges.index(e)] = 1
    return len(edges) - rank2(ends), rank2(small)


ball = [(i, j) for i in range(5) for j in range(5)]
ring = [c for c in ball if c not in {(2, 2), (2, 1), (1, 2), (2, 3), (3, 2)}]
check("In a ball every loop is made of small ones. In a ring one loop is not (Gemini's worry)", loops(ball) == (25, 25) and loops(ring)[0] - loops(ring)[1] == 1, f"ball {loops(ball)}, ring {loops(ring)}")
hole = [c for c in ball if c not in ring]
rim = {}
for i, j in hole:                                                   # the loop around the hole runs along edges of the ring only
    for e in (("h", i, j), ("h", i, j + 1), ("v", i, j), ("v", i + 1, j)):
        rim[e] = rim.get(e, 0) ^ 1
rim = {e for e, n in rim.items() if n}
sides = lambda cells: [{("h", i, j), ("h", i, j + 1), ("v", i, j), ("v", i + 1, j)} for i, j in cells]
every = sorted(set().union(*sides(ball)))
made = lambda cells: rank2([[int(e in q) for e in every] for q in sides(cells) + [rim]]) - rank2([[int(e in q) for e in every] for q in sides(cells)])
check("But the ring lies in a ball. There the extra loop is made of small ones, so it is asked somewhere after all", rim <= set().union(*sides(ring)) and made(ring) == 1 and made(ball) == 0)

print("--- 3. A least width")


def openness(L):
    """How open one half of a chain is, for a field with almost no mass. Length L on each side."""
    n = 2 * L
    K = 2 * np.eye(n) - np.eye(n, k=1) - np.eye(n, k=-1)
    w, v = np.linalg.eigh(K)
    X, P = (v / np.sqrt(w)) @ v.T / 2, (v * np.sqrt(w)) @ v.T / 2
    c = np.sqrt(np.abs(np.linalg.eigvals(X[:L, :L] @ P[:L, :L]).real))
    c = c[c > .5 + 1e-12]
    return float(((c + .5) * np.log(c + .5) - (c - .5) * np.log(c - .5)).sum())


got = [openness(L) for L in (50, 100, 200)]
layer = np.diff(got)
check("Each time the distance to the cut is halved, a field adds the same openness: (ln 2)/6", max(abs(layer - np.log(2) / 6)) < 1e-3, ", ".join(f"{v:.4f}" for v in layer) + f" against {np.log(2) / 6:.4f}")
eta = .25
hover = lambda cost: np.log1p(np.exp(-cost))                         # openness of one cell that may hold one thing
box = 2 * pi * np.sqrt(3) * pi                                       # cost of one light quantum in a box as wide as its distance
check("The rough count of one thing in one cell never says more than the field has", 0 < hover(2 * pi * pi) < layer.min())


def price(width, cost):
    r = width * 2. ** np.arange(0, 60)
    return float((hover(cost(r)) / r ** 2).sum())


natural = lambda r: box * np.ones_like(r)
widths = [10. ** -k for k in range(0, 13)]
sharp = [price(w, natural) for w in widths]
least = max(w for w, c in zip(widths, sharp) if c > eta)
check("If things can be pinned down at the natural cost at every distance, the price has no limit. So there is a least width",
      sharp[-1] > 1e6 * eta and sharp[0] < eta and all(b > 50 * q for q, b in zip(sharp, sharp[1:])), f"with this rough count: more than {least:.0e} Planck lengths")
stubborn = lambda r: box * np.maximum(1, 1 / r)
check("But things could be harder to pin down near the cut. Then the price stays finite, however sharp the cut", max(price(w, stubborn) for w in widths) < eta and abs(price(1e-12, stubborn) - price(1e-6, stubborn)) < 1e-12)

print("--- 4. Old holes")
modes = 16
energy = np.sort(rng.uniform(-1.5, 1.5, modes - 1))
H = np.zeros((modes, modes))
H[np.arange(1, modes), np.arange(1, modes)] = energy
H[0, 1:] = H[1:, 0] = .25
w, v = np.linalg.eigh(H)
here = lambda t: abs((v[0] ** 2 * np.exp(-1j * np.outer(np.atleast_1d(t), w))).sum(1)) ** 2
reach = np.linalg.matrix_rank(np.array([v[0] * w ** k for k in range(modes)]) / np.array([1.5 ** k for k in range(modes)])[:, None], tol=1e-13)
soon, late = here(np.linspace(8, 25, 200)).mean(), here(np.linspace(0, 40000, 400001)[100:]).max()
check("In a finite whole a lost fact comes back, but it may take far longer than the hole lives (Gemini)", reach == modes and soon < .3 and late > 2 * soon, f"soon {soon:.2f}, at best much later {late:.2f}")

print("--- 5. The chain")
table = [[c.strip() for c in line.strip("|").split("|")] for line in (SPRINT2 / "1_chain.md").read_text(encoding="utf-8").split("## 3.")[1].split("## 4.")[0].splitlines()
         if line.startswith("|")][2:]
old = {r[0]: (r[2].split(), r[3].split(), r[4].split()) for r in table}
check("Only step 5 ever used the least width", [k for k, v in old.items() if "M" in v[1]] == ["5"] and [k for k, v in old.items() if "(x)" in v[2]] == ["M"])
check("(k) was named in steps 9, 10 and 13 only", [k for k, v in old.items() if "(k)" in v[2]] == ["10", "9", "13"])
gone = {"(A)", "(v)", "(k)", "(x)"}
new = {k: (list(l), list(r), [c for c in cs if c not in gone]) for k, (l, r, cs) in old.items()}
new["5"] = ([], ["C", "G", "H", "P"], ["(L)", "(w)"])
new["M"] = (["2a", "2c"], ["C", "H", "J"], ["(E)"])
new["7b"] = ([], ["7", "8", "11", "C", "J2", "P"], ["(L)", "(m)"])
new["reach"] = (["0c", "0d", "0e"], ["C", "H", "6", "8"], ["(E)"])
for k in ("10", "9", "13"):
    new[k][1].append("reach")
new["kept"] = (["0c", "1a"], ["H"], ["(E)"])
new["hole"] = (["1a", "1b", "2a", "2b"], ["5", "7b", "C", "J", "Z"], ["(E)"])
new["17"] = ([], ["hole"], [])
new["18a"] = (["0a"], ["P", "1", "kept"], [])
new["18b"] = ([], ["18a", "hole"], ["(n)"])
del new["18"]


def roots(ch, k, path=()):
    assert k not in path, "circle"
    out = set(ch[k][0]) | set(ch[k][2])
    for above in ch[k][1]:
        out |= roots(ch, above, path + (k,))
    return out


now, was = {k: roots(new, k) for k in new}, {k: roots(old, k) for k in old}
codes = sorted({c for v in now.values() for c in v if c[0] == "("})
clauses = {c for v in now.values() for c in v if c[0] != "("}
check("No circles, all 15 clauses in use, 7 conditions left", len(clauses) == 15 and codes == ["(E)", "(L)", "(a)", "(m)", "(n)", "(p)", "(w)"], f"{len(new)} arrows")
extra = {k: {c for c in now[k] - was[k] if c[0] == "("} for k in new if k in was}
check("Compared with Sprint 2 no arrow needs a condition it did not need, but (m) for four of them", all(v <= {"(m)"} for v in extra.values()) and sum(bool(v) for v in extra.values()) <= 5,
      ", ".join(k for k, v in extra.items() if v))
print("       " + ", ".join(f"{c} {sum(c in v for v in now.values())}" for c in codes))

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
