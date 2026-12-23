"""Sprint 4, turn 1. Condition (B): can relativity for all matter be had before step 5, and does (B) then follow?

Part 1  What comes next, for someone in the empty room, fixes the law of motion of all matter.
Part 2  Countermodel: the empty room and every single thing look alike to all, but two things together do not.
Part 3  How exact must "alike" be? As exact as gravity is weak. A finite room can do that.
Part 4  What one far-reaching influence can couple to, if relativity holds for everything.
Part 5  Light that splits in two rays: it needs a built-in length, or odds below zero.
Part 6  The chain: two new rows, and no circle.

Run:  python -B -X utf8 -W error s4_t001_moves_act_on_everything.py [seed]
"""
import itertools
import re
import sys

import numpy as np

from s3_pages import SPRINT3

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 61
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def turn(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / abs(np.diag(r)))


print("--- 1. What comes next")
D = 6
lines = [v / np.linalg.norm(v) for v in rng.normal(size=(D * D + 14, D)) + 1j * rng.normal(size=(D * D + 14, D))]


def joint(law, state, seen=lambda v: v):
    """Odds of 'a now, and b later', for all pairs of questions, as someone sees them whose questions are turned by `seen`."""
    a = np.array([seen(v) for v in lines])
    now = np.einsum("ai,ij,aj->a", a.conj(), state, a).real
    return now[:, None] * abs(np.einsum("bi,ij,aj->ba", a.conj(), law, a)).T ** 2


p = rng.dirichlet(np.ones(D))
W = turn(D)
settled = np.outer(W[:, 0], W[:, 0].conj())
gaps, same = [], []
for state in ((W * p) @ W.conj().T, settled, np.eye(D) / D):
    law, V = turn(D), turn(D)
    other = V @ state @ V.conj().T
    good, bad = V @ law @ V.conj().T, V @ law @ V.conj().T @ np.diag(np.exp(1j * np.r_[.1, np.zeros(D - 1)]))
    here = joint(law, state)
    same.append(abs(here - joint(good, other, lambda v: V @ v)).max())
    gaps.append(abs(here - joint(bad, other, lambda v: V @ v)).max())
check("If two viewpoints have the same odds for 'a now, then b', the move between them turns one law of motion into the other. A change of the law by one small phase shows",
      max(same) < 1e-14 and min(gaps) > 1e-4, f"same law {max(same):.0e}, changed law {min(gaps):.0e} at least, for a mixed, a settled and an even room")
ranks = []
for state in ((W * p) @ W.conj().T, settled, np.eye(D) / D):
    after = np.array([(np.outer(v, v.conj()) @ state @ np.outer(v, v.conj())).ravel() for v in lines])
    ranks.append(int(np.linalg.matrix_rank(after, 1e-10)))
few = np.array([(np.outer(v, v) @ np.eye(D) / D @ np.outer(v, v)).ravel() for v in np.eye(D)])
check("The reason: asking questions in the empty room prepares everything there is. What is left after an answer spans all states. With questions of one kind only it does not",
      ranks == [D * D] * 3 and np.linalg.matrix_rank(few) == D, f"{ranks[0]} of {D * D}, with one kind of question {np.linalg.matrix_rank(few)}")

print("--- 2. A world where only two things together tell")
SHELLS, k = 16, 1.0                                 # one kind of quanta in a room with one direction, waves m = 0 ... SHELLS - 1
m = np.arange(SHELLS)
up1 = np.diag(np.sqrt((m[1:]) * (m[1:] - 1 + 2 * k)), -1)
en1 = np.diag(m + k)
one = np.eye(SHELLS)
two = lambda A: np.kron(A, one) + np.kron(one, A)
E2, U2 = two(en1), two(up1)
D2 = U2.T
low = (m[:, None] + m[None, :]).ravel() < SHELLS - 1                   # nothing here touches the last shell
casimir = E2 @ E2 - (U2 @ D2 + D2 @ U2) / 2
kinds = [j * (j - 1) for j in 2 * k + np.arange(SHELLS - 1)]
small = casimir[np.ix_(low, low)]
values, vectors = np.linalg.eigh(small)
fair = np.zeros_like(casimir)
fair[np.ix_(low, low)] = (vectors * np.exp(-values / 9)) @ vectors.T  # the pull depends only on how the two move relative to each other
unfair = np.diag((np.add.outer(m, m) <= 2).ravel().astype(float))     # a pull that acts below a certain energy only
inner = (m[:, None] + m[None, :]).ravel() < SHELLS - 3
off = lambda pull: np.linalg.norm((U2 @ pull - pull @ U2)[np.ix_(inner, inner)])
turns_ = lambda pull: np.linalg.norm(E2 @ pull - pull @ E2)
check("Two pulls between two things. Both leave the empty room, every single thing and all turns alone. Only one of them is the same for viewpoints that move",
      off(fair) < 1e-9 and off(unfair) > .5 and turns_(fair) < 1e-9 and turns_(unfair) < 1e-12 and np.allclose(sorted(set(np.round(values, 6)))[:5], kinds[:5]),
      f"change under a boost: {off(fair):.0e} and {off(unfair):.1f}")


def run(law, start, t=.7):
    w, v = np.linalg.eigh(law)
    return v @ (np.exp(-1j * w * t) * (v.conj().T @ start))


w_, v_ = np.linalg.eigh(1j * (U2 - D2) / 2)
boost = (v_ * np.exp(.25j * w_)) @ v_.conj().T                         # both things, seen by someone who moves
start = np.kron(np.exp(-1.6 * m), np.exp(-1.3 * m) * (-1.) ** m)
start = start / np.linalg.norm(start)
seen = [np.linalg.norm(boost @ run(E2 + pull, start) - run(boost @ E2 @ boost.conj().T + pull, boost @ start)) for pull in (0 * fair, fair, unfair)]
check("So 'what comes next' tells who moves in the second world, and in the first it does not. Without that item on the list of 2a, relativity for matter would not follow",
      seen[0] < 1e-9 and seen[1] < 1e-3 and seen[2] > 50 * seen[1], f"no pull {seen[0]:.0e}, fair pull {seen[1]:.0e}, unfair pull {seen[2]:.1e}")

print("--- 3. How exact is 'alike' in a finite room?")


def misfit(shells, size, smooth=True):
    """Two boosts, forth and back, against the turn they should make, for a lump of given size on a ring with waves up to `shells`."""
    n = np.arange(-shells, shells + 1)
    # generators on a ring: K1, K2 = (cos, sin) with half of the energy on each side, J = turn. Massless waves of weight 1/2
    step = np.diag(n[:-1] + .5, -1).astype(complex)
    K1, K2 = (step + step.conj().T) / 2, (step - step.conj().T) / 2j
    J = np.diag(n)
    lump = np.exp(-(size * n) ** 2 / 2) if smooth else np.sinc(size * n / np.pi)
    lump = lump / np.linalg.norm(lump)
    return np.linalg.norm(((K1 @ K2 - K2 @ K1) + 1j * J) @ lump) / np.linalg.norm(J @ lump)


rows = [(q, misfit(200, q / 200), misfit(200, q / 200, False), 1 / q ** 2) for q in (2, 4, 6, 8, 12)]
check("The misfit sits in the last shell. For smooth lumps it falls faster than any power of the size, and from a few least lengths on it is far below the strength of gravity. For lumps with sharp edges it is not",
      all(b < a for (_, a, _, _), (_, b, _, _) in zip(rows, rows[1:])) and rows[2][1] < rows[2][3] / 100 and rows[-1][1] < 1e-14 and all(s > g for _, _, s, g in rows[1:]),
      "; ".join(f"size {q}: smooth {a:.0e}, sharp {s:.0e}, gravity {g:.0e}" for q, a, s, g in rows))

print("--- 4. What a far-reaching influence can couple to")
g4 = np.diag([1., -1, -1, -1])


def ball(mass, mom):
    return np.r_[np.sqrt(mass ** 2 + mom @ mom), mom]


def boosted(p, v):
    gam = 1 / np.sqrt(1 - v @ v)
    vp = v @ p[1:]
    return np.r_[gam * (p[0] + vp), p[1:] + ((gam - 1) * vp / (v @ v) + gam * p[0]) * v]


def collision(m1, m2, out=None):
    """Two things meet, seen by someone who moves. Momenta in, momenta out. All in units of the first mass."""
    out = out or (m1, m2)
    total = np.sqrt(sum(x ** 2 for x in (m1, m2))) + sum(out) + rng.uniform(.5, 2)
    a = lambda x, y: np.sqrt((total ** 2 - (x + y) ** 2) * (total ** 2 - (x - y) ** 2)) / (2 * total)
    n1, n2 = (u / np.linalg.norm(u) for u in rng.normal(size=(2, 3)))
    v = rng.normal(size=3)
    v *= rng.uniform(.2, .7) / np.linalg.norm(v)
    return [boosted(ball(x, s * a(m1, m2) * n1), v) for x, s in ((m1, 1), (m2, -1))], [boosted(ball(x, s * a(*out) * n2), v) for x, s in ((out[0], 1), (out[1], -1))]


def allowed(h, masses, meetings):
    """How many ways things can couple to a quantum with h units of spin along its flight. By relativity, sum of f p^(h-1) must be kept in every collision."""
    rows_ = []
    for i, j, o, l in meetings:
        for _ in range(6):
            ins, outs = collision(masses[i], masses[j], (masses[o], masses[l]))
            for idx in itertools.combinations_with_replacement(range(4), h - 1):
                row = np.zeros(len(masses))
                for kind, p4, s in ((i, ins[0], 1), (j, ins[1], 1), (o, outs[0], -1), (l, outs[1], -1)):
                    row[kind] += s * np.prod([p4[x] for x in idx])
                rows_.append(row / (1e-30 + abs(row).max() if h > 1 else 1))
    sv = np.linalg.svd(np.array(rows_), compute_uv=False)
    return len(masses) - int((sv > 1e-7).sum())


mass = [0., 0., 1., .3, 2.]                         # light turning right, light turning left, three kinds of matter
name = ["R", "L", "a", "b", "c"]
bounce = [(0, 2, 0, 2), (1, 2, 1, 2), (2, 3, 2, 3), (3, 4, 3, 4)]      # who bounces off whom
table = {h: allowed(h, mass, bounce) for h in (1, 2, 3, 4)}
check("Spin 1 may couple to every kind in its own way (charges). Spin 2 has one single way: the same for all, also for light that turns right and left. Spin 3 and 4 have none",
      table == {1: 5, 2: 1, 3: 0, 4: 0}, ", ".join(f"spin {h}: {n}" for h, n in table.items()))
apart = {h: allowed(h, mass, bounce[:2] + bounce[3:]) for h in (2, 3)}
check("Two groups that never meet may each have their own. But then neither can tell that the other is there, and by 1a it is not",
      apart == {2: 2, 3: 0}, f"two groups: {apart[2]} ways")


def ways_of(h):
    rows_ = []
    for i, j, o, l in bounce:
        for _ in range(4):
            ins, outs = collision(mass[i], mass[j], (mass[o], mass[l]))
            for x in range(4):
                row = np.zeros(5)
                for kind, p4, s in ((i, ins[0], 1), (j, ins[1], 1), (o, outs[0], -1), (l, outs[1], -1)):
                    row[kind] += s * p4[x]
                rows_.append(row)
    _, s, v = np.linalg.svd(np.array(rows_))
    return v[-1]


f = ways_of(2)
ripples = rng.normal(size=3)                        # three kinds of ripples, each with a strength of its own
F = np.outer(ripples, f)
unseen = np.linalg.svd(F)[0][:, 1:]
check("And with several kinds of such ripples, only one mixture of them touches anything. The other mixtures touch nothing at all, so by 1a they are not there. No second cone",
      np.ptp(f) / abs(f).max() < 1e-7 and np.linalg.matrix_rank(F, 1e-7) == 1 and abs(unseen.T @ F).max() < 1e-7, f"strengths {np.round(f / f[0], 9)}")

print("--- 5. Light that splits")
h_ = 1e-3                                            # step for second differences
lap = lambda fn, x, y: (fn(x + h_, y) + fn(x - h_, y) + fn(x, y + h_) + fn(x, y - h_) - 4 * fn(x, y)) / h_ ** 2
spots = [(r * np.cos(t), r * np.sin(t)) for r, t in zip(rng.uniform(1, 2, 12), rng.uniform(0, 6.28, 12))]
cos2 = lambda x, y: (x * x - y * y) / (x * x + y * y)
pattern = {"same for all, log b": lambda x, y: .5 * np.log(x * x + y * y),
           "split, 1/b^2": lambda x, y: cos2(x, y) / (x * x + y * y),
           "split, no length": cos2,
           "split, log b": lambda x, y: cos2(x, y) * .5 * np.log(x * x + y * y)}
size_ = {n: max(abs(lap(fn, *s)) for s in spots) for n, fn in pattern.items()}
check("Far from its source an influence without a length is smooth: it obeys the wave equation, so the delay it gives obeys Laplace's across the ray. A delay that differs for two ways to swing can do that only if it falls like 1/b^2. Then its strength has a length squared in it",
      size_["same for all, log b"] < 1e-5 and size_["split, 1/b^2"] < 1e-4 and size_["split, no length"] > .9 and size_["split, log b"] > .05,
      "; ".join(f"{n}: {v:.0e}" for n, v in size_.items()))

q = np.geomspace(.01, 100, 60)
positive = [q ** 2 * (rng.exponential(size=8)[:, None] / (q ** 2 + (10 ** rng.uniform(-3, 2, 8))[:, None] ** 2)).sum(0) for _ in range(200)]
check("The split without a length would need an influence that goes like 1/q^4 at long waves. With odds that are never negative, q^2 times the influence can never fall with q. For 1/q^4 it falls",
      min(np.diff(x).min() for x in positive) > -1e-12 and np.diff(q ** 2 / q ** 4).max() < 0)
mu = 1e-3
almost = (1 / q[20:] ** 2 - 1 / (q[20:] ** 2 + mu ** 2)) / mu ** 2
check("It is the difference of two influences, one of them with odds below zero. Quantum theory (C) forbids that",
      abs(almost * q[20:] ** 4 - 1).max() < 1e-2)

# all that one far-reaching quantum of helicity h can do to light: keep the way it swings (+,-) or flip it (+,+). Relativity fixes the power of the momenta: |sum of helicities|
gravity_like = {(h, flip) for h in range(-6, 7) for flip in (0, 2) if abs(h + flip) == 2}
check("Of all helicities, only four cases are as strong as gravity at all wave lengths: 2 and -2 without a flip, 0 and -4 with one. Beyond 2, nothing can couple to what weighs (known theorem). Helicity 0 flips light with a factor q^2, so it does not act far away",
      gravity_like == {(2, 0), (-2, 0), (0, 2), (-4, 2)} and table[4] == 0)
b_sun, compton = 6.96e8, 3.86e-13
check("Nature has such a split, by known theory: electrons in empty space make light split near a star, with the electron's length in the strength. At the edge of the sun it is far too small to see. So (B) holds as well as (L) does, and not better",
      1e-46 < (compton / b_sun) ** 2 / 137 / np.pi < 1e-44, f"compared to the bending by the sun: {(compton / b_sun) ** 2 / 137 / np.pi:.0e}")

print("--- 6. The chain")
text = (SPRINT3 / "1_chain.md").read_text(encoding="utf-8").split("## 3.")[1].split("## 4.")[0]
cells = [[c.strip() for c in l.strip("|").split("|")] for l in text.splitlines() if l.startswith("|")]
chain = {r[0]: (r[2].split(), r[3].split(), r[4].split()) for r in cells if len(r) == 7 and r[0] != "Id" and not r[0].startswith("-")}
new = {}
for key, (laws, on, under) in chain.items():
    if "(B)" in under:
        on, under = on + ["cone"], [c for c in under if c != "(B)"]
    new[key] = (laws, on, under)
    if key == "H":
        new["rel"] = (["2a", "1b"], ["C", "H", "moves"], ["(E)"])
    if key == "P":
        new["cone"] = (["1a"], ["rel", "P", "C"], ["(L)"])


def needs(ch):
    out, seen_ = {}, []
    for key, (laws, on, under) in ch.items():
        assert all(o in out for o in on), (key, on)                   # every arrow comes from above, so there is no circle
        out[key] = set(laws) | set(under) | set().union(*(out[o] for o in on)) if on else set(laws) | set(under)
    return out


before, after_ = needs(chain), needs(new)
inputs = lambda ch: sorted(set().union(*needs(ch).values()))
count = lambda ch, c: sum(c in v for v in needs(ch).values())
above = lambda ch, key: set(ch[key][1]).union(*(above(ch, o) for o in ch[key][1])) if ch[key][1] else set()
check("With the two new rows there is no circle: nothing above 'cone' comes from step 5 or later",
      not above(new, "cone") & {"5", "6", "7", "8", "7b", "10", "11", "reach", "M", "hole", "dark", "G", "J2"}, " ".join(sorted(above(new, "cone"))))
check("If both rows hold, (B) is gone and nothing else comes in: 12 clauses and 2 conditions",
      len(inputs(chain)) == 15 and len(inputs(new)) == 14 and set(inputs(chain)) - set(inputs(new)) == {"(B)"} and all(after_[x] == before[x] - {"(B)"} for x in chain),
      f"{len(new)} rows, (E) {count(new, '(E)')}, (L) {count(new, '(L)')}")
broken = dict(new)
broken["rel"] = (["2a"], ["C", "H", "moves", "11"], ["(E)"])
try:
    needs(broken)
    caught = False
except AssertionError:
    caught = True
check("The same test finds the old circle, if 'rel' is taken from step 11", caught)

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
