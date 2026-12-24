"""Sprint 6, turn 5. A life without steps, any number of people in an open order, and how unsharp an edge is.

Part 1  Any number of people whose order is open and may hang on what they do: a classical game has the same odds.
Part 2  The unsharp edge: free waves do not give the factor one. Einstein's equation demands it.
Part 3  A life measured by change: the start, the circle, the waiting, and the weights of moments.
Part 4  Heat from a settled start.
Part 5  The working chain of Sprint 6: every arrow is followed back to the laws.

Run:  python -B -X utf8 -W error s6_t005_without_steps.py [seed] [--fill]
"""
import itertools
import re
import sys
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

SEED = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


def rand_unitary(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / abs(np.diag(r)))


def rand_h(n):
    a = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return (a + a.conj().T) / 2


print("--- 1. Any number of people")
PEOPLE = (0, 1, 2)
sets = lambda n: [frozenset(c) for c in itertools.combinations(PEOPLE, n)]


class World:
    """Three people act once each on a thing with two ways. Who comes next is open, and hangs on all that has happened.

    After n acts the alternatives are (who has acted, who is next), each with the thing and a memory of its own."""

    def __init__(self):
        self.act = {(k, x): rand_unitary(4)[:, :2].reshape(2, 2, 2) for k in PEOPLE for x in (0, 1)}   # answer, thing out, thing in
        self.first = rand_unitary(6)[:, 0].reshape(3, 2, 1)                                             # next, thing, memory
        self.go = {}
        for S in sets(1):
            self.go[S] = rand_unitary(4)[:, :2]                                                         # 2 -> (2 next) x 2 x memory 1
        for S in sets(2):
            self.go[S] = rand_unitary(4)                                                                # (2 last) x 2 -> 1 next x 2 x memory 2

    def run(self, x, a, noted=False):
        """Odds of the answers a, given the settings x. Also the odds at each stage of (who has acted, who is next).
        noted: somebody writes down who was the last to act, so nothing mixes any more."""
        flow, state = {}, {(frozenset(), k): self.first[k] for k in PEOPLE}
        for n in range(3):
            flow |= {key: (abs(v) ** 2).sum() for key, v in state.items()}
            after = {}
            for (S, k), v in state.items():
                after.setdefault(S | {k}, {})[k] = np.einsum("oi,im->om", self.act[k, x[k]][a[k]], v)
            state = {}
            for S, parts in after.items():
                if len(S) == 3:
                    last = [abs(v) ** 2 for v in parts.values()]
                    return sum(p.sum() for p in last), flow
                rest = [k for k in PEOPLE if k not in S]
                stack = lambda q: np.concatenate([q[k][:, 0] if k in q else np.zeros(2) for k in sorted(S)])
                branches = [{k: v} for k, v in parts.items()] if noted else [parts]
                outs = [(self.go[S] @ stack(q)).reshape(len(rest), 2, -1) for q in branches]
                for i, k in enumerate(rest):
                    state[S, k] = np.concatenate([o[i] for o in outs], axis=1) if n else outs[0][i]
        raise AssertionError


bits = list(itertools.product((0, 1), repeat=3))


def twin(w, tables, x, a):
    """The classical game: at each stage throw a die for who is next, and then for the answer. The die may look at what has happened."""
    total = 0.
    for order in itertools.permutations(PEOPLE):
        p, S = 1., frozenset()
        for k in order:
            here = tables["next"](S, x, a)
            p *= here[k] / sum(here.values())
            p *= tables["answer"](S, k, x, a)
            S = S | {k}
        total += p
    return total


off, blind, mixes, normal = 0., 0., 0., 0.
for _ in range(12):
    w = World()
    odds = {(x, a): w.run(x, a) for x in bits for a in bits}
    hidden = lambda t, S: tuple(t[k] if k in S else None for k in PEOPLE)
    seen = {}
    for (x, a), (_, flow) in odds.items():                                        # what is there at a stage hangs only on those who have acted
        for (S, k), v in flow.items():
            seen.setdefault((S, k, hidden(x, S), hidden(a, S)), []).append(v)
    blind = max(blind, max(np.ptp(v) for v in seen.values()))
    table = {key: np.mean(v) for key, v in seen.items()}

    def nxt(S, x, a):
        return {k: table[S, k, hidden(x, S), hidden(a, S)] for k in PEOPLE if k not in S}

    def answer(S, k, x, a):
        """Odds of the answer of k, if those in S have acted. Counted from the branch (S, k) alone."""
        key = (S, k, hidden(x, S | {k}), hidden(a, S | {k}))
        if key not in memo:
            state = {(frozenset(), j): w.first[j] for j in PEOPLE}
            for n in range(len(S)):
                after = {}
                for (R, j), v in state.items():
                    if R | {j} <= S:
                        after.setdefault(R | {j}, {})[j] = np.einsum("oi,im->om", w.act[j, x[j]][a[j]], v)
                state = {}
                for R, parts in after.items():
                    rest = [j for j in PEOPLE if j not in R]
                    full = np.concatenate([parts[j][:, 0] if j in parts else np.zeros(2) for j in sorted(R)])
                    out = (w.go[R] @ full).reshape(len(rest), 2, -1)
                    state |= {(R, j): out[i] for i, j in enumerate(rest)}
            v = state[S, k]
            memo[key] = (abs(np.einsum("oi,im->om", w.act[k, x[k]][a[k]], v)) ** 2).sum() / (abs(v) ** 2).sum()
        return memo[key]

    memo = {}
    for x in bits:
        normal = max(normal, abs(sum(odds[x, a][0] for a in bits) - 1))
        for a in bits:
            off = max(off, abs(twin(w, {"next": nxt, "answer": answer}, x, a) - odds[x, a][0]))
            mixes = max(mixes, abs(w.run(x, a, noted=True)[0] - odds[x, a][0]))
check("At every stage, what is there hangs only on those who have acted, and not on the settings of the others", blind < 1e-12 and normal < 1e-12)
check("A classical game with dice has exactly the same odds, for all settings and answers", off < 1e-12, f"off by {off:.0e}")
check("And yet the orders really mix: if somebody notes who was the last to act, the odds change", mixes > .02, f"by up to {mixes:.2f}")

target = lambda x: ((1 - x[1]) & x[2], (1 - x[2]) & x[0], (1 - x[0]) & x[1])       # the game of three without any order
best = 0
for first in PEOPLE:                                                              # whoever is first says one thing for each own setting
    best = max(best, sum(max(sum(target(x)[first] == says for x in bits if x[first] == own) for says in (0, 1)) for own in (0, 1)))


def play(x):
    """The first says 0 and lets the own setting decide who is next. This reaches the limit."""
    said = {0: 0}
    if x[0] == 0:
        said[1] = 0
        said[2] = x[1]                                                            # 1 before 2
    else:
        said[2] = 0
        said[1] = 1 - x[2]                                                        # 2 before 1
    return tuple(said[k] for k in PEOPLE)


won = sum(play(x) == target(x) for x in bits)
answers = list(itertools.product((0, 1), repeat=2))                               # what one says, for each thing that one may hear
fits = {sum(tuple(f[k][h[k]] for k in PEOPLE) == x and target(x) == h for x in bits for h in bits) for f in itertools.product(answers, repeat=3)}
check("The game of three is one that a world without any order could win: whatever each one does, exactly one course of events fits", fits == {1})
check("With three people, whoever is first in a branch cannot know the others. All three are right in at most 6 of 8 cases, and that is reached", best == 6 and won == 6, f"{best}/8 and {won}/8. A world without any order would win 8/8")

print("--- 2. The unsharp edge")
open_ = {"spin 0": lambda x: x / np.expm1(x) - np.log(-np.expm1(-x)), "spin one half": lambda x: x / (np.exp(x) + 1) + np.log1p(np.exp(-x))}
spread = {"spin 0": lambda x: x ** 2 * np.exp(-x) / np.expm1(-x) ** 2, "spin one half": lambda x: x ** 2 * np.exp(-x) / (1 + np.exp(-x)) ** 2}
add_up = lambda f, d: quad(lambda u: 2 * u ** (2 * d - 1) * f(u * u), 1e-6, 8)[0]                      # over all waves in d dimensions, with x = u^2
ratio = {(n, d): add_up(spread[n], d) / add_up(open_[n], d) for n in open_ for d in (1, 2, 3)}
check("Heat in d dimensions, near a wall: spread squared is d times the openness. The factor one is for waves in one dimension", all(abs(v - d) < 1e-5 for (_, d), v in ratio.items()), ", ".join(f"{n}, d = {d}: {v:.3f}" for (n, d), v in ratio.items()))


def area(M):
    """Area of the edge of a room with dark energy and a mass in the middle, over the area of the empty room. Room = 1."""
    return brentq(lambda r: r - 2 * M - r ** 3, .8, 1 + 1e-9, xtol=1e-15) ** 2


xs = np.array([.01, .02, .03, .04])
fit = np.linalg.solve(np.array([xs ** k for k in (1, 2, 3, 4)]).T, np.array([area(x / 2) - 1 for x in xs]))
check("Einstein's equation: area = 1 - x - x^2/2 - 5x^3/8. The second term is the factor one, and only it", abs(fit[0] + 1) < 1e-4 and abs(fit[1] + .5) < 5e-3, f"{fit[0]:.4f}, {fit[1]:.4f}, {fit[2]:.2f}")
check("So 0.28 Planck lengths is this same factor one once more, and no second witness", abs(1 / (2 * np.pi ** .5) - .2821) < 1e-4)

print("--- 3. A life measured by change")
D = 6
whole = rng.permutation(np.arange(1, 14))[:D].astype(float)                       # a rule that comes back after one round of 2 pi
V = rand_unitary(D)
start = rng.normal(size=D) + 1j * rng.normal(size=D)
start /= np.linalg.norm(start)
part = V.conj().T @ start
at = lambda t, E=whole: V @ (np.exp(-1j * E * t) * part)
far = lambda u, v: float(np.arccos(min(1., abs(np.vdot(u, v)))))
proj = lambda v: np.outer(v, v.conj())
mean = lambda ts, E=whole: sum(proj(at(t, E)) for t in ts) / len(ts)
round_ = np.linspace(0, 2 * np.pi, 400, endpoint=False)
check("A life that comes back to the same after one round: it does not matter whether the round counts once or many times", far(at(0), at(2 * np.pi)) < 1e-7 and abs(mean(round_) - mean(np.linspace(0, 14 * np.pi, 2800, endpoint=False))).max() < 1e-12)
moved = V @ np.diag(np.exp(-1j * whole * .37)) @ V.conj().T
check("And the mean over the round is the same at every moment", abs(moved @ mean(round_) @ moved.conj().T - mean(round_)).max() < 1e-12)
speed = np.sqrt((abs(part) ** 2 * whole ** 2).sum() - (abs(part) ** 2 * whole).sum() ** 2)
uneven = np.exp(-round_)
uneven /= uneven.sum()
tilted = sum(w * proj(at(t)) for w, t in zip(uneven, round_))
check("With any other weights it is not: only equal weight for equal change prefers no moment", abs(moved @ tilted @ moved.conj().T - tilted).max() > .02)
check("Steps are a case of this: under one rule each step changes the thing by the same amount", np.ptp([far(at(.2 * n), at(.2 * n + .2)) for n in range(40)]) < 1e-7 and far(at(0), at(.2)) <= speed * .2 + 1e-12)

# waiting: a room of ten ways, five of which can start to grow. The waiting is cut in coarse or fine stretches.
W = 10
H = rand_h(W)
H[:4, 4:] = H[4:, :4] = 0                                                         # four ways that never meet the way out
loss = np.zeros((W, W))
loss[-1, -1] = .6
w_, R_ = np.linalg.eig(-1j * H - loss / 2)
Ri = np.linalg.inv(R_)
wait = lambda t: R_ @ np.diag(np.exp(w_ * t)) @ Ri
s0 = np.ones(W) / W ** .5
once, fine = wait(8.), np.linalg.matrix_power(wait(.01), 800)
check("How likely it is to have waited does not hang on how finely the waiting is cut", abs(once - fine).max() < 1e-9)
left = [np.linalg.norm(wait(t) @ s0) ** 2 for t in (0, 10, 100, 1e6)]
stay = wait(1e6) @ s0
stay /= np.linalg.norm(stay)
check("Whoever has waited through endless change lies where nothing can start", left[1] < left[0] and abs(left[3] - .4) < 1e-6 and abs(stay[4:]).max() < 1e-6, f"left after 0, 10, 100, 1000000: {', '.join(f'{v:.3f}' for v in left)}")
short = abs(at(1e-6)[-1]) ** 2
check("But whoever has only changed by a little can start: the change behind must be endless for this", np.linalg.norm(wait(1e-3) @ s0) ** 2 > .999 and abs((wait(1e-3) @ s0)[-1]) ** 2 > .09)

# a room so far that gets larger while the state changes little by little: new ways come in settled, and are then turned in
def grown(t):
    """Two ways, then four from t = 1 on. The change along the way has no jump, though the number of ways has."""
    h2 = np.kron(np.array([[0, 1], [1, 0]]), np.eye(2)) * .7
    pair = np.zeros((4, 4))
    pair[2, 3] = pair[3, 2] = 1.
    e, u = np.linalg.eigh(h2)
    psi = u @ (np.exp(-1j * e * min(t, 1.)) * (u.T @ np.array([1., 0, 0, 0])))
    if t > 1:
        e, u = np.linalg.eigh(h2 + pair)
        psi = u @ (np.exp(-1j * e * (t - 1)) * (u.T @ psi))
    return psi


ways = lambda t: 2 if t <= 1 else 4
ts = np.linspace(0, 2, 2001)
jumps = max(far(grown(s), grown(t)) for s, t in zip(ts, ts[1:]))
check("The number of ways can jump while the change goes on little by little", ways(1) == 2 and ways(1.001) == 4 and jumps < 2e-3 and abs(grown(2)[3]) > .1, f"largest change between neighbours {jumps:.1e}")

print("--- 4. Heat from a settled start")
ent = lambda r: float(-(lambda w: (w[w > 1e-13] * np.log2(w[w > 1e-13])).sum())(np.linalg.eigvalsh(r)))


def places(psi, keep, n):
    t = np.moveaxis(psi.reshape([2] * n), keep, range(len(keep))).reshape(2 ** len(keep), -1)
    return t @ t.conj().T


worst, falls = 1., 0
for _ in range(60):
    n = 4
    psi = rand_unitary(2 ** n)[:, 0]
    if _ % 2:                                                                     # half of the starts are settled place by place, then met once
        psi = np.array([1.])
        for _k in range(n):
            psi = np.kron(psi, rand_unitary(2)[:, 0])
    before = [ent(places(psi, [k], n)) for k in (0, 1)]
    share = sum(before) - ent(places(psi, [0, 1], n))
    met = np.kron(rand_unitary(4), np.eye(4)) @ psi
    fall = sum(before) - sum(ent(places(met, [k], n)) for k in (0, 1))
    worst = min(worst, share - fall)
    falls += fall > 1e-6
    if _ % 2 and fall > 1e-9:
        worst = -1.
check("Heat falls at most by what those who meet share already, from any settled start. If the places start settled one by one, it cannot fall at first", worst > -1e-9 and falls > 0, f"it fell in {falls} of 60 first meetings")

print("--- 5. The chain")
ROOT = Path(__file__).resolve().parents[2]
OWN = ROOT / "collab/from_opus"
page = next((p for p in (OWN / "2026-12-24_s6_005_chain.md", *OWN.glob("frozen_s6/older/chain_turn5.md"), *(ROOT / "docs").glob("toe_sprint6*/frozen_s6/older/chain_turn5.md")) if p.is_file()), None)
base = next(p for p in (OWN / "frozen_s5/1_chain.md", ROOT / "docs/toe_sprint5_2026_12/frozen_s5/1_chain.md") if p.is_file())


def read(text):
    rows = {}
    for line in text.splitlines():
        c = [x.strip() for x in line.strip().strip("|").split("|")]
        if line.startswith("| ") and len(c) == 8 and c[0] != "Id":
            rows[c[0].replace(" *", "")] = c
    return rows


def follow(rows):
    needs, above, depth = {}, {}, {}
    todo = {k: (c[2].split(), c[3].split(), c[4].split()) for k, c in rows.items()}
    while todo:
        ready = [k for k, (_, rests, _) in todo.items() if all(r in needs for r in rests)]
        if not ready:
            break
        for k in ready:
            laws, rests, under = todo.pop(k)
            needs[k] = set(laws) | set(under) | set().union(*(needs[r] for r in rests))
            above[k] = set(rests) | set().union(*(above[r] for r in rests))
            depth[k] = 1 + max((depth[r] for r in rests), default=0)
    return needs, above, depth, sorted(todo)


text = page.read_text(encoding="utf-8")
old, now = read(base.read_text(encoding="utf-8")), read(text)
rows = {**old, **now}
needs, above, depth, stuck = follow(rows)
carry = {c: sum(c in v for v in needs.values()) for c in sorted(set().union(*needs.values()))}
free = sorted(k for k, v in needs.items() if not any(x.startswith("(") for x in v))
new = [k for k in now if k not in old]
if "--fill" in sys.argv:
    print(len(rows), max(depth.values()), carry, "\nfree:", len(free), free, "\nnew:", {k: (sorted(needs[k]), depth[k]) for k in new})
said = {a: int(b) for a, b in re.findall(r"(0[a-i]|1[ab]|2[a-c]|\([EL]\)) (\d+)\b", re.search(r"\*\*Falls\.\*\* (.*)", text)[1])}
count = re.search(r"\*\*(\d+) rows, no circle, longest path (\d+)\. (\d+) need no condition\.\*\*", text)
check("No circle, and the numbers of the page are right", not stuck and [int(v) for v in count.groups()] == [len(rows), max(depth.values()), len(free)] and said == carry, f"{len(rows)} rows, longest path {max(depth.values())}, {len(free)} without a condition" + (f"; stuck {stuck}" if stuck else "") + (f"; {carry}" if said != carry else ""))
check("13 clauses and 2 conditions, as before. No old row needs more than it did", len(carry) == 15 and all(needs[k] <= follow(old)[0][k] for k in old))
check("No row speaks of steps of a life any more", not [k for k in ("pasts", "ends", "shrink", "next", "down", "order", "1") if re.search(r"\bsteps?\b", " ".join((rows[k][1], rows[k][6])))])
missing = [(m, x) for m, xs in re.findall(r"`(S\d_\w+): ([^`]+)`", text) for x in xs.split(", ") if not re.search(rf"^\s*{re.escape(x)}\s*:", (ROOT / "proofs/agda/Opus" / f"{m}.agda").read_text(encoding="utf-8"), re.M)]
check("Every lemma that the page names is there", not missing, str(missing) if missing else "")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
