"""Sprint 20, turn 4 (Opus). Three audits: Astra's clock with 27 slots (W7), rooms that last ever longer (T1), and names for parts only (W10).

Part 1  W7: the slots are ways of the room. Counted as such, chance rises with the odds, and nothing beats chance.
Part 2  What a room without a start can be trusted for: pasts that are no rarer than their trace.
Part 3  Ladders: if a trace is expected finitely often in all, there is nothing to choose. If not, there may be no safe price.
Part 4  Astra's S17 example (one true record, 0 or 10000 false ones), priced by the purse.
Part 5  Groundings if names may not mix two rooms: which clause removes Astra's two countermodels, and what is left.

Run:  python -B -X utf8 -W error s20_t004_slots_ladders_names.py [seed]
"""
import sys
from fractions import Fraction as Fr
from itertools import combinations

import numpy as np
from scipy.linalg import expm
from scipy.optimize import linprog

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# ---------------------------------------------------------------- Part 1
print("\nPart 1. A clock that offers 27 slots at one place of a circle of 16")
ways = [(x, s) for x in range(16) for s in range(27 if x == 1 else 1)]
index = {w: i for i, w in enumerate(ways)}


def step(w):
    x, s = w
    return (x, s + 1) if x == 1 and s < 26 else ((x + 1) % 16, 0)


image = [step(w) for w in ways]
trace = [w for w in ways if w[0] % 4 == 1]
claim = [w for w in trace if w[0] == 1]                               # "I came here from 0"
check("One lossless rule that offers the slots one after the other needs 42 ways, not 16", len(ways) == 42 and len(set(image)) == 42)
check("Over the 42 ways chance is 27/30, just what the sampling gave. So W7's trace is as good as chance and no better", Fr(len(claim), len(trace)) == Fr(9, 10),
      "over the 16 ways, slots not told apart, both are 1/4")
stuck = 0
for _ in range(200):                                                  # without slots of its own a way cannot be stayed at: same way, same next way
    pi = rng.permutation(16)
    x = 1
    path = []
    for _ in range(64):
        path.append(x)
        x = int(pi[x])
    stays = [i for i in range(63) if path[i] == path[i + 1]]
    stuck += bool(stays) and len(set(path)) > 1
check("With 16 ways one rule cannot wait 27 ticks at a place and then go on (200 random rules)", stuck == 0)

# ---------------------------------------------------------------- Part 2
print("\nPart 2. All ways alike: what can still be trusted")
D = 12
ok, best = True, {}
for a in range(1, 7):
    for e in range(1, 7):
        pi = rng.permutation(D)
        E = set(range(e))                                             # the trace, now
        top = max(Fr(sum(int(pi[x]) in E for x in A), e) for A in combinations(range(D), a))
        best[a, e] = top
        ok &= top == min(Fr(1), Fr(a, e))
check("The best possible trace of a past with a ways, held in e ways, is true with odds min(1, a/e): exactly the bound in 'price' without order", ok,
      f"past as common as its trace: {best[4, 4]}; past 6 times rarer: {best[1, 6]}")

# ---------------------------------------------------------------- Part 3
print("\nPart 3. A ladder of rooms: one true trace at the start, false ones later")


def ladder(a, b, c=0.0, rooms=4000, delta=.05):
    """Room k holds S = k delta. It lasts e^(b S) ticks and shows a false trace with odds e^(-aS)/50 per tick. c: copies grow like e^(c S)."""
    S = np.arange(rooms) * delta
    return np.exp(b * S), np.exp((-a) * S) / 50, np.exp(c * S)


def odds_true(p, dwell, rate):
    """Weights p(1-p)^t. True trace at t = 0."""
    ends = np.cumsum(dwell)
    starts = ends - dwell
    # sum over a room of p(1-p)^t
    w = np.exp(np.log1p(-p) * starts) * -np.expm1(np.log1p(-p) * dwell)
    return p / (p + w @ rate)


dwell, rate, _ = ladder(1, .5)
exact = 1 / (1 + dwell @ rate)
row = [odds_true(p, dwell, rate) for p in (1e-3, 1e-6, 1e-9, 1e-12)]
check("If false traces are expected finitely often in all, every discount going to zero gives the same answer, sum of true / sum of all", abs(row[-1] - exact) < 1e-3 and exact > .3,
      f"{', '.join(f'{v:.4f}' for v in row)} -> {exact:.4f}. No mean over endless time is needed")
dwell, rate, _ = ladder(1, 1.2, rooms=1100)
ps = np.array([1e-8, 1e-12, 1e-16, 1e-20])
row2 = np.array([odds_true(p, dwell, rate) for p in ps])
slope = np.polyfit(np.log(ps[1:]), np.log(row2[1:]), 1)[0]
check("If rooms last longer faster than false traces get rare, the record is lost, slowly: like p^((b-a)/b)", abs(slope - 1 / 6) < .01 and row2[-1] < 1e-3,
      ", ".join(f"{v:.1e}" for v in row2) + f"; power {slope:.3f}, forecast {1 / 6:.3f}")
dwell, rate, copies = ladder(1, .5, .8)
tot = np.cumsum(dwell * rate * copies)
check("Counting copies as well can turn the first ladder into the second", dwell @ rate < 3 and tot[-1] > 1e6, "so which count is right decides whether growing rooms save records")
# swinging totals: trace at every tick, claim "the room is an even one", rooms twice as long each time
T = np.array([2 ** k for k in range(1, 60)], float)
even_ticks = np.cumsum([(2.0 ** (k - 1) if k % 2 == 0 else 0) for k in range(1, 60)])
flips = {}
for x in (.4, .5, .6):
    gain = even_ticks - x * T
    flips[x] = int(np.sum(np.sign(gain[10:-1]) != np.sign(gain[11:]))), abs(gain[-1]) / abs(gain[20])
check("Rooms that last twice as long each time: for each price between 1/3 and 2/3 the purse is deep in plus and deep in minus, in turn, for ever", all(f > 40 and g > 1e6 for f, g in flips.values()),
      "no price is safe. If the room's size is at hand, the claim is settled and nothing swings")

# ---------------------------------------------------------------- Part 4
print("\nPart 4. One true record in each life, and 0 or 10000 false ones with odds .999 and .001")
P, false = np.array([.999, .001]), np.array([0, 10000])
pooled, first = 1 / (1 + P @ false), P @ (1 / (1 + false))


def loss(x):
    G = 1 - x - x * false                                             # one stake at each showing, bought at x
    res = linprog([0, 0, 0, -1], A_ub=np.c_[np.eye(2), G, np.ones(2)], b_ub=[0, 0], A_eq=[[P[0], P[1], 0, 0]], b_eq=[0],
                  bounds=[(None, None)] * 2 + [(-1, 1), (None, None)], method="highs")
    return res.x[-1]


check("The two counts differ, as Astra said (.999 and .091). The first loses about 10 stakes for sure, the second nothing", first > .99 and pooled < .1 and loss(first) > 8.9 and abs(loss(pooled)) < 1e-9,
      f"life first {first:.4f}: sure loss {loss(first):.2f}; pooled {pooled:.4f}: {abs(loss(pooled)):.0e}")

# ---------------------------------------------------------------- Part 5
print("\nPart 5. Names for each part only")
one = np.eye


def herm(n):
    g = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return (g + g.conj().T) / 2


def thermal(H, b):
    A = expm(-b * (H - np.trace(H).real / len(H) * one(len(H))))
    return A / np.trace(A).real


def blend(H):
    return (thermal(H, 1) + thermal(H, -1)) / 2


def dist(a, b):
    return np.abs(np.linalg.eigvalsh(a - b)).sum() / 2


def S(r):
    p = np.linalg.eigvalsh(r)
    p = p[p > 1e-14]
    return -(p * np.log(p)).sum()


H, G = np.diag([-2., 0, 3]), np.diag([0., 1.4])
J = np.kron(H, one(2)) + np.kron(one(3), G)
split = np.kron(blend(H), blend(G))                                   # countermodel A: mixture of +beta and -beta in each part by itself
V = herm(6)
jump = [dist(split, blend(J + e * V)) for e in (1e-2, 1e-5, 1e-8)]    # the least coupling makes one part of the two
check("Countermodel A (each part by itself): the least coupling makes the two rooms one, and the odds jump", jump[-1] > .05 and abs(jump[-1] - jump[-2]) < 1e-4,
      "jump " + ", ".join(f"{v:.3f}" for v in jump) + " for couplings 1e-2, 1e-5, 1e-8. It dies if near rules give near odds")
joint = blend(J)
r = joint.reshape(3, 2, 3, 2)
share = S(r.trace(axis1=1, axis2=3)) + S(r.trace(axis1=0, axis2=2)) - S(joint)
check("Countermodel B (one common sign): two rooms that never touched share something. That is what 2c forbids, word for word", share > .05, f"shared {share:.3f}")
worst = 0
for _ in range(40):                                                   # swapping the names of levels i and k is a rule at distance |E_i - E_k|
    n = int(rng.integers(3, 7))
    e = np.sort(rng.normal(size=n))
    X = one(n)
    i = int(rng.integers(n - 1))
    X[[i, i + 1]] = X[[i + 1, i]]
    Ha = np.diag(e)
    Hb = X @ Ha @ X.T
    p = np.diag(blend(Ha)).real
    near = np.linalg.norm(blend(Ha) - blend(Hb), 2)
    worst = max(worst, abs(near - abs(p[i] - p[i + 1])), abs(np.linalg.norm(Ha - Hb, 2) - (e[i + 1] - e[i])))
check("One room alone: levels i and k swapped is a rule only |E_i - E_k| away. So odds that differ between two levels must feel a change of the rule as small as their gap", worst < 1e-9,
      "what is left with names for one room and 'near rules, near odds': odds that depend smoothly on energy")
levels = np.sort(rng.normal(size=4096)) * 3                           # a room of 12 bits
pb = np.exp(-.8 * levels)
pb /= pb.sum()
share = 256 / 4096
got = np.sqrt(np.mean([(pb[rng.permutation(4096)[:256]].sum() - share) ** 2 for _ in range(4000)]))
want = np.sqrt(share * (1 - share) * ((pb ** 2).sum() - 1 / 4096) * 4096 / 4095)
check("Such order pays for energy alone: a set of levels chosen without regard to energy has the odds of chance, up to sqrt(q(1-q) sum p^2)", abs(got / want - 1) < .1,
      f"spread {got:.4f}, forecast {want:.4f}, q = {share:.4f}. In a room with very many open levels nothing of it is left")
print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
