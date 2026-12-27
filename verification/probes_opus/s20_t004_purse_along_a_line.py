"""Sprint 20, turn 4 (Opus). M2: which weighing of the moments on a TREE of rooms do the laws ask for?

A life starts, meets coins (odds from the rule, row C), and may be copied into rooms that never meet again. It may end.
A LINE is one way through the tree: coins as they fall, and one copy at each split. P(line) = rule's odds times 1/k at each split into k.
A trace shows at some moments, with no date. A price list gives each trace E a price x(E) for "the claim is true".
A purse travels along a line. It is offered the same bet each time the trace shows (nothing at hand says that it was offered before),
and at the start it may bet on the coins at the rule's own odds.

  pooled along a line   x(E) = sum_t P(E and claim at t) / sum_t P(E at t)
  life first            draw a line, then one of its moments
  volume                every room counts once, copies and all

Part 1  Two demands that cannot both hold on a tree: "all alike rooms now count alike" and "what is sure in advance changes no odds".
Part 2  Only the pooled price list saves the purse from a sure loss. Linear programs on random trees.
Part 3  Why the other two fail: they let the odds of a coin hang on what comes AFTER it.
Part 4  A cut-off over all growing space is, along a line, an end by chance.
Part 5  The free number p of turn 1: the purse finds it in an endless life after 1/p ticks, and never in a life that ends at that rate.

Run:  python -B -X utf8 -W error s20_t004_purse_along_a_line.py [seed]
"""
import sys
from fractions import Fraction as Fr

import numpy as np
from scipy.optimize import linprog

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# ---------------------------------------------------------------- Part 1
print("\nPart 1. Three rooms are enough")
# start -> v1, v2 (alike). v1 has one child a, v2 has two, b and c. All three alike. Unknown: weights of v1 v2 a b c.
A = np.array([[1, -1, 0, 0, 0],                                       # alike now: v1 = v2
              [0, 0, 1, -1, 0], [0, 0, 0, 1, -1],                     # alike now: a = b = c
              [1, 1, 0, 0, 0], [0, 0, 1, 1, 1],                       # each date by itself adds up to one
              [-1, 0, 1, 0, 0]], float)                               # sure in advance: the odds that my line went through v1 stay
b = np.array([0, 0, 0, 1, 1, 0], float)
rank = np.linalg.matrix_rank
check("'All alike rooms now count alike' and 'what is sure in advance changes no odds' contradict each other as soon as rooms split unevenly",
      rank(A) < rank(np.c_[A, b]) and rank(A[:5]) == rank(np.c_[A[:5], b[:5]]) and rank(A[[0, 3, 4, 5]]) == rank(np.c_[A[[0, 3, 4, 5]], b[[0, 3, 4, 5]]]),
      "each alone has a solution: 1/3 against 1/2 for the line through v1")
B = np.array([[1, -1, 0, 0, 0, 0], [0, 0, 1, -1, 0, 0], [0, 0, 0, 1, -1, 0], [0, 0, 0, 0, 1, -1], [1, 1, 0, 0, 0, 0], [0, 0, 1, 1, 1, 1],
              [-1, 0, 1, 1, 0, 0]], float)                              # v1 and v2 both have two children
c = np.array([0, 0, 0, 0, 1, 1, 0], float)
check("If all rooms split into the same number, both can hold", rank(B) == rank(np.c_[B, c]), "so the fork shows only where growth is uneven")

# ---------------------------------------------------------------- Part 2
print("\nPart 2. The purse")
NT = 3                                                                # number of traces


def grow(depth, p_line=1.0, copies=1.0, past=()):
    """List of lines. A line: (odds, number of rooms it stands for per unit of coin odds, moments), a moment = (trace, claim, rooms alive)."""
    here = (int(rng.integers(NT)), int(rng.integers(2)), copies)
    now = past + (here,)
    if depth == 0 or (len(now) > 1 and rng.random() < .2):
        return [(p_line, now)]
    if rng.random() < .5:                                             # a coin
        q = rng.uniform(.15, .85)
        return grow(depth - 1, p_line * q, copies, now) + grow(depth - 1, p_line * (1 - q), copies, now)
    k = int(rng.integers(2, 4))                                       # a split into k alike rooms. What happens later there may differ by coins only,
    keep = rng.bit_generator.state                                    # so all k get the same subtree
    out = []
    for _ in range(k):
        rng.bit_generator.state = keep
        out += grow(depth - 1, p_line / k, copies * k, now)
    return out


def prices(lines, kind):
    num, den = np.zeros(NT), np.zeros(NT)
    for p, mom in lines:
        # weight of one moment of one line. A room at which the line stands is passed by all lines through it, so summing over lines counts it once.
        for e, a, c in mom:
            w = p if kind == "pooled" else p / len(mom) if kind == "life first" else p * c
            num[e] += w * a
            den[e] += w
    return num / np.where(den > 0, den, 1), den > 0


def sure_loss(lines, x):
    """Largest loss that is certain on every line: start bets Y(line) with mean 0 at the rule's odds, stake |s_E| <= 1 at each showing of E."""
    n = len(lines)
    P = np.array([p for p, _ in lines])
    G = np.zeros((n, NT))
    for i, (_, mom) in enumerate(lines):
        for e, a, _ in mom:
            G[i, e] += a - x[e]
    # variables: Y (n), s (NT), L.  Y + G s + L <= 0, P.Y = 0, maximize L
    res = linprog(np.r_[np.zeros(n + NT), -1], A_ub=np.c_[np.eye(n), G, np.ones(n)], b_ub=np.zeros(n), A_eq=np.r_[P, np.zeros(NT + 1)][None, :], b_eq=[0],
                  bounds=[(None, None)] * n + [(-1, 1)] * NT + [(None, None)], method="highs")
    return res.x[-1], abs(P @ G).sum()


loss = {"pooled": [], "life first": [], "volume": []}
formula, trees, size, exact_match = 0, 0, 0, True
while trees < 60:
    lines = grow(5)
    if not 6 <= len(lines) <= 400:
        continue
    trees += 1
    size = max(size, len(lines))
    for kind in loss:
        x, seen = prices(lines, kind)
        L, mu = sure_loss(lines, x)
        formula = max(formula, abs(L - mu))
        differs = abs((x - prices(lines, "pooled")[0])[seen]).max() > 1e-9
        exact_match &= (L > 1e-10) == differs
        loss[kind].append(L)
check("The pooled price list never has a sure loss", max(loss["pooled"]) < 1e-9, f"{trees} random trees, up to {size} lines")
check("Any other list loses for sure exactly on those trees where it differs from the pooled one", exact_match,
      ", ".join(f"{k}: {np.mean(np.array(loss[k]) > 1e-10):.0%} of the trees, mean loss {np.mean(loss[k]):.3f}" for k in ("life first", "volume")))
check("The sure loss is exactly the mean gain per line, added up over the traces. So the pooled list is the ONLY safe one", formula < 1e-7,
      "proof: start bets at the rule's odds turn any gain into its mean")

# ---------------------------------------------------------------- Part 3
print("\nPart 3. A coin now, and what comes after it")
rows = {}
for n in (0, 1, 5, 20):                                               # tails: the room doubles n times afterwards
    rows[n] = Fr(2 ** n, 1 + 2 ** n)
check("Volume: a fair coin, asked after the growth, has the odds 2^n/(1 + 2^n) for tails. They hang on how long one waits, and go to one",
      rows[0] == Fr(1, 2) and rows[1] == Fr(2, 3) and rows[20] > Fr(999999, 10 ** 6), ", ".join(f"n = {n}: {float(v):.6f}" for n, v in rows.items()))
first = {L: Fr(1, 2) / L / (Fr(1, 2) + Fr(1, 2) / L) for L in (1, 2, 10, 1000)}
check("Life first: at the first moment, coin not yet tossed, the odds that it will bring a life of L moments instead of one are 1/(1 + L)",
      first[1] == Fr(1, 2) and first[1000] < Fr(1, 1000), ", ".join(f"L = {k}: {float(v):.4f}" for k, v in first.items()))
# frequencies: every round a coin; tails doubles the room
n = 400
h = np.arange(n + 1)
from scipy.special import gammaln
lc = gammaln(n + 1) - gammaln(h + 1) - gammaln(n - h + 1)
along = np.exp(lc - n * np.log(2))                                    # odds for a line to have seen h tails
rooms = np.exp(lc - n * np.log(2) + h * np.log(2) - n * np.log(1.5))
check("Counting rooms, the records of fair coins show 2/3 tails if tails doubles the room. Along a line they show 1/2, the rule's odds (row C)",
      abs(along.sum() - 1) < 1e-9 and abs(along @ h / n - .5) < 1e-9 and abs(rooms.sum() - 1) < 1e-9 and abs(rooms @ h / n - 2 / 3) < 1e-9)

# ---------------------------------------------------------------- Part 4
print("\nPart 4. Cut off all growing space at a late date T, and look along one line")
eps, bF = .02, 3.0                                                    # Gemini's tree: background triples, sheds pockets at 2 percent
lam = (1 - eps) * bF
out = {}
for bH in (1.0, 1.5, 2.0):                                            # pockets grow, too: each room into bH per tick
    T = 60
    age = np.zeros(T)
    for s in range(T):
        a = np.arange(T - s)
        age[:T - s] += eps * lam ** s * bH ** a
    age /= age[:12].sum()
    want = (bH / lam) ** np.arange(12)
    out[bH] = abs(age[:12] - want / want.sum()).max()
check("Moments of a pocket get the weights (b/L)^age: b = growth inside, L = growth of the background. Along a line that is a discount p = 1 - b/L",
      max(out.values()) < 1e-9, f"L = {lam:.2f}; b = 1, 1.5, 2 give p = " + ", ".join(f"{1 - b / lam:.3f}" for b in out))
alive = lam ** np.arange(400.0)
last = [alive[T] / alive[:T + 1].sum() for T in (20, 60, 200)]
check("However late the cut, the same share 1 - 1/L of all moments has no next tick. The edge never becomes small", max(last) - min(last) < 1e-9 and abs(last[0] - (1 - 1 / lam)) < 1e-8,
      f"{last[0]:.3f} at T = 20, 60 and 200")
print(f"      In our room, cut off by scale factor: an end at 3 per crossing. With R = 17.3 billion light years that is {17.3 / 3:.1f} billion years on average")
uneven = np.array([[1, 1, 1], [1, 2, 3.0]])                           # inside a pocket: after a fair coin the room splits into 1 or into 2, 3 rooms
vol = uneven / uneven.sum(0)
check("Where rooms inside a pocket split unevenly, no discount can hide it: the odds of the old coin move with the date", np.ptp(vol[1]) > .2,
      "tails: " + ", ".join(f"{v:.2f}" for v in vol[1]))

# ---------------------------------------------------------------- Part 5
print("\nPart 5. The free number p on one endless line")
q = Fr(1, 1000)                                                       # a true trace at the start, then a false one per tick with odds q
rep = []
for p in (Fr(1, 10), Fr(1, 1000), Fr(1, 10 ** 6)):
    x = p / (p + (1 - p) * q)                                         # the price of "true", weighed with p(1-p)^t
    gain = lambda T: (1 - x) - x * q * T                              # mean gain of who buys at x each time, T ticks after the start
    T0 = (1 - x) / (x * q)
    ends = (1 - x) - x * q * (1 - p) / p                              # the same in a life that ends with odds p per tick
    rep.append((float(p), float(x), float(T0 * p), T0 == (1 - p) / p, ends == 0, float(gain(100 * T0) / (1 - x))))
check("In a life that ends at the rate p the price breaks even, to the last digit. In an endless life the purse is on the losing side from tick (1-p)/p on, and sinks for ever",
      all(r[3] and r[4] and r[5] < -90 for r in rep), "; ".join(f"p = {r[0]:.0e}: price {r[1]:.4f}, turns at {r[2]:.3f}/p" for r in rep))
paths, sunk = 400, 0
p, qf = .02, .05
x = p / (p + (1 - p) * qf)
false = rng.binomial(int(400 / p), qf, size=paths)
check("On single lines, too: after 400/p ticks every one of 400 purses has lost", np.all((1 - x) - x * false < 0), f"mean {np.mean((1 - x) - x * false):.0f} stakes")
print(f"\n{sum(results)}/{len(results)} checks passed")
sys.exit(0 if all(results) else 1)
