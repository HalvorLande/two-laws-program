"""Sprint 20, Turn 7 (Opus). What a price can and cannot say about odds.

W17 (Astra): if a purse is divided among daughter rooms, the safe price of a
trace is the volume price. This script asks what that price measures.

A tree: coins with the rule's odds, splits into k alike rooms, showings of one
trace. A line is one path. P_l is its odds (coins, equal share per daughter).
C_v is the product of the splits up to showing v. A purse w becomes w/k^a in
each daughter (a = alpha). A ticket at v pays in units of C_v^(-b):
  b = 0   coins: the same number of coins at every showing
  b = a   shares: the same share of what an idle purse would hold there

  part 1  price = sum P C^(a-b) claim / sum P C^(a-b). Only a-b is seen
  part 2  W17's market read twice: same gains, two sets of odds
  part 3  the mixed clash of T6 is a wrong rate of exchange
  part 4  against my own side: what most rooms remember of fair coins
  part 5  why "nothing new came to hand" cannot be the missing premise
  part 6  audit of T6: one coupling matrix is enough, and a bound that says less than 1

Run: python -B -X utf8 -W error verification/probes_opus/s20_t007_units_and_odds.py [seed]
"""
from __future__ import annotations

import sys
from fractions import Fraction as F
from math import comb, sqrt

import numpy as np
from scipy.optimize import linprog

seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(seed)
checks = []


def check(label, ok, detail=""):
    if not ok:
        raise AssertionError(f"FAILED: {label} [{detail}]")
    checks.append(label)
    print(f"[PASS] {label}" + (f"  [{detail}]" if detail else ""), flush=True)


# ---------------------------------------------------------------- the trees
def random_tree(depth):
    """Lines as (P, [(C at showing, claim)], C at the end). Exact fractions.
    At each step: a coin, then a split whose size hangs on the coin, then
    perhaps a showing. The claim is the first coin of the tree."""
    lines = []

    def grow(p, c, first, shows, d):
        if d == depth:
            lines.append((p, tuple(shows), c))
            return
        q = F(int(rng.integers(1, 6)), 6)
        for bit, pb in ((0, 1 - q), (1, q)):
            if pb == 0:
                continue
            k = int(rng.integers(1, 4))
            f = bit if first is None else first
            seen = shows + ([(c * k, f)] if rng.random() < .7 else [])
            for _ in range(k):
                # each daughter goes on by herself, with coins of her own
                grow(p * pb / k, c * k, f, seen, d + 1)

    grow(F(1), 1, None, [], 0)
    return lines


def price(lines, e):
    num = sum(p * sum(F(c) ** e * z for c, z in s) for p, s, _ in lines)
    den = sum(p * sum(F(c) ** e for c, _ in s) for p, s, _ in lines)
    return num / den


def gains(lines, a, b, x):
    """Coins in hand at the end of each line, per unit of the ticket."""
    return [sum((z - x) * F(1, c) ** b * F(c, ce) ** a for c, z in s)
            for _, s, ce in lines]


def sure_win(lines, a, b, x):
    """Largest sure gain, counted in shares of an idle purse, from the ticket
    (either sign, size at most 1) and any side bets that are fair by the
    rule's odds. The side bets are free vectors Y with sum P Y = 0 in shares:
    that is the premise of attainable bets (W17)."""
    n = len(lines)
    P = np.array([float(p) for p, _, _ in lines])
    ce = np.array([float(c) for _, _, c in lines])
    g = np.array([float(v) for v in gains(lines, a, b, x)]) * ce ** a
    # variables: t in [-1,1], Y (n, free), m. maximise m <= t g + Y
    cost = np.zeros(n + 2)
    cost[-1] = -1
    A = np.hstack([-g[:, None], -np.eye(n), np.ones((n, 1))])
    Aeq = np.concatenate([[0], P, [0]])[None, :]
    r = linprog(cost, A_ub=A, b_ub=np.zeros(n), A_eq=Aeq, b_eq=[0],
                bounds=[(-1, 1)] + [(None, None)] * n + [(None, None)])
    assert r.status == 0, r.message
    return -r.fun


print("--- part 1: only a - b is seen")
trees = []
while len(trees) < 12:
    t = random_tree(3)
    zs = {z for _, s, _ in t for _, z in s}
    if zs == {0, 1} and len(t) <= 150 and price(t, 0) != price(t, 1):
        trees.append(t)
worst_safe, worst_gap, least_win, n_lp = 0., 0., 9., 0
for t in trees:
    for a in (0, 1, 2):
        for b in (0, 1, 2):
            x = price(t, a - b)
            worst_safe = max(worst_safe, abs(sure_win(t, a, b, x)))
            y = price(t, a - b + 1)
            if y != x:
                w = sure_win(t, a, b, y)
                # forecast: the side bet turns the ticket into its mean in shares
                mean = abs(float(sum(p * F(ce) ** a * g for (p, _, ce), g in
                                     zip(t, gains(t, a, b, y)))))
                worst_gap = max(worst_gap, abs(w - mean))
                least_win = min(least_win, mean)
            n_lp += 2
check("the price with exponent a-b is safe, for 9 pairs (a,b) on 12 random trees",
      worst_safe < 1e-7, f"largest sure gain {worst_safe:.1e}, {n_lp} programs")
check("any other price loses for sure, and by its mean in shares under P, no more",
      worst_gap < 1e-7 and least_win > 0,
      f"largest error {worst_gap:.1e}, least sure gain {least_win:.4f}")
check("in shares (b=a) the price is the one-line price for every a, exactly",
      all(sum(p * F(ce) ** a * g for (p, _, ce), g in
              zip(t, gains(t, a, a, price(t, 0)))) == 0
          for t in trees for a in (0, 1, 2, 3)))
check("a whole purse gives the volume price if stakes grow with the rooms (a=0, b=-1)",
      all(sum(p * g for (p, _, _), g in zip(t, gains(t, 0, -1, price(t, 1)))) == 0
          and price(t, 1) != price(t, 0) for t in trees))

# Astra's own three lines: H one room, T two rooms
astra = [(F(1, 2), ((1, 0),), 1), (F(1, 4), ((2, 1),), 2), (F(1, 4), ((2, 1),), 2)]
print("  Astra's tree, divided purse: coins", price(astra, 1), " shares", price(astra, 0))

print("--- part 2: one market, two sets of odds")
# Reading L: odds P, a coin is worth C shares. Reading V: odds P*C/sum, a coin is
# a coin. Both weigh a gain in coins on line l by P_l C_l up to one common factor,
# so they call the same gains fair. That is an identity and not a check.
L_T = sum(p for p, s, _ in astra if s[0][1])
V_T = sum(p * c for p, s, c in astra if s[0][1]) / sum(p * c for p, s, c in astra)
check("in W17's market the two readings of the same prices give T 1/2 and 2/3",
      (L_T, V_T) == (F(1, 2), F(2, 3)))
# a coin is a neutral stake on the claim iff an idle purse is as large either way
dep = [abs(price(t, 1) - price(t, 0)) for t in trees]
flat = [(p, s, 2) for p, s, _ in
        [(F(1, 4), ((2, 0),), 2)] * 2 + [(F(1, 4), ((2, 1),), 2)] * 2]
check("where both answers have equally many rooms coin price and share price agree",
      price(flat, 1) == price(flat, 0) == F(1, 2) and min(dep) > 0)

print("--- part 3: the clash of T6")
# whole-copied unit against divided unit. On line l one whole unit is worth C_l divided ones
Pw = [p for p, _, _ in astra]
Cw = [c for _, _, c in astra]
whole = [F(z) - F(1, 2) for z in (0, 1, 1)]             # a=0 ticket on T at 1/2
div = [(F(z) - F(1, 2)) / c for z, c in zip((0, 1, 1), Cw)]  # a=1 coin bet at 1/2
one_to_one = [w - d for w, d in zip(whole, div)]
right_rate = [w / c - d for w, d, c in zip(whole, div, Cw)]
check("at one to one the two units clash; at the right rate nothing is left",
      min(one_to_one) >= 0 and max(one_to_one) > 0 and set(right_rate) == {F(0)},
      f"{[str(v) for v in one_to_one]} against {[str(v) for v in right_rate]}")

print("--- part 4: what most rooms remember")
# n rounds. Each: a fair coin, H leaves one room, T makes two. All rooms remember.
# Mean number of rooms at the end that remember j times T: C(n,j) 2^j / 2^n.
n = 60
follow = [F(comb(n, j), 2 ** n) for j in range(n + 1)]
count = [F(comb(n, j) * 2 ** j, 3 ** n) for j in range(n + 1)]
mf = sum(F(j, n) * w for j, w in enumerate(follow))
mc = sum(F(j, n) * w for j, w in enumerate(count))
check("a line drawn step by step remembers T half the time, a room drawn from all 2/3",
      (mf, mc) == (F(1, 2), F(2, 3)) and sum(follow) == sum(count) == 1)


def grow_rooms(cap=400000):
    """One world, no averaging: every room tosses its own coin each round.
    Kept for each room: how often T, and the share a followed line has of it."""
    rooms, line, r = np.zeros(1, dtype=np.int64), np.ones(1), 0
    while len(rooms) < cap:
        bit = rng.integers(0, 2, len(rooms))
        rooms = np.repeat(rooms + bit, 1 + bit)
        line = np.repeat(line / (1 + bit), 1 + bit)
        r += 1
    return rooms / r, line, r


worlds = [grow_rooms() for _ in range(12)]
by_count = [f.mean() for f, _, _ in worlds]
by_line = [float(f @ w) for f, w, _ in worlds]
print("  T remembered, by count:", " ".join(f"{v:.2f}" for v in by_count))
print("  T remembered, by line: ", " ".join(f"{v:.2f}" for v in by_line))
check("12 simulated worlds: in each the rooms by count remember more T than by line",
      all(c > l for c, l in zip(by_count, by_line))
      and all(abs(w.sum() - 1) < 1e-9 for _, w, _ in worlds)
      and abs(np.mean(by_count) - 2 / 3) < .03 and abs(np.mean(by_line) - .5) < .06,
      f"means {np.mean(by_count):.3f} and {np.mean(by_line):.3f}")
# how the rule fares with those who test it by their own records of n coins
n = 400
lim = F(1, 2) + F(2) / 20                       # 4 standard deviations at n=400
bad_line = sum(F(comb(n, j), 2 ** n) for j in range(n + 1) if F(j, n) > lim)
bad_count = sum(F(comb(n, j) * 2 ** j, 3 ** n) for j in range(n + 1) if F(j, n) > lim)
check("after 400 coins nearly all rooms by count would reject the true rule, nearly no line would",
      bad_count > F(99, 100) and bad_line < F(1, 10000),
      f"by count {float(bad_count):.4f}, by line {float(bad_line):.1e}")

# who gets rich at the rule's own odds 1/2, staking the share f on T each round?
# growth of the purse per round, in a room typical by line (T 1/2) or by count (2/3)
fs = np.linspace(-.99, .99, 1981)


def best_growth(t_share, a, idle):
    g = t_share * np.log((1 + fs) / 2 ** a) + (1 - t_share) * np.log(1 - fs)
    if idle:                                   # against a purse that never bets
        g = g + t_share * a * np.log(2)
    return float(g.max())


rich = {(who, a, idle): best_growth(ts, a, idle) for who, ts in (("line", .5), ("count", 2 / 3))
        for a in (0, 1) for idle in (False, True)}
for k_, v in rich.items():
    print(f"  {k_[0]:5s} a={k_[1]} {'against an idle purse' if k_[2] else 'in coins':22s} {v:+.4f}")
gain = 2 / 3 * np.log(4 / 3) + 1 / 3 * np.log(2 / 3)
check("against an idle purse: nobody gets rich by line, most rooms do by count, for both a",
      all(abs(rich["line", a, True]) < 1e-9 and abs(rich["count", a, True] - gain) < 1e-6
          for a in (0, 1)))
check("in coins a divided purse hides it: then nobody gets rich by count either",
      rich["count", 1, False] < 0 < rich["count", 0, False])

print("--- part 5: a premise that is too strong")
# H: one showing. T: two showings, once in the same room later, once in two rooms
late = [(F(1, 2), ((1, 0),), 1), (F(1, 2), ((1, 1), (1, 1)), 1)]
wide = astra
life_first = F(1, 2)
check("'no change without something new' asks 1/2 in time too, a purse along the line asks 2/3",
      price(late, 0) == F(2, 3) != life_first and price(wide, 0) == F(1, 2)
      and sure_win(late, 0, 0, life_first) > 1e-3
      and abs(sure_win(late, 0, 0, F(2, 3))) < 1e-9,
      f"sure gain against 1/2: {sure_win(late, 0, 0, life_first):.3f}")

print("--- part 6: audit of T6, part 3")
D = 4
E = np.array([0., 1.1, 2.7, 4.9])
H0 = np.diag((E[:, None] - E[None, :]).ravel())
idx = [i * D + i for i in range(D)]
chain = np.zeros((D * D, D * D))
for i in range(D - 1):
    chain[idx[i], idx[i + 1]] = chain[idx[i + 1], idx[i]] = 1.


def jump(p, eps):
    """Distance from p x p to the nearest state that stands still under H0+eps V
    (dephase in the new levels). Zero for all eps only if p x p may stand."""
    rho = np.diag(np.outer(p, p).ravel())
    _, u = np.linalg.eigh(H0 + eps * chain)
    st = (u * np.einsum("ij,jk,ki->i", u.T, rho, u)) @ u.T
    return np.linalg.norm(st - rho)


ps = [rng.dirichlet(np.ones(D)) for _ in range(20)]
gap = [max(abs(p[i] ** 2 - p[i + 1] ** 2) for i in range(D - 1)) for p in ps]
js = [[jump(p, e) for e in (1e-3, 1e-5, 1e-7)] for p in ps]
check("ONE chain of couplings already forbids every uneven pair state (T6 says it cannot)",
      all(j[2] > .2 * g and abs(j[2] - j[1]) < 1e-3 for j, g in zip(js, gap))
      and jump(np.full(D, .25), 1e-7) < 1e-9,
      f"least jump / gap {min(j[2] / g for j, g in zip(js, gap)):.3f}")
# the reason: rho0 is diagonal on the block, and [diag(d), V]_ij = (d_i-d_j) V_ij
comm_ok = True
for p in ps:
    d = p ** 2
    Vb = chain[np.ix_(idx, idx)]
    c = np.diag(d) @ Vb - Vb @ np.diag(d)
    comm_ok &= np.allclose(c, (d[:, None] - d[None, :]) * Vb)
check("reason: a diagonal state commutes with V only if equal along every link of V", comm_ok)


def bounds(q):
    m = len(q)
    db = np.abs(q[:, None] ** 2 - q[None, :] ** 2).sum() / (2 * m)
    return .5 * np.abs(q - 1 / m).sum(), m * db, .5 * sqrt(m * db)


q6 = np.array([.85] + [.15 / 15] * 15)
tv6, lin6, root6 = bounds(q6)
best = None
for m in range(2, 40):
    for r in np.linspace(1.05, 6, 60):       # one way r times as likely as the rest
        q = np.array([r] + [1.] * (m - 1))
        tv, lin, root = bounds(q / q.sum())
        if root < lin and root < 1 and (best is None or tv / root > best[0]):
            best = (tv / root, m, r, tv, lin, root)
check("T6's large case has a bound above 1, so it tests nothing; a case that does exists",
      min(lin6, root6) > 1 and best is not None and best[3] <= best[5] < min(1, best[4]),
      f"T6 {min(lin6, root6):.2f}; D={best[1]}, TV {best[3]:.3f} <= {best[5]:.3f} < {best[4]:.3f}")

print(f"\n{len(checks)}/{len(checks)} checks passed")
