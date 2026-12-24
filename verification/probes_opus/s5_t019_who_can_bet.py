"""Sprint 5, turn 19. The new sentence 0h in hostile light. Who can bet?

Row 1 says: what is open has odds, since no method that can be carried out wins without limit. But to carry out a method one must keep
an account of what has happened. That is 0h.

Part 1  Without an account every price stands, and nothing has odds.
Part 2  An account of b bits that can be relied on fixes the odds up to about 2^-b.
Part 3  The first half of 0h (an account) gives the second (it can be told from chance).
Part 4  Weaker sentences, and the worlds that obey them.

Run:  python -B -X utf8 -W error s5_t019_who_can_bet.py [seed]
"""
import sys

import numpy as np

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(SEED)
results = []


def check(name, ok, detail=""):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  [{detail}]" if detail else ""))


# A bettor with an account of m steps: it starts at step s, goes up with a won bet and down with a lost one, and ends at 0 or m.
def rich(p, m, s, slip=0.):
    """Chance to get from s to m, when a bet at even price is won with chance p. slip: chance in each round that the account is lost
    and any step may stand there, each as likely as the other."""
    A = np.zeros((m + 1, m + 1))
    b = np.zeros(m + 1)
    A[0, 0] = A[m, m] = b[m] = 1
    for k in range(1, m):
        A[k, k] = 1
        A[k, k + 1] -= (1 - slip) * p
        A[k, k - 1] -= (1 - slip) * (1 - p)
        A[k] -= slip / (m + 1)
    return float(np.linalg.solve(A, b)[s])


print("--- 1. Who has no account cannot bet")
K, m = 8, 64
s = m // K                                                                     # to get rich means: eight times what one had. At a right price this has odds 1/8
right = rich(.5, m, s)
wrong = [rich(p, m, s) for p in (.55, .6, .7, .9)]
check("With an account that can be relied on, a wrong price is found out. At the right price one gets eight times richer in one of eight runs, at a wrong one much more often", abs(right - 1 / K) < 1e-12 and min(wrong) > .7, f"right {right:.3f}, wrong " + ", ".join(f"{x:.2f}" for x in wrong))
lost = [rich(p, m, s, 1.) for p in (.0, .3, .5, .7, 1.)]
check("Where nothing is settled the account says anything with the same odds, after every round. Then how often one seems rich does not depend on the answers. No price is found out", np.ptp(lost) < 1e-12, ", ".join(f"{x:.2f}" for x in lost))


def run(answers, keep):
    """Bet for ever: how often the account stands at the top half, with and without a memory."""
    level, top = m // 2, 0
    for a in answers:
        if not keep:
            level = int(rng.integers(m + 1))
        level = min(m, max(0, level + (1 if a else -1)))
        top += level > m // 2
    return top / len(answers)


swing = np.concatenate([rng.random(4 ** k) < (1 / 3 if k % 2 else 2 / 3) for k in range(1, 9)])      # shares that swing for ever: no odds
seen = [run(part, True) for part in np.split(swing, np.cumsum([4 ** k for k in range(1, 8)]))[5:]]
blind = [run(part, False) for part in np.split(swing, np.cumsum([4 ** k for k in range(1, 8)]))[5:]]
check("A world whose answers swing for ever, without any odds: one with an account sees it, one without does not. So the twelve clauses allow it if nobody can keep an account",
      np.ptp(seen) > .9 and np.ptp(blind) < .05, "share of time at the top: " + ", ".join(f"{x:.2f}" for x in seen) + " with, " + ", ".join(f"{x:.2f}" for x in blind) + " without")

print("--- 2. How sharp the odds are")
widths, bits = [], range(4, 11)
for b in bits:
    m = 2 ** b
    lo, hi = 0., .5
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if rich(.5 + mid, m, m // K) > .5 else (mid, hi)
    widths.append(hi)
slope = np.polyfit(list(bits), np.log2(widths), 1)[0]
law = [K * np.log(2) / (4 * 2 ** b) for b in bits]
check("An account of b bits finds out prices that are wrong by more than about 2^-b, and no smaller ones, however long one goes on", abs(slope + 1) < .06 and max(abs(np.log(w / l)) for w, l in zip(widths[2:], law[2:])) < .15, f"slope {slope:.2f}; " + ", ".join(f"{w:.4f}" for w in widths))
slips = [rich(.6, 64, 8, x) for x in (0., 1e-4, 1e-3, 1e-2, .1, 1.)]
fair = [rich(.5, 64, 8, x) for x in (0., 1e-4, 1e-3, 1e-2, .1, 1.)]
gain = [a - b for a, b in zip(slips, fair)]
check("An account that is lost now and then tells less, in the end nothing", all(b < a + 1e-12 for a, b in zip(gain, gain[1:])) and gain[0] > .5 and abs(gain[-1]) < 1e-12, ", ".join(f"{g:.2f}" for g in gain))

print("--- 3. An account is a true trace")
# ways: fact (1 bit), paper (b bits). The account writes the fact on every sheet of paper.
for b in (1, 3):
    D = 2 ** (1 + b)
    ways = [(f, q) for f in (0, 1) for q in range(2 ** b)]
    write = lambda f, q: (f, q ^ (f * (2 ** b - 1)))
    past = {(1, 0)}
    trace = {w for w in ways if w[1] == 2 ** b - 1}
    odds = lambda p: sum(p[w] for w in ways if w in past and write(*w) in trace) / sum(p[w] for w in ways if write(*w) in trace)
    blank = {w: .5 * (w[1] == 0) for w in ways}
    even = {w: 1 / D for w in ways}
    cost, rarity = np.log2(D / len(past)), np.log2(D / len(trace))
    ok = odds(blank) == 1 and odds(even) == .5 and cost == rarity + 1
    check(f"Paper that was blank and now says yes, {b} sheet(s): the past costs one bit more than the trace, and its odds are 1. On paper that was even they are 1/2, which is chance", ok, f"past {cost:.0f} bits, trace {rarity:.0f}")

print("--- 4. Weaker sentences")
n = 9
D = 2 ** n
bit = lambda w, i: (w >> i) & 1
order = lambda p: np.log2(D * p.max())
kept = np.arange(D) & 1                                                        # one bit that no step ever changes
U = np.zeros(D, int)
for k in (0, 1):
    idx = np.flatnonzero(kept == k)
    U[idx] = idx[rng.permutation(len(idx))]


def copy(w):                                                                   # the fact (bit 1) is written on papers 2, 3, 4
    return w ^ (0b11100 if bit(w, 1) else 0)


after = np.array([copy(w) for w in range(D)])
past = np.array([bit(w, 1) == 1 and (w & 0b11100) == 0 for w in range(D)])
says = np.array([(after[w] & 0b11100) == 0b11100 for w in range(D)])
tells = lambda p: p[past & says].sum() / p[says].sum()
settled = lambda p: order(p) > 1e-9
even = np.full(D, 1 / D)
keeps = np.where(kept == 1, 2 / D, 0)
grown = np.array([1. * ((w & 0b11100) == 0) for w in range(D)])
grown /= grown.sum()


def for_ever(p):
    """The mean over all later moments, when the steps are U."""
    out, seen = np.zeros(D), np.zeros(D, bool)
    for w in range(D):
        if not seen[w]:
            loop = [w]
            while U[loop[-1]] != w:
                loop.append(U[loop[-1]])
            seen[loop] = True
            out[loop] = p[loop].mean()
    return out


worlds = {"empty for ever": even, "one thing kept for ever": keeps, "grown from within": grown, "grown, then for ever the same room": for_ever(grown)}
chance = tells(even)
# true: nearer to sure than to chance
rows = {name: (settled(p), tells(p) > .5 + 1e-9, tells(p) > (1 + chance) / 2) for name, p in worlds.items()}
for name, r in rows.items():
    print(f"       {name:36s} something settled: {str(r[0]):5s}  better than one half: {str(r[1]):5s}  nearer to sure than to chance: {r[2]}")
check("'Something is settled' is too weak: a world where one thing is kept for ever obeys it, and has no beginning", rows["one thing kept for ever"] == (True, False, False))
check("'Nearer to sure than to chance' holds only in the world that grew from within", [r[2] for r in rows.values()] == [False, False, True, False])
check("In the room that then stays the same for ever the trace is hardly better than chance", abs(tells(worlds["grown, then for ever the same room"]) - chance) < .2, f"{tells(worlds['grown, then for ever the same room']):.3f}, chance {chance:.3f}")
beat = []
for _ in range(200):
    p = rng.dirichlet(np.ones(12) * rng.choice([.1, 1, 10]))
    best, others = int(p.argmax()), rng.permutation([i for i in range(12) if i != int(p.argmax())])[:rng.integers(1, 11)]
    beat.append(p[best] / (p[best] + p[others].sum()) - 1 / (1 + len(others)))
check("No number is needed for the beginning: wherever there is any order at all, some trace tells of its past better than chance, and where there is none, no trace does", min(beat) > 0, f"smallest margin {min(beat):.0e} in {len(beat)} tries")

print(f"\n{sum(results)}/{len(results)} checks passed (seed {SEED})")
sys.exit(0 if all(results) else 1)
