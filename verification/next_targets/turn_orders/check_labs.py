"""Check D of PLAN.md: several labs, and the schedule that waits, with histories enumerated."""
from common import *
import itertools, numpy as np
def hist_check(m, M, rule):
    X = np.arange(1 << (M + 1)); bad = checks = late = 0
    for o in itertools.product(range(m), repeat=M + 1):
        seen = np.zeros((m, X.size), np.int64); cur = None; done = set(); start = 0; cell = []; sweeps = []
        for t in range(M + 1):                                # cur = event under the cursor
            tip = (X >> (t - 1)) & 1 if t else 0 * X
            aud = (X >> cur) & 1 if cur is not None else 0 * X
            seen[o[t]] |= (tip + 2 * aud + 4 * ((X >> t) & 1)) << (3 * t); cell.append(cur); done.add(o[t])
            if cur is None: cur, done, start = t, set(), t
            elif rule == "step" or len(done) == m:
                done = set()
                if cur == 0: cur = None; sweeps.append(start) # a sweep over events 0..start is complete
                else: cur -= 1
        for v in range(m):
            _, c = np.unique(seen[v], return_inverse=True); c = c.ravel()
            hi = np.zeros(c.max() + 1, np.int64); lo = np.full(c.max() + 1, X.size - 1)
            np.bitwise_or.at(hi, c, X); np.bitwise_and.at(lo, c, X); unk = np.unique(hi & ~lo); assert unk.size == 1
            pred = sum(1 << n for n in range(M + 1) if v not in {o[t] for t in range(M + 1) if t in (n, n + 1) or cell[t] == n})
            bad += int(unk[0]) != pred; checks += 1
            if sweeps: late += any(int(unk[0]) >> n & 1 for n in range(sweeps[-1] + 1))
    return dict(labs=m, M=M, rule=rule, checks=checks, disagreements=bad, swept_but_unknown=late)
out = {"D1_enumerated": [hist_check(3, 6, "step"), hist_check(4, 5, "step"), hist_check(2, 9, "wait"), hist_check(3, 7, "wait")]}
def reach(s):                          # for each residue the number of labs that learn it, periodic order
    p = len(s); P = recurring(p)
    return [len({s[r], s[(r + 1) % p]} | {s[(h - 3 - r) % p] for h in P}) for r in range(p)]
rot = {m: reach(list(range(m))) for m in list(range(2, 65)) + [1228]}
out["D2_rotation"] = dict(works=[m for m in rot if min(rot[m]) == m], labs_reached_min_max={m: [min(r), max(r)] for m, r in rot.items()})
cons = {}
for m in range(2, 41):
    e = m if m % 3 else m + 1; p = 3
    while p < e + m: p *= 3
    s = [t if t < m else t - e if e <= t < e + m else 0 for t in range(p)]
    cons[m] = [p, min(reach(s)) == m]
out["D3_constructed_order_period_and_success"] = cons
short = {}
for p in range(3, 10):
    G = [s for s in itertools.product(range(3), repeat=p) if len(set(s)) == 3 and min(reach(list(s))) == 3]
    short[p] = [len(G), "".join("ABC"[x] for x in G[0]) if G else None]
out["D4_three_labs_good_orders_by_period"] = short
save("results_labs.json", out)
