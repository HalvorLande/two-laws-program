"""Check E of PLAN.md: coin-toss orders (seeds 101 to 120) and other audit schedules."""
from common import *
import math, random, numpy as np
out = {}; N = 1 << 18; audit = np.array(literal_audit(N)); T = np.arange(N)
def interval(v): v = np.array(v); h = 2.093 * v.std(ddof=1) / math.sqrt(len(v)); return [float(v.mean()), float(v.mean() - h), float(v.mean() + h)]
share = {j: [] for j in (12, 14, 16, 17, 18)}; tail = {x: [] for x in (2, 8, 32, 128)}; mid = []
for seed in range(101, 121):
    s = np.random.default_rng(seed).integers(0, 2, N)
    learn = np.full(N, N * 4); u = T[(audit >= 0) & (s != s[audit])][::-1]; learn[audit[u]] = u  # first audit by the other lab
    n1 = T[:-1][s[1:] != s[:-1]]; learn[n1] = n1 + 1
    for j in share: e = (1 << j) - 2; share[j].append(float((learn[:e + 1] > e).mean()))
    e = (1 << 16) * 3 // 2; mid.append(float((learn[:e] > e).mean()))
    w = T[1000:2000]
    for x in tail: tail[x].append(float((learn[w] > w + x * w).mean()))
def law(n, x):                         # chance that the other lab has not learned n after a wait of x*n
    audits = sum((1 << q) - 3 - n <= n + x * n for q in range((2 * n + 3).bit_length(), 40))
    return 0.5 ** (1 + audits - ((n + 2) & (n + 1) == 0))
out["E1_coin"] = {"seeds": "101..120", "share_unknown_to_someone_at_2^j-2": {j: interval(v) for j, v in share.items()}, "limit": 1 / 3,
    "same_at_1.5*2^16": interval(mid), "limit_there": 11 / 36,
    "chance_of_waiting_longer_than_x_times_the_age": {x: dict(measured=interval(v), exact=float(np.mean([law(n, x) for n in range(1000, 2000)]))) for x, v in tail.items()}}
def deliver(order, m, rule, N, rng):   # share of events 0..199 that every lab has learned by N
    known = [set() for _ in range(m)]; cur = None; done = set(); held = sweep = 0
    for t in range(N):
        w = order(t); c = cur
        if rule == "random":           # event c with weight about 1/(c log^2 c), drawn independently of the order
            z = math.log(2) / max(rng.random(), 1e-9); c = int(math.exp(min(z, 30))) - 2; c = c if c < t else None
        for e in (t, t - 1, c):
            if e is not None and 0 <= e < 200: known[w].add(e)
        done.add(w); held += 1
        if cur is None: cur, done, held, sweep = t, set(), 0, sweep + 1
        elif rule == "step" or (rule == "wait" and len(done) == m) or (rule == "dwell" and held >= sweep):
            cur = cur - 1 if cur else None; done = set(); held = 0
    return min(len(k) for k in known) / 200
orders = {"four in a row": (lambda t: (t - 1) // 4 % 2, 2), "rotation of 5": (lambda t: t % 5, 5),
          "runs doubling in length": (lambda t: (t + 1).bit_length() % 2, 2)}
out["E2_share_of_first_200_events_known_to_all_by_2^18"] = {n: {r: deliver(o, m, r, 1 << 18, random.Random(7))
    for r in ("step", "wait", "dwell", "random")} for n, (o, m) in orders.items()}
save("results_random.json", out)
