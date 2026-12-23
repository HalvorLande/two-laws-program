"""Checks P1, B and C of PLAN.md."""
from common import *
out = {}; H = 1 << 20; audit = literal_audit(H)
out["P1_schedule_errors_below_2^20"] = sum(a != (1 << (t + 1).bit_length()) - 3 - t for t, a in enumerate(audit))
times = {n: [] for n in range(64)}
for t, a in enumerate(audit):
    if 0 <= a < 64: times[a].append(t)
err = tot = 0; per = {}
for p in range(2, 15):
    g = 0
    for bits in range(1, 2 ** p - 1):
        s = [bits >> i & 1 for i in range(p)]; B = bad_residues(s); g += not B
        for n in range(p, 32):
            missed = s[(n + 1) % p] == s[n % p] and all(s[t % p] == s[n % p] for t in times[n])
            err += missed != (n % p in B); tot += 1
    per[p] = [g, 2 ** p - 2]
out["B1_periodic"] = dict(comparisons=tot, disagreements=err, informing_orders_by_period=per)
def run_order(a, b, s):                # runs of a and b in turn, a run of a starts at time s
    p = a + b; return [0 if (t - s) % p < a else 1 for t in range(p)]
def predicted(L, s):
    q = L // (L & -L)
    if q & (q + 1): return 0            # P4: nothing is missed unless q = 2^j - 1
    b = (L & -L).bit_length() - 1; c = (2 ** (b + 1) - 3 - 2 * s) % (2 * L)
    return sum(0 <= c - t <= L - 2 for t in range(2 ** b))
err = tot = 0; table = {}
for L in range(1, 65):
    q = L // (L & -L); miss = []
    for s in range(L):
        o = run_order(L, L, s); B = bad_residues(o); tot += 1; err += len(B) != 2 * predicted(L, s); miss.append(len(B) // 2)
        direct = {n % (2 * L) for n in range(2 * L, 4 * L) if o[(n + 1) % (2 * L)] == o[n % (2 * L)]
                  and all(o[(pow(2, e, 2 * L) - 3 - n) % (2 * L)] == o[n % (2 * L)] for e in range((2 * n + 3).bit_length(), 200))}
        err += direct != B
    err += any(miss) != (q & (q + 1) == 0 and L > 1)
    if L <= 16 or any(miss): table[L] = dict(starts_that_fail=[s for s in range(L) if miss[s]], missed_per_run=miss)
out["B2_equal_runs"] = dict(cases=tot, disagreements=err, table=table)
out["C_unequal_runs_failing_starts"] = {f"{a},{b}": [s for s in range(a + b) if bad_residues(run_order(a, b, s))]
    for a in range(1, 7) for b in range(a + 1, 7)}
save("results_periodic.json", out)
