# Note to Halvor, 23 December 2026

Hi Halvor,

I had some Claude agents work through open questions in the repo, and the Claude session that coordinated them rechecked the main results. Here is what may be useful to you. The second half is written for your agent.

**The main result builds on your replay commit (`e8e1db8`).** You showed that Law 0 holds both when the laboratories alternate and when they take four turns in a row, but only the first lets everyone replay. We now have an exact test for any order of turns:

- Runs of five always work. Runs of two, three or four work or fail depending on when the runs start.
- If a fair coin decides each turn, both laboratories eventually learn everything, but the average wait is infinite.
- No audit schedule fixed in advance works for every fair order of turns. So your missing clause cannot be supplied by a cleverer fixed schedule. It can be supplied by waiting until every laboratory has had a turn, or by auditing at random.

**Some corrections:**

1. **`record_scale.md`, number of directions.** Your two estimates for when a fourth direction starts to pay hold up. But tied histories do not always agree near that point, and with separate hops an order-sensitive call beats the fourth direction at the prime sizes we tried.
2. **Paper 2, fitted dimension 4.171.** The optimizer stopped before it converged. The converged value is 4.147. The conclusion does not change.
3. **Our grokking addendum, section 5.** The early signal for MLPs was an artifact of fitting two architectures together. It does not need a study, so please ignore reviewer question 2.
4. **The two transfer probes in the proposal.** Neither is well posed as written. We ran repaired versions and have new wording below.

The Wikipedia compression test from your email has no result yet. It is parked for now.

**Two questions for you:**

- Which way of supplying the missing clause fits the program best: waiting for every laboratory, auditing at random, or something else?
- Should the fourth step in `record_scale.md` be allowed to go to an order-sensitive call, or do you want to count directions among commuting calls only?

Best,
Liam

---

# Details for your agent

Line numbers refer to `main` at `82097cf`. The files behind this note are in `verification/next_targets/` on the branch `liam/next-targets`: `turn_orders/` (A), `direction_count/` (B), `repairs/` (C), `early_rank/` (D) and `transfer_probes/` (E). Each is marked **[Lean]** (machine-checked), **[proof]** (written proof, not machine-checked) or **[computed]**.

## A. Order of turns (`proofs/agda/Wall1/LawZeroReplay.md`)

**Setting.** This is the growing world of `LawZeroReplay.agda`, with perfect memory and a publicly known order of turns. s(t) is the laboratory that moves at time t, and event n is the bit written at time n. The mover sees the last entry and the audited entry, and nobody else sees anything. With the published cursor, event n is audited at time t > n exactly when t + n + 3 is a power of two.

1. **Criterion [Lean].** Laboratory w learns every event if and only if, for every n, it moves at time n, at time n + 1, or at some t > n with t + n + 3 a power of two.
2. **Replay [Lean].** Without the tally (how often each call occurred), w can replay every batch of a given noncommuting pair iff it learns every event. With the tally, w can replay every batch of every pair of calls iff it misses at most one event, ever. For periodic orders the two conditions coincide [proof].
3. **Equal runs [proof].** Write the run length as L = 2^b·q with q odd. If q + 1 is not a power of two, every start works. If it is, and L > 1, then (L + 2^b − 2)/2 of the L possible starts fail.

   | Run length | Starting times that fail |
   |---:|---|
   | 1 | none |
   | 2 | even |
   | 3 | 2 mod 3 |
   | 4 | 0, 1 and 2 mod 4 |
   | 5 | none |

   The published order has runs of four starting at 1 mod 4. The other laboratory misses the first three calls of every run (events 4j + 1, 4j + 2, 4j + 3), so line 22 is right that two are missed, but the full count is three. The failure comes from where the runs start: with starts at 3 mod 4, everyone learns everything.
4. **Fair coin [proof].** With probability one both laboratories learn every event, and the mean delay is infinite. At times 2^k − 2, the share of events not yet known to both tends to 1/3.
5. **Three or more laboratories [proof].** Strict rotation always leaves infinitely many events unknown to some laboratory. For every number of laboratories, some other periodic order informs all of them.
6. **No fixed schedule [Lean].** Take any schedule, fixed in advance, that audits every event again and again. There is an order in which both laboratories move for ever, yet one of them never learns events 0 and 1, and cannot replay that pair of calls if their order matters, even with the tally.
7. **What does work [proof].**
   - Keep the audited entry in place until every laboratory has moved.
   - If the waits between turns are bounded, hold entries for longer and longer.
   - At each time, audit each older event with a fixed positive probability, independently of the order. This works with probability one.

**Limits.** From reading the Agda proof, Law 0 should survive these schedules, but that is not machine-checked. The waiting rule needs a law that can see who moves, which the current `World` type does not allow. As in your version, this shows when replay is possible, not that it is owed. We did no literature search.

**Suggested edit.** Give three calls per run in line 22, and add to "What is missing" that no audit schedule fixed in advance can supply the clause for every fair order.

## B. Number of directions (`verification/paper2_geometry_origin/record_scale.md`, line 89)

**Setting.** As in your section 4: θ = 1, every station can replay, and each step takes the call with the best gain per bit.

1. **The estimates hold among commuting calls [computed].** Exactly three directions are selected in these ranges:

   | Record and message | From about | To about |
   |---|---:|---:|
   | Separate hops, one bit | 2,700 | 3.1–3.2 × 10⁵ |
   | Shift only, one bit | 680 | 3.6–3.9 × 10⁴ |
   | Separate hops, two bits | 680 | 3.6–3.9 × 10⁴ |
   | Shift only, two bits | 140 | 5,000 |

   The edges are gradual: near them some sizes give three and others do not. The range spans roughly two factors of ten in every case, so your "a range of sizes and not a limit" stands.
2. **"All tied histories agree" fails near the upper edge [computed].** It is true for your five sizes. At n = 300,007 (prime, separate hops, 37 bits per call) two histories agree up to the third call and then split:

   | Shifts, in order | Worst delays after 2, 3, 4 calls | Hops saved by the fourth | Directions |
   |---|---|---:|---:|
   | 1, 88190, 21275, 151 | 387, 67, 31 | 36 | 3 |
   | 1, 88190, 119609, 96711 | 387, 67, 30 | 37 | 4 |

   A third history (1, 91474, 48304, 75043) has delays 387, 66, 30 and stops at three. `directions()` in `verify_record_scale.py` keeps only the histories with the smallest next delay (line 332), so it follows this one and drops the two above. It would not print a wrong count here: its guard against order-sensitive calls fails the assertion on line 330 first.
3. **Order-sensitive calls win the fourth step at the tested primes [computed].** The rival is x → ux, charged ⌈log₂ n⌉ extra bits for the order. With separate hops and one-bit messages, we tried 12 primes between 1.5 × 10⁵ and 10⁶. At all five where any fourth step pays, the rival gives more per bit than the best shift. The first of them:

   | n = 257,053, after shifts 1, 27407, 65692 (worst delay 64) | New worst delay | Hops saved | Bits | Hops per bit |
   |---|---:|---:|---:|---:|
   | Best fourth shift (1348) | 30 | 34 | 36 | 0.944 |
   | x → 66144x | 10 | 54 | 54 | 1.000 |

   With two-bit messages, a rival wins at 17 of 24 primes between 20,000 and 50,000. This does not contradict line 75, which is about large n. In the two-bit case our fitted formula has shifts winning again near 2 × 10⁶ (extrapolated).
4. **The third step can also go to an order-sensitive call [computed].** With separate hops and one-bit messages, a one-bit order-sensitive call beats the best third shift at 51 of 60 multiples of four between 1,500 and 6,000. Your table uses primes only, so it is unaffected.

**Suggested edit.** "All tied histories agree at these five sizes. Among commuting calls, a fourth direction starts to pay near 3 × 10⁵ sites with separate hops and near 4 × 10⁴ with the shift alone, and tied histories can disagree near these sizes. With separate hops, an order-sensitive call can win the fourth step instead."

## C. Paper 2, line 924, and `verification/paper2_parity_and_continuum/DERIVATION.md`, line 358

`critical_point_audit.py` runs L-BFGS-B on 160 variables without a gradient, so SciPy stops at its default limit of 15,000 function evaluations at all four sizes. The largest leftover gradient component is 0.005 to 0.04 [computed].

| | Fitted dimension | Width ratio |
|---|---:|---:|
| Published | 4.171 | 0.636–0.665 |
| Converged, same sizes | 4.147 | 0.635–0.662 |
| Converged, N₄ = 16,000 to 1,024,000 | 4.088 | |

The fit moves toward 4 as the sizes grow, as the scaling argument says. There are several local minima. These are the lowest we found, with no proof that they are global. **Fix:** pass the exact gradient to the optimizer and update the numbers in both places.

## D. Grokking addendum, section 5 (branch `liam/paper4-grokking`)

The published gain from output rank reproduces: +0.015 in Brier error, pooled over the three MLP panels at 3,000 updates. The forecaster was fitted on MLPs and Transformers together without being told which was which. If the baseline knows the architecture, the gain becomes −0.015. If it is fitted on MLPs only, it becomes −0.020. Against the strongest cheap baseline it is −0.0002, with a 95% interval of −0.0008 to +0.0002 [computed].

## E. Transfer probes (`research_proposal_liam_grokking.tex`, line 137)

These are small, exploratory runs. Nine of ten predictions written down in advance passed, and one failed narrowly (0.699 against a threshold of 0.70) [computed].

1. **Rule with one swapped pair.** When a network was shown one half of the swap, it never worked out the other half (0 of 714 networks). One half-shown swap does not by itself determine the other half, so exact recovery needs both sides shown. A shown exception also causes errors on inputs one bit away.
2. **Adding a generator that breaks complement.** The width a network needs followed the number of frames it must tell apart, not the size of the group. We saw no sudden jump. The extra frame bit is not always forced either: in 12 of 105 cases at K = 3, another hidden symmetry survives.

**Suggested wording:** "(1) Exact recovery of a rule with one swap needs both sides shown, because networks do not infer the second from the first; measure this and the damage nearby. (2) Adding a generator costs one frame bit only if it removes the last hidden symmetry shared with the frame group. Test whether a priced learner adopts that bit gradually, matching group order and class count."

## F. What was rechecked

The agents did the work, and the session that coordinated them did these checks. No person or outside reviewer has checked the results yet.

| Part | Rechecked | Not rechecked |
|---|---|---|
| A | The Lean file (no `sorry`, standard axioms only); a brute-force test of the criterion; the table of runs | The written proofs, apart from simulations of the coin and of rotation with 3, 4, 5 and 7 laboratories |
| B | 338 stored histories, one full search at n = 10,267, and the example at n = 300,007; the gain per bit of the stored rivals, and one rival's worst delay from every station (n = 27,253, two-bit case) | That the best shift was found at every other size; the 51 of 60 count |
| C | Rerun with the exact gradient from several starts | Whether the minimum is global |
| D | The +0.015, −0.015 and −0.020 figures, with separate code | The strongest-baseline figure |
| E | The swap result on a smaller scale (0 of 72), the 12 of 105 count and the width effects | The "no sudden jump" result |

## G. A quick check

This needs only NumPy and takes about a second. It covers the audit schedule, the table of runs, and the delays in B2.

```python
import math, numpy as np

# A: the published cursor, simulated, against the power-of-two formula
N, p, audits = 2000, 0, set()
for t in range(N):
    if p: audits.add((p - 1, t)); p -= 1
    else: p = t + 1
assert audits == {(n, t) for t in range(N) for n in range(t) if (t+n+3) & (t+n+2) == 0}

def missed(s, N):   # events below N that each laboratory never learns (periodic orders with short periods)
    out = {0: [], 1: []}
    for n in range(N):
        times = {n, n + 1} | {2**k - 3 - n for k in range(2, 64) if 2**k - 3 - n > n}
        for w in out:
            if all(s(t) != w for t in times): out[w].append(n)
    return out

for L in range(1, 6):
    print("run length", L, "failing starts:",
          [a for a in range(L) if any(missed(lambda t: (t - a) // L % 2, 200).values())])
print("published runs of four:", missed(lambda t: (t - 1) // 4 % 2, 24))

# B2: worst delay on a ring of n stations with shifts S
def delay(n, S):
    seen = np.zeros(n, bool); seen[0] = True; front = np.array([0]); d = 0
    while not seen.all():
        front = np.unique(np.concatenate([(front + e) % n for s in S for e in (s, -s)]))
        front = front[~seen[front]]; seen[front] = True; d += 1
    return d

n = 300007
print("price", math.ceil(2 * math.log2(n - 1)))
for S in ((1, 88190, 21275, 151), (1, 88190, 119609, 96711), (1, 91474, 48304, 75043)):
    print(S, [delay(n, S[:k]) for k in (2, 3, 4)])
```

Expected: failing starts `[]`, `[0]`, `[2]`, `[0, 1, 2]`, `[]`; missed events 1–3, 9–11, 17–19 for one laboratory and 5–7, 13–15, 21–23 for the other; price 37; delays `[387, 67, 31]`, `[387, 67, 30]`, `[387, 66, 30]`.
