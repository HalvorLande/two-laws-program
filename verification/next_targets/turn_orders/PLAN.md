# Plan: which orders of turns give the right to replay?

Written 23 December 2026, before any code was run. Pure mathematics plus exhaustive checking; randomness only in part E.

## Model (read from the Agda on origin/main)
Event n is one free bit f(n), written at time n by lab s(n). All bit streams are lawful. At time m only the mover sees anything:
f(m-1), the audited bit f(a(m)), and its own f(m). The cursor is reset to the whole log when empty, otherwise it steps back by one.
Labs remember everything and know the order s. "Knows" = same value in every history the lab cannot rule out.

## Statements to be proved on paper, then attacked by computation
- **P1 schedule.** For 2^k-1 <= m <= 2^(k+1)-2, a(m) = 2^(k+1)-3-m, and nothing is audited if that is -1.
- **P2 criterion.** Lab w comes to know event n iff w = s(t) for some t in T(n) = {n, n+1} u {2^k-3-n : 2^k >= 2n+4}.
  Both informed iff every n has a t > n with s(t) != s(n) and (t = n+1 or t+n+3 is a power of two).
- **P3 replay.** Without the tally, for any pair A != B: iff informed. With it, for all pairs: iff the lab misses at most one event ever.
  For one pair: iff each distance d between neighbouring missed events satisfies A X B = B X A for all words X of length d-1.
- **P4 equal runs** of length L = 2^b q, q odd, starting at times congruent to s mod L. Some start fails iff q = 2^j - 1.
  Then the number missed per run is #{0<=t<2^b : 0 <= c-t <= L-2}, c = (2^(b+1)-3-2s) mod 2L.
  Runs of 2 work iff they start at odd times, runs of 3 iff the start is not 2 mod 3, runs of 4 iff it is 3 mod 4, runs of 5 always.
- **P5 coin.** I.i.d. turns: everything is learned with probability one, nothing is missed in the long run, the mean delay is infinite,
  and at times 2^k-2 the share of events not yet known to both tends to 1/3.
- **P6 several labs.** Strict rotation of m >= 3 labs always leaves infinitely many events missed. Good periodic orders exist for every m.
- **P7 schedules.** No schedule fixed in advance works for every fair order. One that waits until every lab has moved does.
  One with ever longer dwell works for all orders with bounded waits. An independent random one works for each fair order with probability one.

## Checks
- **A** Exhaustive, two labs: all orders of times 0..M and all bit histories, literal replay of the Agda `push`, labs' knowledge by grouping
  indistinguishable histories. No use of P1 or P2 in the enumeration. M up to 12 for knowledge, up to 9 for replay with and without the tally
  (free words, constant maps, S3, A4 and a commuting pair).
- **B** All periodic orders of period up to 14 against P2's residue form, horizon at least 2^14. Equal runs up to L = 64, all starts, against P4.
- **C** Unequal runs (a, b), a, b <= 6, all starts: table, exploratory.
- **D** Three labs: exhaustive to a feasible M. Rotation for m = 3..64. Constructed good orders.
- **E** Seeds 101..120, horizon 2^18: coin share at 2^k-2 against 1/3 and the delay tail against the exact law. Schedules of P7.
- **Controls that must fail**: criterion with the constant 3 replaced by 2 or 4; criterion without the sight of the last entry.

**Pass**: zero disagreements in A, B, D, and every control disagrees somewhere. E: exact value inside the 95% interval over seeds.
**Fail**: any single disagreement refutes the statement concerned and is reported.

## Amendments
- **23 December, after a first small run (M <= 9, replay M <= 7).** Check A first compared P3's one-pair clause batch by batch. That is stronger than P3
  and false for calls that are not invertible: with constant maps a batch that ends in a known call can be replayed although earlier calls are unknown.
  1,018 of 172,032 comparisons failed, all for the constant maps. P3 speaks of all batches together, and is now tested in that form for every pair.
  The batch-by-batch form is kept for invertible calls and free words. The A4 pair had no good distance, so a second A4 pair with distance 3 was added.
- **23 December, checks B to E.** Split into three scripts to run in parallel. Changes: E2 uses horizon 2^18 and seed 7, the enumeration in D reaches M = 9 and 7
  for the waiting schedule, and B compares events p to 31 on a literal schedule of length 2^20. The first run of B2 reported 741 disagreements in 2,080 cases.
  The script had applied P4's count to every run length, while P4 states it only for q = 2^j - 1. The script was corrected, P4 was not changed, and the rerun has none.
- The Lean file and check C were not part of the registered pass criterion.
