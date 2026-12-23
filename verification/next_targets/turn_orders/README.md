# Which orders of turns give everyone the right to replay?

23 December 2026 · [Proofs](PROOFS.md) · [Lean](TurnOrders.lean) · [Plan](PLAN.md) · Follows `proofs/agda/Wall1/LawZeroReplay.md` on `origin/main`

**What matters is when the turns fall against the audits, not how long the runs are.** Event n is audited exactly at the later times t for which t+n+3 is a power of two. So

> both laboratories learn every event iff each event n has a later time t, with t = n+1 or t+n+3 a power of two, at which the other laboratory moves.

| Order of turns | Everyone learns everything? |
|---|---|
| Alternating | Yes |
| Runs of 2 | Yes if runs start at odd times. Otherwise the first call of each run is lost |
| Runs of 3 | Yes, unless runs start at times 2 mod 3. Then the middle call is lost |
| Runs of 4 | Only if runs start at times 3 mod 4. The published order starts at 1 mod 4 and loses **three** calls per run, not only the two reported |
| Runs of 5 | Always |
| Equal runs of length 2^b·q, q odd | Always, unless q+1 is a power of two. Then a known share of the starts fails |
| Fair coin | Yes, with probability one. But the mean delay is infinite, and at the end of each sweep a third of all events is still unknown to one laboratory |
| Strict rotation of 3 or more laboratories | **Never.** With 1,228 in rotation, an event reaches at most 104. Other periodic orders work for every number |

**Replay.** Without the tally, replay needs every event. With it, a laboratory can replay all batches of all calls iff it misses at most one event ever. For periodic orders the
two agree. For one fixed pair of calls the tally can help more: two noncommuting swaps can be replayed if all missed calls lie an even distance apart.

**Can the audits supply the missing clause?** Not with a schedule fixed in advance. For each one, some order that lets both move for ever hides two consecutive calls from one laboratory for good.
Three changes do work:

1. wait at each entry until every laboratory has moved (any fair order)
2. hold entries longer and longer (any order with bounded waits)
3. choose the audited entry at random (each fair order, with probability one)

So the clause needs a rule that looks at who has moved, a bound on the waits, or chance.

## Status

| | |
|---|---|
| Proved in Lean, no `sorry`, standard axioms only | Schedule, criterion, both replay equivalences over all pairs, no fixed schedule, the two published orders |
| Proved on paper | Equal runs, coin, rotation, constructed orders, the one-pair rule, the three working schedules |
| Checked by enumeration | All 16,380 two-lab orders up to 13 turns, each against all bit histories: 32,760 knowledge checks, 0 disagreements. Replay: 1,290,240 checks, 0. Three and four labs and the waiting rule: 44,676, 0 |
| Checked by calculation | All periodic orders up to period 14 and equal runs up to 64: 0 disagreements. Coin, 20 seeds: 0.33341 [0.33309, 0.33373] against 1/3 |
| Controls | Constant 2 or 4 instead of 3, or no sight of the last entry: 15,746 to 29,108 disagreements |

Two first runs disagreed. One had tested a stronger statement than planned, the other had applied a formula outside its stated range. [The plan](PLAN.md#amendments) records both.

## Limits

- This is a toy world. It shows when replay is *possible*, not that it is *owed*, and says nothing about physics or real stations.
- Neither Law 0 nor Law 2 selects a working order or schedule. That Law 0 survives the three schedules is read off the Agda proof, not machine-checked.
- Waiting can be very slow: with runs that double in length, 46% of the first 200 events had reached both after 2^18 turns.
- With four or more laboratories and one audit per turn, a growing backlog is unavoidable.
- That an agent knows exactly what it has met, and that fair delivery needs waiting, are standard in epistemic logic and reliable broadcast. The specific part is the criterion for this cursor. No literature search was made.

## Commands

```bash
clang -O2 -o /tmp/brute brute.c && /tmp/brute 12 9 > brute_output.jsonl
for f in periodic labs random; do python3 check_$f.py & done; wait
~/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean -j1 TurnOrders.lean
```

Under ten seconds each.
