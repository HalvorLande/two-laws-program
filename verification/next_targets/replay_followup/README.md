# Replay under sparse turns and the fifth call

See [CAPACITY.md](CAPACITY.md) for the sharp active sight thresholds with memory under fair and bounded-gap orders.
28 December 2026. Companion to LawZeroReplay.md and record_scale.md on origin/main at cfa8b03. The Lean and numerical inputs are from verification/next_targets in Liam’s local two-laws-program checkout.

## Who chooses the next entry? (Lean 4.28)

Allow the mover to request one older entry by index. On its local turn k starting at zero, each lab uses the published cursor pos(k) against the global log. Zero means no audit and n+1 quotes event n. The lab only needs its own turn count and indexed read access. No roster, new randomness or information about other labs' turns is needed to choose the index.

Local.lean proves legality, repeated delivery to each infinitely active lab and replay with tally for every pair of calls in TurnOrders. Every local count occurs and is at most global time. For event n and any deadline N, the local count 2^(N+2n+4)−n−3 is late enough and hits n by audit_iff. This loose witness proves recurrence, with no latency guarantee.

The quantifiers matter. A single deterministic rule taking the mover's count as input handles all fair orders. Its realized sequence of indices depends on the order. This does not contradict no_fixed_schedule. The original world has a common cursor independent of the mover. This extension requires indexed reads and is not a verification of the Agda World axioms. Commuting calls with public counts avoid needing order delivery altogether.

## Exact random thresholds (written proof)

Assume at least two labs, countably many at most, perfect memory, and independent draws at time t with prescribed probabilities p(t,n) for n<t. One index at most is drawn and its identity is known to the mover. Set other probabilities to zero. The order is fixed independently of the draws. Fair means each lab moves infinitely often. The following statements each hold for every fixed fair order with probability one, with the exceptional set allowed to depend on the order.

* Every lab learns every event iff for each n, liminf as t grows of p(t,n) is positive.
* Every lab can replay all finite batches of arbitrary pairs of calls with public tallies iff for every distinct i,j, liminf of p(t,i)+p(t,j) is positive.

Proof. Take a target set of one or two events. After its last event, each sufficiently late turn of a given lab has probability at least some ε>0 of hitting that set. The chance of missing k such opportunities is at most (1−ε)^k. Take the countable intersection over labs and targets. For pairs, hitting every pair means missing at most one event, exactly TurnOrders.replays_iff. For singletons use informed_iff.

Conversely, if the relevant liminf vanishes, assign one lab only a sparse subsequence of turns after the last target event plus one, with gaps at least two and target probabilities ≤2^(−k−2) for k starting at zero. Distribute remaining turns fairly among the other labs. The sparse lab neither writes nor sees a target as the preceding event. A union bound gives probability at least 1/2 of never hitting the target. This also proves necessity without independence for fixed marginal laws. For one specified order, the exact miss probability absent direct sightings is the product of the one-turn miss probabilities. A certain hit or divergent sum suffices.

The sufficiency bound also covers almost-surely fair schedulers choosing the mover from past draws before fresh independent randomness. Condition successively at those turns, without conditioning on the whole resulting turn order. A scheduler seeing the current draw first can defeat a recurrent draw sequence by assigning audits of 0 and 1 and the first three turns to one lab and everything else to the other. Recurrence of 0 and 2 ensures fairness. These are different information assumptions.

**Uniform control.** Give lab B only turns 8,16,32,… and lab A the rest. Uniform choice among all t older events misses both 0 and 1 forever for B with probability ∏ over k≥3 of (1−2/2^k), between 0.57757 and 0.57765. The event-0 miss probability alone exceeds 0.77. The finite product through k=14 bounds from above and multiplying by one minus the remaining tail sum bounds from below. Each event nevertheless recurs globally almost surely by divergence of the harmonic series.

**Working rule.** Draw n with mass 2^(−n−1) and redirect as-yet nonexistent entries to the last event at positive times. No audit at zero. This gives each existing entry a persistent floor. For a strict separation, redirect mass for event 0 to event 1 once available, leaving 0 probability 1/(2t) at t≥2 and sharing the remainder of its original mass with 1. Global recurrence survives. Every pair still has a floor, yet the singleton 0 fails the universal delivery test. These rules are additional assumptions, not derived selection laws.

## What follows a winning fourth call? (computed and bounded)

For separate hops at θ=1 with m bits per saved hop and diameter D after the fourth call, any fifth call saves at most m(D−1) bits per station. Even a complete graph has diameter one. If this is below c=ceil(2 log₂(n−1)), no additional call can pay, even with zero incremental replay overhead. This assumes the same per-call price, no removal or repricing of old calls, and only delay gains.

verify.py rechecks the recorded first history at each tested prime. It compares the multiplier witness with the best fourth shift by cross multiplication, charging ceil(log₂ n) extra for replay. In the one-bit sample 5/12 witnesses suffice and strictly beat the shift. Their maximum remaining gain is 10 against a minimum price of 36. For two bits 17/24 do so, with maximum 16 against minimum 30. All 22 witness continuations therefore stop. At n=257053 the diameter goes from 64 to 10 for 54 bits, exactly sufficient. The best shift on that history saves 34 for 36. No fifth call can save more than 9.

These are conditional continuations. The multiplier search was sampled. This checks recorded diameters, not a fresh graph search or a proof of global optimality. Other histories or winners need their own bound. No physical conclusion follows.

## Reproduce

Run sh check.sh and python3 verify.py | diff - results.json from this folder. Set TARGETS to the source next_targets folder and LEAN to a Lean 4.28 executable if needed. The first Lean draft included an unused monotonicity lemma with an invalid rewrite. The second unfolded an exponent inconsistently. Both issues were removed before the clean check. No probability proof is claimed in Lean.

## Follow-up — changing sight while keeping the legal acts

At main cfa8b03, LawZero.agda separates Setting.sees from Setting.quotes. For a fixed public two-lab order σ satisfying Rota.hand, keep Growing, the acts, legal quotes, public turn order and holdings. Only change the second bit shown to the mover. The first stays the last entry. The second is the entry selected by pos on the mover's number of earlier turns, read from the state's log. Keep the original off-turn blank. The turn count can be recovered from σ and the height. No extra state field or larger sight alphabet is needed. Computing the index and retrieving the bit are additional access assumptions.

**Checked in Lean, Sight.lean.** bridge shows this read uses an actual log suffix. informed proves that for each lab and event there is a finite deadline by which agreement of that lab's sights forces agreement on the bit, even ignoring remembered acts. joint shows the combined sights determine the writes. sighted separates all-zero from all-one histories at every positive mover time. hidden gives, at every time from 3 onwards, identical current sights and identical future writes with a later clash of global cursor bits. separation checks that in the published four-turn order the false lab can learn event 1 while the old quote channel misses it forever.

**Correspondence argument, not Agda checked.** In LawZeroReplay.agda, Rota's FiniteViewpoints witnesses follow from sighted and hidden at arbitrarily late mover times, with Grown.seals for the two runs and Grown.again turning the differing global cursor bits into disjoint legal acts. For undivided, joint identifies writes so Grown.along identifies states. LivingMeasures and OpenChoices depend on the unchanged turns, quotes and world. The existing holdings and living data do not inspect the sight function. The looks field of Alike suffices for Informed, then replay follows by agreement on each finite batch. This is a candidate setting under the existing fields, not a derivation for all settings.

**Limit.** Reaches-all requires a forced quotation or authorship. Sight alone cannot change it. In the published four-turn example event 1 is neither authored nor quoted by the false lab. The two-cell replacement also loses a practical property. At t=4 the current sight alone cannot always determine the required old quote (blind_quote, checked by reduction). At t=5 the initial attempted witness failed because the two cursors coincide. Neither statement addresses reconstruction from the mover's entire memory. If current visibility of both required quotations is essential, retain both original cells and expose the local read separately. That costs a third sight bit and the hidden-witness check below.

**Three-cell alternative, checked in Lean.** triple_quotes recovers the original last and audit bits by projection. triple_informed establishes delivery. triple_hidden shows that the extra bit preserves the hidden-history witness at every mover time t ≥ 4. Of events 0, 1 and 2, at least one is read by neither cursor and the last event is later than all three. Flip that one event and wait until the original cursor returns to it. This variant is preferable if a mover must see both legal quotations immediately. In Agda it would require a new finite sight encoding, for example pairing the original sight with one bit and doubling its code space. The world and forced quotations stay fixed. No minimality claim is made for the extra bit.
