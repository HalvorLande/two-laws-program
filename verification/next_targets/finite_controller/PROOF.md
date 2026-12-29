# Where the information about turn order enters

## The checked lower bound

Write 01 repeatedly. Form tape i by reversing just block i to 10. On tapes i and j with i < j, the two-call query at 2i has equal counts and opposite order. A single-call query there also changes the call. It suffices to make one lab's full transcript identical on two tapes.

Suppose q does not tend to infinity. There is a bound b and an infinite set P of times with q(t) ≤ b. Restrict P to one parity occurring infinitely often, leaving an infinite complement. The sparse lab will move only on an infinite subset of P.

For each tape and each pair u < v in P, record a finite table.

1. Record the state before u assuming no previous sparse-lab turn.
2. For every possible state at u, record the message there, including both quotes and the lab's write.
3. For each such state record the state at v after a sparse-lab turn at u and only other-lab turns until v.

The table has finitely many colors even if the machine uses huge amounts of state between u and v. Out-of-range entries for hypothetical states can be clipped. All actual states at the chosen endpoints fit. This is why restricting memory only at a recurring set of times suffices.

Thin.ramsey thins any infinite pool to an infinite subset on which all pairs have one table color for a given tape. It constructs successively smaller pools with constant row colors and keeps an infinite subsequence sharing the same row color. Thin.twins repeats this across tapes on nested pools. Two tapes have equal colors. The later pool works for both.

Give the sparse lab precisely that pool of turns. It is a fair binary order. The first table field fixes matching initial states. The third propagates equality across gaps. The second makes all observations equal. This argument already includes the lab's own writes, so unlimited recall cannot distinguish the two histories. The two-call query forces commutation with a tally. The singleton forces equality without it. Conversely commuting calls can be sorted by their counts, and equal maps need only the length.

## The checked construction and its cost

Initialize a counter at zero. Before t it holds x. On a designated turn with x > 0, send write x−1. Send the default bit at zero. After the turn increment only for the designated mover. If the candidate value would reach or exceed q(t+1), reset to zero even on an off-turn. The receiver reproduces all addresses using the schedule and known budget. Controller.past verifies x ≤ t.

If index n were never sent, x could never pass n+1. Once q stays above n+2, no further reset is possible under that hypothesis. Infinitely many designated turns then force x past n+1, a contradiction. Every finite interval therefore has a finite deadline by taking the maximum of finitely many delivery times. As a useful bound, after that capacity threshold another n+2 designated visits suffice if n was still missing.

To deliver repeatedly, use the published audit cursor position pos(x) in place of x when reading the log. Position zero denotes a blank. For every n, pos(x) = n+1 at arbitrarily large x of the form 2^k−n−3. The counter visits each positive x on the designated lab’s turn and x ≤ t, so these deliveries occur arbitrarily late. The schedule and the known rule identify which bit the report contains. Controller.repeated checks the construction, including that it outputs the bit itself. Controller.recurring_iff allows even a general decoder of the full current message for necessity. The two tapes in the lower bound disagree on an old bit despite identical messages forever.

Lean states the result for one designated receiver. To serve both with **one total** state allowance q(t), use two counters each with capacity floor(√q(t)). Their pair has at most q(t) states at time t. Use the current time's radix to encode the pair and the next time's radix after updating both. Send only the current mover's extra bit. Both capacities still diverge. For necessity, project any successful joint reporter to the designated receiver, leaving all updates intact. This extension is a written argument.

## How much schedule advice is needed?

Controller.menu starts with any fixed countable list of reporters. Each can have its own finite state bound and finite alphabet. The selector can know the entire schedule and choose a list member before the writes. One fair schedule defeats them all for noncommuting pairs. The indistinguishable tapes may differ by reporter.

The diagonal argument reserves one more turn at each stage. For the next reporter include in its color every table on the reserved prefix and every transition from that prefix into the remaining pool. These are finite additions. Thin the future pool and repeat. The reserved turns form a common infinite order. The prefix clauses are essential because even the early reports can depend on the whole tape in this lower bound. Controller.shared also handles a common infinite pool of bounded times with a different bound per reporter.

If one may choose an arbitrary rule for each order s, the function t ↦ number of previous turns for this mover is available as part of the rule. Use that value as x above, without resets. Controller.free_order and Controller.fit_one check this with a single state. The function needs only past turns, although its full specification can encode an infinite schedule. A finite program with an external turn-history input is outside the countable-menu theorem. The menu indexes functions **without** that input.

## Computable orders (written proof)

The common defeating order for the list of all computable finite-state reporters cannot be computable. Every computable order has a dedicated computable one-state rule as just shown. Nevertheless, for **each fixed computable, globally bounded reporter** a computable fair defeating order exists. Here the reporter is total on the computable tapes and finite inputs used below. This is a nonuniform existence proof.

Choose more tapes than the number of possible single-tape tables. Clamp every one-step transition to the finite state set on out-of-range outputs, including on unreachable inputs. This preserves all actual runs. Form the product of the machines on this finite tape list. Let T(u,v) be its deterministic transition from u to v with only other-lab turns on [u,v). These computable maps compose across adjacent intervals.

1. Choose the smallest rank r of such a map occurring on nonempty intervals arbitrarily late. Beyond a fixed cutoff no interval has smaller rank. Find pairwise separated rank-r blocks by search, leaving gaps of at least one turn. Use their starting times as cuts. Every interval from one cut to a later cut has rank r because it contains the first full block and is past the cutoff.
2. Keep an infinite computable subsequence of cuts with the same composite from the first cut and the same kernel equivalence relation on inputs for the map to the next original cut. These choices are from finite sets. Fix a recurrent color and search for its occurrences. The kernel to any later cut is the same because postcomposition cannot decrease rank below r. The common composite has image S of size r. Every retained cut-to-cut map fixes S pointwise by composition. Each kernel class thus contains exactly one point of S and the map must send the entire class there. All retained cut-to-cut maps coincide.
3. Thin again to fix the vector of initial states, output tables, and the product return map with one designated turn from each retained cut to its next retained cut. Keep every second cut of this last subsequence. Between any two surviving cuts the return map is now the fixed one-turn return followed by the common other-lab map. Hence the single-tape tables are constant on all these pairs for each tape.
4. Two tapes have matching tables by the original count. Assign exactly the surviving turns to the sparse lab. Its schedule is decidable by searching the increasing sequence until reaching or passing the queried time. The witness argument above applies.

The rank, cutoff and finitely many recurrent colors can be hardcoded existentially. The argument gives no uniform procedure for extracting them. The product construction also works for a fixed finite family by taking enough tapes for each reporter.

## Randomness (written proof)

Fix a fair order independently of an external public random stream. At time t use a fresh block of t independent fair bits. If its first 1 is at zero-based position n, transmit write n. Otherwise send a default. No future write is read. The receiver observes the same random block. After t > n the probability of selecting n is 2^(−n−1) at each visit. The probability of missing it in L such visits is (1−2^(−n−1))^L. It tends to zero. A countable union over positions and both labs gives delivery of every write almost surely, simultaneously for all write streams on this fixed order.

This is a one-state reporter with an extra public randomness resource. The expected wait for a particular n after it becomes eligible is 2^(n+1) visits. There is no uniform time bound. The order must be fixed independently of the random stream. Fix the stream first and the deterministic obstruction returns. A countable distribution over deterministic bounded-state reporters cannot give that same almost-sure guarantee for every fixed order. On the common bad order take any positive-mass member and its two conflicting tapes. The conflicting event then has positive probability. No conclusion about arbitrary private-coin protocols or ordinary finite-horizon error rates follows.
