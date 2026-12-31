# What a finite delivery deadline costs

31 December 2026 · Two Laws research · [Main at 352ae24](https://github.com/HalvorLande/two-laws-program/blob/352ae242e24dc0f96e9fa1dede6f9f32e63cc4c0/proofs/agda/Wall1/LawZeroReplay.md) already incorporates the earlier sight and reporter results.

**For a completed batch, one extra visit can save a bit of reporter memory. For a continuous stream, one extra tick can halve the extra bandwidth.** In the second case exactly the same algebraic condition also identifies which reversible calls need the smallest long-term interval record. The result is conditional on the information contract.

## 1. Local visits after a batch is complete

Give the sender repeated indexed access to the log, a free clock and b bits of state. Its only information about earlier turns comes through this state. One lab with perfect recall receives both literal quotations, its own write and w extra bits on each visit. The same deterministic policy must work for every fair order. The prefix length N is public. The receiver must learn the first N writes, which are complete at time N. Count D visits from time N inclusive. No free receiver feedback, running tallies or external visit count.

For b,w ≥ 1 let Q=2^b. The exact answer for recovering the whole prefix is

    N ≤ wQ + b − 1
    D ≥ ceil(N/w) + 1{N > wQ and N is divisible by w}.

If b=0 one state carries at most w bits, sent on the first visit. For N=0 no visit is needed. The size of a state register and the number of states are different units.

| One extra bit per visit | Earliest deadline | Minimum reporter bits then | Minimum bits with one more visit |
|---|---:|---:|---:|
| 10 sealed bits | 10 visits | 4 | 3 |
| 1,033 sealed bits | 1,033 visits | 11 | 10 |
| 1,034 sealed bits | 1,034 visits | 11 | 11 |

The gain comes from choosing **which state to revisit** using the sealed data. Ten bits of reporter memory can address 1,024 states. Their labels carry 1,024 bits, and the return transition permits nine more independent bits at a sufficient deadline. If only the labels may depend on the writes, a pure turn counter is limited to w·min(Q,D) bits. Giving the reporter the lab's own count for free, as allowed at the Law 0 level, changes this resource model again.

### Why this is exact

[Deadline.lean](Deadline.lean) proves the reduction. Choose a schedule on which the first visit is late, all future writes after the prefix are zero, and the published audit points just beyond the prefix on every visit. Color each pair of eligible times by all prefixes' first states, current output tables and state transitions to the next visit with only off-turn updates in between. The palette is finite. The earlier Lean Ramsey lemma extracts an infinite common subset with constant tables. Its complement is infinite too. Even with an external clock the observed outputs there come from a finite machine repeatedly applying one transition. This lower bound allows future write access. Conversely any such family of machines can be implemented by reading only completed writes, starting from a single physical state zero, holding still between visits.

The formal statement allows any pairwise compatibility condition R on prefixes. In the code parameter q means **q+1 available states**. Deadline.exact checks both directions of the reduction. Deadline.loop_criterion checks exactly which finite strings a machine can emit. After Q symbols the remainder must copy a segment starting earlier, allowing overlap. Deadline.rigid_limit bounds any data-independent state path. The [finite counting proof](../period_capacity/PROOF.md) turns this criterion into the displayed formula. It is a written argument with [independent enumeration](../period_capacity/results.json).

## 2. Every interval in a continuous stream

Under arbitrary fairness a lab may wait past any fixed global deadline. A constant number of local visits after each interval is also insufficient for a sustained stream with arbitrary gaps. Before the first visit one can hide arbitrarily many independent AB versus BA blocks. No fixed number of finite reports can distinguish them all. The sealed-prefix deadline above depends on its length.

Now give both labs a visit in every G ticks. Ask for any interval's transformation by e+D, where e is its final write index. Supply only that interval's B count. At the fastest possible deadline D=G−2 every noncommuting reversible pair requires G−2 extra bits per visit on top of the two dedicated quotes. A stateless sender can meet that price from the log. [The three-probe proof](../global_deadlines/GLOBAL.md) explains why even unlimited sender memory cannot beat it. Its cancellation step is [checked in Lean](../global_deadlines/Probes.lean).

**At G=4 there is a complete classification.** For noncommuting permutations A,B, one extra bit suffices at any fixed D≥3 precisely when A²B=BA² and AB²=B²A. Otherwise two extras are necessary. At D=2 all need two extras. If the quotation fields can be jointly coded, three total bits suffice and are necessary at either deadline. See [FOUR.md](FOUR.md) for the general proof and controls.

The same two identities characterize the noncommuting reversible pairs with minimum archive rate. They let us swap two calls two places apart without changing the result. In both problems the receiver can therefore keep the generator types at even positions and use the tally to recover the counts at odd positions. For an N-call word, a receipt of exactly floor(N/2) bits suffices to answer any later interval query given that interval’s symbol counts. All other noncommuting reversible pairs need asymptotically at least log₂(3)/3 bits per call. This result also covers inverse calls given their separate counts. See [the archive proof](../deadline_replay/PROOF.md).

## 3. Does this change the routing winner?

[ROUTING.md](ROUTING.md) gives two controlled comparisons at 1,228 sites. Both change the service relative to the published one. Each holds everything except the deadline fixed within the comparison.

* With the published receipt price plus a live eligibility requirement, 258 holders and c=21, two ticks select commuting calls with diameter 25. Three select central noncommuting calls with diameter 18. The switch disappears when quotation fields are reusable.
* With a 21-call sealed word and separate paid controller and receipt registers, 39 holders and c=21, ten visits select commuting calls with diameter 25. Eleven select noncentral calls with diameter 13. This switch occurs only for 38 through 40 holders and disappears for a data-independent turn counter.

Neither comparison prices every physical record. Choosing a right to replay, a paid information boundary, and a deadline is extra structure. The unconditional conclusion for the original laws is unchanged. No claim of publication priority, Agda integration or physical necessity is made.

## Verification

Run `sh verify_all.sh` here with Python 3 and Lean 4.28. Set LEAN to the executable as needed. The script uses sibling project directories and turn_orders/TurnOrders.lean, falling back to the earlier research commit in the checkout at TWO_LAWS (default ~/two-laws-program). It rebuilds both Lean checks without Mathlib and compares six exact outputs including the full 1,228-site parity-offset census. The Lean statements are narrower than the full written results. The initial reduction build required changes to eliminator types, rewriting and a tactic name. The controls are exploratory finite enumerations. The companion notes document an earlier failed latency guess and a commutator orientation check that was corrected.
