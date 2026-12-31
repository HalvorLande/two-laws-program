# One tick changes the bandwidth price of replay

31 December 2026. The contract builds on [the published growing log](https://github.com/HalvorLande/two-laws-program/blob/352ae242e24dc0f96e9fa1dede6f9f32e63cc4c0/proofs/agda/Wall1/LawZeroReplay.md) and [the earlier sight model](../replay_followup/CAPACITY.md). The deadline, retained information and channel accounting below are additional premises.

## Contract

Write positions start at zero. Each block of G consecutive times contains both labs, including at startup, with G ≥ 2 known. A lab gets a message on its own turn, knows its own write then, remembers every observation and knows the schedule. The two mandatory quotations are the preceding bit and the published audit bit (false for blanks). The audit at time t points to i precisely when i < t and t+i+3 is a power of two. No off-turn information arrives.

All binary writes are possible. One deterministic reporting protocol must work for all intervals. It has access to all earlier writes, a free clock and arbitrary memory. We even allow advance knowledge of turns. It must be causal in **writes** and independent of the query. A query may be assessed through time e+D inclusive for a nonempty interval ending at write e. The observer does not need a turn to perform the calculation. Each query is tested separately with its own interval's B count. There is no accumulation of answers or counts. We require a unique composite map for all compatible histories, on every starting input. Products of letters below run in chronological order. A and B stand for 0 and 1.

Two channel models matter.

* **Dedicated** as in Controller.message. Both quotations appear literally and there are b additional bits per visit. The encoder may use arbitrary coding in those b bits.
* **Joint** as in the earlier active-alphabet question. A single signal must let the mover recover both quotations immediately, including by recall. An already known quotation need not take a physical slot. This distinction changes prices.

All reported minima concern a sustained guarantee over an unlimited stream, including arbitrarily late intervals. A finite isolated backlog is a different problem. The prices below measure communication. They do not price the sender's log, observer's archive or computation.

## The first opportunity to reply

Under arbitrary fairness, no finite global deadline covers even one adjacent swap for a noncommuting pair. Leave the recipient without a visit until after the deadline, vary 01 versus 10 and keep everything earlier fixed. With a gap bound, raw delivery requires D ≥ G−1 by hiding a write immediately after a visit. A noncommuting pair with tally requires D ≥ G−2 by hiding the first two writes after a visit. The pair argument applies for G ≥ 3. For G = 2 the latter bound is just nonnegativity. Commuting pairs replay immediately from the count and length.

For raw delivery, at each time t transmit the previous G−1 writes, with fixed padding. Together with own writes this covers every position i by i+G−1. The stored history also recovers the audit quotation now. This uses G−1 joint bits. In the dedicated model use the tip and h = G−2 extra bits for positions t−G+1 through t−2, leaving the audit untouched. With a batch tally, at time e+G−2 every earlier position is known, so subtraction supplies the last bit if needed. Thus one tick is saved. All these senders are stateless with the free clock and indexed log.

## An interval with no useful global audits

Give one lab visits at T, T+G, …, T+LG, where T is a large power of two and L can be arbitrarily large. Extend with legal visits before and after. For T ≤ t ≤ 2T−2 the audit is blank or points to 2T−3−t < T. This follows directly from the cursor rule. Choose T large enough to include any fixed deadline tail or extra probes. Earlier messages cannot encode future writes.

Fix the recipient's writes throughout. For dedicated channels also fix every tip. This leaves h freely variable writes per gap, offsets 1 through G−2 after a visit. All mandatory fields now agree. For joint channels vary the tips too, leaving G−1 free writes per gap. Let H be the appropriate free count and m the size of the charged alphabet, 2^b for dedicated extras. By any fixed deadline there are at most L+C charged signals from the first variation, where C is independent of L. Raw recovery requires

    2^(LH) ≤ m^(L+C).

Taking arbitrarily large L gives m ≥ 2^H. A larger constant deadline cannot reduce this sustained price. An extra fixed number of local visits after each final event also adds only a constant tail on this schedule.

## Three probes at the shortest tally deadline

**Theorem.** Every fixed pair of noncommuting surjective maps at D = G−2 requires m ≥ 2^H. This includes every noncommuting permutation pair. The suffix construction meets the bound. For G = 2 the dedicated bound is trivial. The joint bound is one bit because the other lab can write an arbitrary first bit before the recipient's first visit and the tip must be quoted.

For G ≥ 3 let t = T+LG. End the train with visits at

    t, t+G, t+2G, t+2G+1, t+3G+1.

Each of the three probes u = t, t+G, t+2G+1 is followed by a gap of G to the next visit. The consecutive visits used to shift phase are legal because G ≥ 3. Fix writes from t onwards to A, including all probe writes.

Suppose two of the varying histories have matching transcripts through the last probe. Let i < t be the last differing position, A versus B. The common word from i+1 through t inclusive is W. For each probe separately keep the histories through u unchanged and put B versus A at u+1. The transcripts still agree through u by causality, even if current own writes are inputs. No visit arrives by the deadline u+1+(G−2) = u+G−1. Query [i,u+1] with equal counts. The maps of the words

    A W A^j B     and     B W A^j A

must agree for j = 0, G and 2G+1.

In ordinary function notation, B ∘ A^j ∘ W ∘ A = A^(j+1) ∘ W ∘ B. The j=0 identity changes the right side to A^j ∘ B ∘ W ∘ A. Cancel the onto map W ∘ A. Thus B commutes with A^G and A^(2G+1). It also commutes with A^(2G), so cancelling this onto power gives commutation with A, a contradiction. [Probes.lean](Probes.lean) checks this implication and timing arithmetic. The surrounding scheduling and counting arguments are written proofs.

The transcripts through the third probe must therefore distinguish all 2^(LH) histories, although the original service asked only for replay. Three extra visits after t suffice for the argument. Hence m ≥ 2^H. This conclusion does not require actual raw recovery by the earlier deadline.

## At least one more tick, dedicated fields

All widths in this section count whole extra bits per visit. For G ≥ 2 and D ≥ G−1 the minimum across noncommuting pairs is floor(h/2), and across noncommuting reversible pairs it is ceil(h/2). The maximum even over finite permutation pairs is h. These are extrema over pairs, not a classification of all individual pairs.

### The lower end

Disjoint adjacent pairs in every hidden run can independently take 01 or 10. Any difference is picked out by one equal-count two-letter interval. The train thus forces at least floor(h/2) bits per visit, for any noncommuting pair, at any finite delay.

This is attained even at D=G−2 by a finite irreversible example. Calls append a bit to a binary prefix of length at most two, falling into a common absorbing state on the third write. Any length at least three has constant effect on every input. For a two-letter query the count and either letter suffice. Send offsets 3,5,7,… ≤ G−1 backwards from each visit, in addition to the tip at offset 1. At most floor(h/2) extras are used. By the first visit at or after the penultimate write at least one letter is known. If that visit is the penultimate write itself, it is an own write. Otherwise one of the two consecutive offsets is odd, or the last letter is an own write. This finite pair does not obey the cancellation used above.

For reversible pairs with h odd the lower bound strengthens. In the following argument A^k and B commute precisely when the interval B A^k can be interchanged with A^k B.

* For h = 1, a zero-extra channel fails. Isolate two hidden writes at distance 3 or 4 in the stale-audit interval. Use visits separated by 3 for distance 3, or by 3 then 1 then 3 for distance 4. All intervening letters are A. At least one distance distinguishes a swap because commuting with A^3 and A^4 would give commutation with A.
* For odd h ≥ 3, if A² does not commute with B, the triple 100,010,001 gives three mutually conflicting possibilities, aided by cancellation of common letters. Pair the other h−3 letters as before. The per-gap count is 3 × 2^((h−3)/2), strictly greater than 2^floor(h/2).
* Otherwise A³ does not commute with B. Pair two consecutive runs. Leave the last hidden position of the first and the first hidden position of the second for one swap at distance three, with the intervening tip and own write both A. Pair up all remaining positions. This gives h independent choices of a binary swap across two gaps, forcing at least h/2 bits per visit, rounded up for fixed integer widths.

A pair of distinct noncommuting reflections attains ceil(h/2). Send all even absolute positions among the h extra slots of the suffix protocol. By D=G−1 all even positions in the query are available. The tally supplies the number of B letters at odd positions. For two involutions any two letters at distance two can be exchanged without changing the map, since both possible middle letters permit cancellation of equal squares. Thus within each parity one may sort arbitrarily. The two B counts determine the result. The same reasoning works when both squares commute with the other map. The fastest-deadline theorem shows why the last tick can matter even with the tally.

### The upper end

For every fixed G there exists a finite reversible pair requiring full width at **every** finite delay. Choose K large. On a KG-bit register A cyclically rotates one place and B does the same then toggles the newly arrived bit. These are permutations. Starting at zero a KG-letter word records the word exactly up to a known coordinate convention. Split the train into groups of K gaps. In each group vary the HK free bits at fixed weight floor(HK/2), keeping all others fixed. The length-KG interval of the group distinguishes every different word at the same tally. Thus the charged alphabet must satisfy

    m^K ≥ binom(HK, floor(HK/2)) ≥ 2^(HK)/(HK+1).

For H positive choose K sufficiently large that the last expression exceeds (2^H−1)^K. This gives the full alphabet bound even for non-power-of-two m. The construction works also for joint codes and the interval starts at an offset one after the preceding visit. The last letter is the visit ending the group. The case H=0 needs no lower bound. K depends only on G and H, not on the deadline. Distinct commuting calls are excluded for H positive by choosing KG ≥ 2.

## A finer distinction at G = 4

With two dedicated quotations and one extra bit the fastest deadline D=2 excludes all noncommuting permutations. At D≥3 the involution construction works. But for a central commutator of finite order p > 2, two extras are necessary at **any** finite deadline.

For equal-count words in a group with central commutator of order p, each adjacent unequal swap contributes the same commutator or its inverse. Sorting shows that the difference of inversion counts modulo p decides whether the maps agree. Equivalently use the signed sum of differing B positions modulo p, because total counts agree. An opposite pair of discrepancies with no discrepancy strictly between them therefore conflicts if their positions differ modulo p. More generally if a pair of opposite discrepancies encloses a string with equal totals, both the outer and inner queries can agree only if its endpoints match modulo p.

Each hidden run has two positions and successive runs start four apart. Across three runs start with all eight choices of 01 or 10 independently. Add 00,11,00 in the three runs. Against each of the eight words the discrepancies have signs −,+,−. To avoid a conflict the three positions would have to share a residue. For p≥3 with p≠4 the three sets {0,1}, {4,5}, {8,9} have no common residue modulo p (already the first two exclude p>5). Thus nine options can be repeated independently every three visits, beating the eight possible one-bit transcripts in the sustained limit.

For p=4, take two trains of eight full gaps with one gap of two between them. Each train uses two fixed hidden residues and the residue sets are disjoint. The two trains together span 17 visits after their start. In one train the eight mixed pairs give 256 mutually conflicting choices of total weight eight. There are also 186 mutually conflicting choices of weight seven. To construct them, partition the eight-dimensional Boolean cube into symmetric monotone chains. Starting with the empty vector, extend each chain v₀,…,vₖ to (v₀,0),…,(vₖ,0),(vₖ,1) and the remaining (v₀,1),…,(vₖ₋₁,1) if nonempty. This preserves symmetry, and each chain meets the middle layer exactly once. There are 256−70 edges. For each edge encode its fixed coordinates by 01 or 10 and the changing one by 00. Two edges disagree at a fixed coordinate or share a vertex. In the latter case one is incoming and the other outgoing, so the two missing letters occupy opposite residues. Either case gives a conflicting interval. Complementing just the hidden letters gives 186 choices at weight nine as well.

Combine weights (8,8), (7,9), (9,7). Within each category a differing train gives a conflict. Across categories the cumulative discrepancy path has nonzero height between trains and returns to zero. Take its last departure from zero before the boundary and first return after. Their opposite discrepancies enclose equal totals and use disjoint residues. Hence at least one of the two tested intervals conflicts. There are 256²+2×186² = 134,728 possibilities versus only 131,072 one-bit signals over 17 visits. Repetition removes any fixed tail allowance.

## Limits

The joint-code shortest deadline and worst-pair bounds use the full active alphabet, irrespective of quotation reuse. The smaller-width examples at longer delay concern **dedicated** extras. No comprehensive classification of the joint-code intermediate rates is asserted. Queries are contiguous forward words in two maps with their own counts. These results do not price a single sealed batch on signed generators. An external turn counter, arbitrary sender memory and a free observer archive do not defeat the lower bounds under this causal contract. Conversely, the displayed suffix and parity senders need no retained turn state. A deadline can therefore force an exact bandwidth price without imposing any positive turn-memory cost.
