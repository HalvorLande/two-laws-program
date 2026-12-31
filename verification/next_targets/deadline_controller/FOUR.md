# The four-tick case for every reversible pair

Use the [global contract](../global_deadlines/GLOBAL.md), binary writes, causal reports, no accumulated tallies, a visit to each lab in every four ticks, and the inclusive deadline e+D for an interval ending at write e. The code must work at every time and for every legal schedule. A,B are permutations, or elements of a faithfully acting group. All prices here count **whole bits per visit**.

| Noncommuting pair | D < 2 | D = 2 | Any fixed D ≥ 3 |
|---|---|---|---|
| A²B=BA² and AB²=B²A | Impossible | 2 extra bits | 1 extra bit |
| At least one identity fails | Impossible | 2 extra bits | 2 extra bits |
| Either row with joint encoding instead | Impossible | 3 total bits | 3 total bits |

In the first two rows the previous-write and audit quotations have their own dedicated fields. In the last row the receiver may reconstruct those quotations using its recall. The cost drop applies to the first model. A pair that commutes needs no additional report for replay with an interval tally. Its compulsory quotations are a separate duty.

The scheduling bounds, the D=2 three-probe obstruction and the two-extra-bit upper bound are in [GLOBAL.md](../global_deadlines/GLOBAL.md). At D≥3 one extra bit suffices under both identities. Send the even-indexed write among t−3,t−2, keeping the tip t−1 and the global audit. By e+3 every even position through e is known, using own acts too. A tally determines the number of B writes on the other parity. Swapping letters two positions apart preserves the effect by the identities, so both parity counts suffice. The two hidden writes in each four-tick gap can take AB or BA independently, ruling out zero extras for every noncommuting pair.

## Why one extra bit fails for every other reversible pair

Use the long stretches from [GLOBAL.md](../global_deadlines/GLOBAL.md) where the global cursor looks strictly before the varying history. Schedule visits every four ticks except where specified. Both hidden positions in each gap can vary. All other positions, including every tip and own write, are A. No earlier signal can use future writes. If a block of g gaps has more than 2^g possible settings pairwise distinguished by some internal equal-count interval, repeat the block L times. A differing block supplies the conflicting query. One extra bit supplies at most 2^(gL+O(D+1)) transcripts, a contradiction for large L. The proof allows arbitrary coding.

Use chronological products, put T=A⁻¹B so B=A T, and write T_i=A^i T A^(−i). Let r be the positive period of T under conjugation by A, or infinity, and s the analogous period under B. The periods exceed one. Each divides two exactly when the corresponding square commutes with the opposite letter. If precisely one equals two, orient the letters so r=2 and s>2. Otherwise both exceed two. Swapping names replaces T by its inverse, preserving the test.

**Three gaps.** Measured from the first hidden position, the three pairs occupy {0,1}, {4,5}, {8,9}. Use the eight words with AB or BA in every pair and the ninth word AA, BB, AA. Two of the eight already conflict on a differing pair. Against the ninth, the three discrepancies have alternating signs. Between two successive discrepancies the common interior word W gives an equal-count test A W B versus B W A. Equality requires T to commute with W A by cancellation.

If the middle discrepancy is at 4, the left test has distance 3 or 4 with only A inside. If at 5, the right test has that property. Therefore r divides 3 or 4. On the other side the distance d is 4 or 5 and the intervening B is next to the middle discrepancy. Here W A is A T A^(d−1) or A^(d−1) T A.

* If r=3, d=4 would force T to commute with A. At d=5 remove the commuting A³ factor. Commuting with A T A is equivalent to commuting with B²=A T A T. This contradicts s>2.
* If r=2 or 4, d=5 would again force commutation with A. At d=4 the condition reduces to commutation of T with T₁ or T₋₁, equivalent by conjugation. For r=2 this would make conjugation by B=A T swap T and T₁ just as A does, forcing s=2.

Thus the nine words suffice unless r=4 and neighboring T_i commute.

**The order-four exception.** In one train of eight gaps, only two adjacent residue classes can carry B. For a word with one-based positions its product is the ordered product of T_i at B positions followed by A to the word length. This follows by expanding B=A T. For any substring one may use the same absolute indices by conjugating both compared products by the same power of A. Within a train all these factors commute. The four residues give distinct T_i. Two opposite discrepancies with no intervening discrepancy inside the train therefore conflict if they have different residues.

Use the two eight-gap trains separated by one gap of two from [GLOBAL.md](../global_deadlines/GLOBAL.md). The two sets of hidden residues are disjoint. There are 256 conflicting choices of weight eight in either train and 186 each of weights seven and nine. For weight seven take the edges of a symmetric chain partition of the eight-dimensional Boolean cube. Encode fixed coordinates by AB or BA and the changing coordinate by AA. Two edges either disagree on a fixed coordinate or share a vertex. In the latter case one edge enters the vertex and the other leaves, so the two missing B symbols occupy opposite residues. Complement the hidden bits for weight nine. The count is 256 minus the 70 chains.

Use weight pairs (8,8), (7,9), (9,7). Across categories take the last departure from zero of the cumulative B-count difference before the train boundary and the first return afterwards. Their interior has equal totals. If its actions differ we already have a conflict. Otherwise its common conjugate product P factors as U V from one of the two words, with factors from the first and second trains respectively. For endpoint positions i,j the full interval could agree only if T_i P=P T_j. But U commutes with T_i and V commutes with T_j. Cancellation would give T_i=T_j, impossible across trains. We never need U to commute with V.

This gives 256²+2·186² = 134,728 options in 17 gaps versus 131,072 transcripts. Repeating the block proves the claim for any fixed delay.

## Reusing the two quotation fields

Three total binary bits suffice. Send the last three writes on each visit. Together with own writes the observer can immediately quote the tip and any older audited write, and knows every write through e−1 by e+2. The tally supplies e.

Even two jointly coded bits fail for every noncommuting pair at any finite deadline. Take a large power of two L, and use receipt times divisible by four from L through 4L−4. Then use times congruent to three modulo four from 4L−1 through 8L−1. The single switch gap is three. Choose a legal prefix and continuation. Allow every non-visit bit to vary in each full gap in [L,2L]. Each tip is quoted at the next visit. A hidden position i congruent to 1 is audited on visit 4L−3−i, and a hidden position congruent to 2 on visit 8L−3−i. Thus by the end all three bits per original gap must be distinguished, even if replay itself would not require them.

In every full gap from 2L onward through 8L−1 also vary the tip and choose AB or BA in the two hidden positions. These give two independent bits per such gap, distinguished by quoting and equal-count replay. Fix the short gap and all own writes. A matching transcript must therefore identify three bits per original gap and two per later full gap. The final fixed deadline adds only a bounded number of further visits. With two bits per visit the deficit grows at least as L/4 minus a constant. This proves the whole-bit lower bound. It does not exclude all five- to seven-symbol joint alphabets.

## Verification

The extension is a written proof. [four.py](four.py) checks all 14,400 ordered pairs of permutations on five sites by direct products. There are 840 commuting pairs, 720 noncommuting pairs satisfying both identities, 12,600 cases settled by the nine options, and 240 requiring the exceptional test. A rotating four-bit register with a toggle realizes the exceptional case independently. All 3,985 equal-total cross-train controls for two small trains conflict there. The companion script checks the eight-gap counts. The cancellation used for the faster two-tick deadline is in [Probes.lean](../global_deadlines/Probes.lean).
