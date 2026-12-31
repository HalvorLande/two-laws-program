# Two deadline changes that select different routes

These comparisons are conditional extensions of the [existing routing score](https://github.com/HalvorLande/two-laws-program/blob/352ae242e24dc0f96e9fa1dede6f9f32e63cc4c0/verification/paper2_geometry_origin/order_replay.md#4-the-same-law-2-comparison-selects-three-different-regimes). The published result stands under its own contract. Each comparison holds the service, price and other resources fixed while varying the deadline. The two comparisons use different services. Parameter choices are exploratory and the ranges below show their sensitivity.

## Common setup

On a 1,228-site ring start with S(x)=x+1 and allow any permutation F, with both inverses included. Diameter starts at 614. Gain is 614 minus the new diameter, and one added call costs c=21 bits per site. An extra reserved bit per holder has relative price λ=h/(21·1,228) for h holders. The single-call score is gain/(1+λ times bits). Keep the published threshold of 32 in these units. Bundles score at most 613/2. The best commuting gain is 589, with diameter 25.

Each holder is provisioned with an independent interface, a two-lab problem per holder. The clock here measures delivery opportunities. Routing hops measure the benefit after a call is installed. No shared four-tick rotation through hundreds of stations is assumed. Neither model infers the number of holders from the laws.

## A. A live requirement alongside the original receipt price

Retain the original whole-batch, arbitrary-length late replay register charged by the derived subgroup size. Add a **separate eligibility test**. While a stream is live, a holder with full recall must be able to identify the effect of any interval on any input by D ticks after its final write. Give that question its own counts of S, S⁻¹, F and F⁻¹. Turn gaps are at most four. On each visit show two dedicated signed symbols, the tip and original audit, plus one bit. A holder also knows its own write. The live log, channel and working recall are supplied resources, outside the receipt price. Erase temporary records at sealing. The one late receipt is issued independently of this live test. Post-seal interval queries are outside this service.

At D=2 the forward binary sublanguage already rules out every noncommuting candidate by [the three probes](../global_deadlines/GLOBAL.md). Counts suffice for commuting pairs. At D=3 the published best central candidate F(x)=615x+324 modulo 1,228 qualifies. Both S² and F² commute with the opposite generator. Send the type of the even-indexed write among t−3,t−2. At time e+3 all even types through e are known. Counts give the other parity's totals. Replacing an inverse by its forward call times an inverse square adds only a central correction determined by the negative counts. The [parity proof](../deadline_replay/PROOF.md) then gives the exact action. Both criteria use the same interval information.

At h=258 the unfiltered published bounds are as follows.

| Class | Diameter | Charged receipt bits | Score | Eligible at D=2 | Eligible at D=3 |
|---|---:|---:|---:|---|---|
| Best commuting | 25 | 0 | 589.000 | Yes | Yes |
| Best central order two | 18 | 1 | 590.096 | No | Yes |
| Derived order 12 | ≥13 | 4 | ≤577.875 | No | Irrelevant to the maximum |
| Remaining noncommuting | ≥6 | ≥9 | ≤557.777 | No | Irrelevant to the maximum |

**One tick changes the winning diameter from 25 to 18.** The same strict comparison holds throughout the published central range 5/1783 < λ < 7/589, equivalent here to 73 through 306 holders. With every station paying for a receipt the commuting winner remains at both deadlines.

**Control for channel accounting.** With the same five physical bits on a visit, allow joint coding of the two signed quotations and the extra bit. Send the three preceding generator types and the two signs of the current quotations. At every visit the types of both quotes are then known, by recall for an older audit. Blank positions are public. All types through e−1 are known by e+2, so the histogram can fill the single missing type. The central candidate now qualifies even at D=2 and wins both comparisons. In the forward-only model the analogous construction uses three bits in total. The result depends on dedicated fields.

## B. Charging reporter memory for a completed batch

Replace the original receipt service with a 21-call signed word. Each holder must be ready for **any one later interval** after D visits following completion. The question supplies its four counts. Before knowing the question, the holder must store a sufficient fixed-width receipt. There is one dedicated binary payload bit per visit beyond literal signed quotes. Orders are arbitrary fair orders. No free turn-history input reaches the reporter.

Charge the sum of two separate fixed-width registers per holder, one for the reporter's state and one for the receipt. They cannot share storage. The log remains readable at the sender during transmission, then is unavailable to the holder. The codebook, logic, clock, receiver visit timing and access to the existing log are supplied. This is a reserved register price. It excludes the cost of keeping the log alive and any cost per unit of delay. At the receiver ten register bits suffice even during delivery, given visit timing. Store ten symbols, then if there is an eleventh, use the joint lookup to overwrite the register with the ten-bit answer. This model is deliberately narrower than pricing all storage in a physical implementation.

All noncommuting pairs require at least 1,024 distinguishable reports by the ten independently swapped AB or BA blocks. If either square fails to commute with the other call, seven three-way choices force at least 3⁷ = 2,187 reports. This exceeds even 2¹¹. These lower bounds use only the binary forward subset, so [Deadline.lean](Deadline.lean) applies. The receiver may see arbitrary free quotations but one common sparse order makes all of them identical. The remaining noncommuting pairs need exactly ten bits of receipt by the signed parity argument. The [complete search in this family](../deadline_replay/ROUTING.md) gives diameter 13, achieved for example by F(x)=x+87 at even x and x+61 at odd x. These winners are noncentral.

A three-bit reporter has eight states. Exact enumeration gives 938 available strings by ten visits, and 1,362 by eleven. A two-bit reporter has only 48 at eleven. Four bits suffice by visit ten using a simple counter. Thus the reporter minimum falls from four bits to three. The receipt stays at ten.

| Deadline | Combined reserved bits | Best noncommuting score at h=39 | Commuting score | Winning diameter |
|---|---:|---:|---:|---:|
| 10 visits | 14 | 588.539 | 589 | 25 |
| 11 visits | 13 | 589.412 | 589 | 13 |

**The switch occurs exactly for 38, 39 and 40 holders** at this price. This is a narrow window. For fewer positive holders the same noncentral family wins both, and for more holders commuting wins both. The exclusion of other families uses the deadline. The ranking need not persist for longer deadlines.

**Control for a pure visit counter.** When the state path cannot depend on the log, three bits of reporter memory give at most eight independently labelled binary states. This fails at both deadlines. Four bits suffice at either, so the switch disappears. Likewise, making the laboratory's visit count a free reporter input removes the reason for this price difference.

## Reproduction

[Switch calculations](switches.py) verify the signed examples from both parity origins, margins, all holder counts for B, the explicit eight-state code for 1,024 payloads and a finite four-tick obstruction with 16 hidden bits but only 12 extra signals. For that witness continue the visits at 169 with the next one at 173. The three probes are 160, 164 and 169. The algebra and causal argument in GLOBAL.md explain why matches through 169 already force a contradiction. The companion routing script searches the full square-commuting family. The general bounds for the published tariff are taken from the project. These comparisons are written deductions and exact finite checks, without a claim of machine-checked end-to-end selection.
