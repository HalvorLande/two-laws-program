# Why would a world of commitments need geometry?

[Read the standalone Paper 2 companion (PDF)](../../output/pdf/paper_2_geometry_origin.pdf). Pages 11 and 12 index the original 12 verification scripts and 11 Agda modules. The [typesetting source](companion/build_pdf.py) uses ReportLab 4 with Cambria, Calibri and Consolas. Run `python verification/paper2_geometry_origin/companion/build_pdf.py` from the repository root to rebuild the PDF.

**Follow-up on curvature.** [Transporting actual headings](soldered_holonomy.md) compares loop rotation and the cost of reconciling neighborhoods on triangular meshes and on a sphere. [From finite records to the Einstein form](../paper2_curvature/einstein.md) separates what the Two Laws imply from the additional assumptions about clocks, energy and calibration. These follow-up tests are separate from the companion PDF.

[Paper 0, §§4–5](../../papers/foundations_reality.tex) · [Paper 1 on binding uses](../../proofs/agda/Wall1/Origin.md) · [Paper 2, §§3–5](../../papers/paper_2_the_great_occlusion.tex) · [Proof modules](../../proofs/agda/RecordGeometry/README.md)

**The working hypothesis.** Geometry could describe which independent commitments can be brought to bear on a new act, and what it costs to bring them together. To test this we must distinguish the records that exist, the records an act uses, and the records that could have reached it. Those distinctions matter before one has a clock, a ruler or coordinates.

Two messages arrive at different offices. Each office checks both and signs its own answer. There is a combined file containing both messages. Was there necessarily a third office where the file first came together? No. The offices may have done the work independently. Much of this investigation turns on what it would cost to mistake the file for an occurrence.

## What the two laws supply

Law 1 requires a witness for promised operations, agreement under changes of presentation and discharge of the compatibility obligations at the interface. Law 2 makes a selected continuation part of history. It requires sufficient, prime, unbeaten proposals and a comparison grounded in current information. Neither law asserts that an admissible offer occurs, that independent actors exist, or that information has to propagate through space. Paper 0 §5.1 explicitly distinguishes checking compatibility, ranking a candidate and physical causal access.

Here is a countermodel with growth. Use any number of interchangeable logs initially empty. An act appends one bit to one log, enabling one fresh indexed read at unit burden. Both bit values qualify. Require positive gain at least equal to burden and compare by inclusion of newly enabled reads at no greater cost. Every single append is prime and unbeaten. A larger admissible batch has a sufficient first component. Old reads persist, all checks terminate, disjoint updates commute on the public logs, and relabelling the logs carries the entire experiment along. One can keep choosing forever. The actual trace may be retained separately. At the symmetric start, any relabelling-invariant neighborhood graph on the logs is empty or complete, since every unordered pair can be renamed to every other. At any fixed depth exact prefix readings divide possible streams into disjoint sets. Infinite binary streams with these cylinder observations are totally disconnected. No connected spatial continuum is required.

Symmetry of the initial state leaves room for a covariantly selected history to break it. This example establishes underdetermination. It does not forbid later differentiation.

## What the first investigation establishes

| Candidate for the underlying geometry | Test and result |
|---|---|
| All distinguishable continuation states | [Accounting control](accounting.md). Pooling two charges gives quadratic growth, while retaining one subtotal gives quartic growth with identical work. One realized run visits only a chain of prefixes. |
| All parts of a single archive that can be restored | [Interpolation obstruction](cuts.md). Merge by union gives an intermediate record for any two lower and two upper records. In a Minkowski patch with two or more spatial dimensions the corresponding event can be impossible, even with small comparison errors. |
| The actual commitments recovered from that archive | [Event reconstruction](cuts.md). Under fixed replay supports the indivisible cuts recover the event order. Minimum additive reconciliation effort gives an intrinsic metric. A local choice rule can produce independent consumers with no common intermediate event. |
| Exactly the input events each later act used | [Source-past obstruction](pasts.md). Once every source can be reused at the same access cost, an ordinary replay economy can create more patterns of use than flat spacetime has causal pasts. The distinction survives two cost rules. |
| What a receiver promises to answer | [Late access](standby.md). Exact independent answers after isolation cost one bit each, even if nobody asks. One available reply bit can remove the entire reserve for singleton requests. |
| Which stations can reach one another | [Selection of a line](locality.md). The same gain in online connectivity can incur different backup obligations. Requiring each signer to stand in for a partner selects paths. Valuing each new backup as a public gain admits dense graphs. |
| What a public read must survive | [Replay and one failed signer](public_replay.md). Source loss can be invisible. Relay loss can expose a new capability. Requiring direct local access makes a ring the cheapest way to guarantee every read through one loss. |
| What each party can do on its own | [Reciprocal commitments](local_right.md). A binding handle need not let its holder recover a value offline. A weaker ability to check relationships after one agreement is set aside already selects a ring under the one-loss requirement. |
| What remains valid when a signer is disputed | [Release and continuing rights](release.md). Commuting additions need not be locally reversible. One earlier audit still exercisable on the same entries can suffice for the ring minimum. |
| What an entry must enable before closure | [Pending commitments](pending.md). A gain can be immediate and continuing while the entry stays opaque. Having to honor two reads together changes which networks can finish connected. |
| Which deliveries must survive reordering | [From a ring to a lattice](routing.md). If a scheduler may swap each new call with a single old step, paying for lower worst-case latency gives square and cubic lattice neighborhoods in successive stages. |
| Which effects of ordering must survive | [Order receipts and holonomy](order_replay.md). Exact replay on a fresh input can favor either commuting calls or a one-bit return action, depending on the cost of preserving the extra record. |
| How gain and burden are compared | [One cost scale for Law 2](record_scale.md). Count answer bits guaranteed per bit of record kept, for questions that can be stated without the step itself. No step then closes a loop. Commuting calls win if every station is owed the right to replay past orders, and lose if only one has it, or none. |
| What counts as a commitment | [Definition of commitment](commitment.md). A kept answer with error e limits interference to 2√(e(1−e)). Commitment is relative to a group and its reach. The cost scale permits it at any mass and sets no rate. |

### Patterns of use can exceed the capacity of flat causal pasts

Start with independently variable binary ports. Permit a new reusable comparison of any two earlier answers by exclusive-or. Count every fresh question once. Prefer the lower burden of replay from inputs. There is no diagram of where any port sits.

With six inputs and work charged per gate, every maximal eligible run realizes all 63 nonempty subsets as source ancestries of installed ports, including the six original singletons. On nine inputs a different rule minimizing parallel replay depth realizes every subset on any marked six. The analytic proofs cover all tie resolutions under the specified rules.

No six source events in flat 3+1 spacetime have every possible subset as a complete causal past intersection. Two complementary groups of sources with intersecting convex hulls would have to be strictly separable by an affine function. The [proof](pasts.md) derives the contradiction by subtracting two squared-interval tests. No sampling distribution is needed.

A program may still run in a flat world. A physical site can ignore data that could have reached it. At fixed dimension, the difference between used and possible predecessors can approach the full number of input sources in this family. This quantifies the weakness of inferring an entire light cone from actual dependence alone.

### Potential access has a cost only relative to a promise

A late auditor can name one entry after the receiver has been cut off. If any of $k$ independent bits can be requested, the receiver needs $k$ bits ready. It cannot wait to see whether the auditor turns up. Allow a single further reply bit, and one requested entry costs no advance reserve. Two requested entries now require $k-1$ bits. [The proof and controls](standby.md) separate a reserved ability, an actual read and a continuing physical expense.

### Keeping the same service available can select a spatial order

Let any two stations sign a reciprocal forwarding agreement. Reward newly reachable ordered pairs. Require each station to keep an isolated copy of its partners' answers and to serve as a substitute for its partners' direct duties. Start with no links. A new signer joining a three-station line can open exactly the same six online reads by signing with an end or the middle. The end costs four extra bits and the middle six. The [general theorem](locality.md) shows that every maximal eligible construction ends in a line. Within $r$ handoffs at most $2r+1$ stations are accessible.

Appoint at most two substitutes per station instead, filling both positions when possible. All trees can now result. The policies have identical costs along every path. Only the burden of a possible third partner separates them. Change just the gain test to value the backup replies separately and even dense graphs can win. The two laws permit this form of locality without a prior metric. They leave open which obligations and which clients count, and whether relay depth represents physical distance.

### A single binding failure test can close the line

[The replay investigation](public_replay.md) distinguishes equality of public service from equality of installations. If the source leaves after preparation, a partner can still forward its bit. If a relay leaves, a reader may lose access. Scoring new guaranteed reads one at a time admits stars, rings and incomplete terminal histories. Requiring all the reads as a binding obligation gives a different result.

For $n\ge6$ the unique cheapest repair of a line with the earlier two-round copies is to link its ends. It costs six extra bits at every size. Even if only direct partners' bits must remain independently available, a ring minimizes the total reserve for complete one-loss service. With no separate local duty, two copies of a parity bit on a complete network can deliver the same public answers. Law 1 requires faithful answers under the specified conditions. It leaves open which claims survive separation.

### A holder can compare commitments without reading either one

[The reciprocal commitment test](local_right.md) gives each of two signers a valid receipt and a working online service. Neither can read the other entry alone. A local right to check any pair for agreement requires only $d-1$ bits for $d$ independent partners, leaving every individual value ambiguous. Even a weaker audit that survives one omitted name makes the ring the unique minimum at $n$ extra bits under the binding one-loss service. Without the omission right a network of diameter two can tie at the same price.

### An older check can survive without a special withdrawal command

[What survives a dispute?](release.md) separates the truth of other commitments from the holder's ability to certify them. If each station with three or more partners must keep even one nonconstant local check on a proper part of the current list as well as today's full audit, the ring is again the cheapest complete solution under the one-loss demand. A register that seals just once can avoid this condition. When every earlier prefix check on the same entries remains usable, $d$ partners require at least $d-1$ bits, rising to $d$ if the holder must also accept a fresh raw entry without outside help.

### A public gain can leave the holder waiting for a collective check

[The pending register](pending.md) opens a binding instruction immediately without exposing the hidden entry. Even a payload-sensitive online read need not supply a local audit. With separate reply slots, a ring and a two-hub network can grow under identical open rules. Requiring even one pair of claims to be answerable together over one remaining bit leaves only rings among completed connected graphs in a specified price interval. Some runs still halt early or finish disconnected.

### A scheduler's right to reorder deliveries can select more spatial directions

Three or five simultaneous failures still allow networks with linear growth at the lowest reserve cost. [The routing experiment](routing.md) asks how fast a fresh message can reach any recipient. If a scheduler can interchange each new handoff with one old ring step, a successful deterministic call must work as the same shift everywhere. Ranking additions by the reduction in worst delay per call gives square and then cubic lattice neighborhoods on every tied history for sufficiently large populations, conditional on clearing the price. A general reversible shortcut can beat both if execution order is allowed to matter. The [Agda proof](../../proofs/agda/RecordGeometry/Routing.agda) checks the interchange argument. The geometric scaling and selection theorems are analytic.

### A one-bit order record can make a shorter route worth keeping

[Order replay](order_replay.md) allows all permutations, including ones that deliver different results in either order. The scheduler can use a fixed priority for free if the service permits it. Replaying a privately ordered batch on a late input instead requires enough bits to distinguish the effects of reordering. At 1,228 sites, higher prices select commuting calls, intermediate prices select a central two-valued return action, and lower prices select noncentral operations. In the middle case, a rectangular loop returns to the same projected site and flips its sheet exactly when its area is odd. The [Agda proof](../../proofs/agda/RecordGeometry/OrderReplay.agda) checks the rectangle identity and the condition for replay from counts alone.

## Can independent records stay consistent as their number grows?

[Internal realization](internal_realization.md) charges moving a bit across one link. The advancing writer in the flat model needs at least $n^2$ units at a reset of length $n$, counting pre-positioned information. A different growing protocol pays bounded local work per new mark, allows independent commitments and propagates disturbances in both directions. Its paired branches have exponentially many sites within a given number of hops.

[Return cost](return_cost.md) asks what an additional obligation to reunite would force. With finitely many reversible calls, sublinear worst-case return distance for balanced trips from one origin forces integer polynomial growth. A uniform bound gives a polyhedral large-scale norm. The tests distinguish local return from a stronger receipt that must reproduce any private ordering on a later input. [Proof boundaries](../../proofs/agda/RecordGeometry/README.md) separate four safe Agda checks from the analytic geometry.

## Plan of attack

1. **Recover the order of occurrences without a coordinate system.** The first pass is complete. The cut reconstruction gives a conditional positive theorem. The three obstructions identify conditions it cannot supply.
2. **Test access by intervention.** The [late query test](standby.md) gives a conditional reserve theorem and two channels indistinguishable by singleton challenges. It leaves the origin of guaranteed isolation and of a physical deadline open.
3. **Test whether access has a stable dimension.** [Local standby duties](locality.md) can give linear growth. [Interchange and latency](routing.md) can give quadratic and cubic growth. [Order replay](order_replay.md) can select interchange economically or leave a measurable return action on closed loops.
4. **Test continuity and clocks only after access is identified.** Seek an operational reason why neighboring records admit joint reports at arbitrarily fine resolution. Exact prefixes alone fail. Compare independently composed clock counts and the surviving comparison order against the [flat calibration](../paper2_chart_free/README.md) and [curvature](../paper2_curvature/README.md) controls. Keep the physical assumptions of those experiments explicit.

**Next priority.** With immediate execution on a single packet, [the live repair test](order_replay.md) already selects commuting operations through three extra hops and admits faster noncommuting winners at four. Allow controlled waiting and compare the cheapest fixed priority, acknowledgement and buffering protocols under the same delivery deadline.

## Reproduce the investigation

Run from the repository root with Python 3.10+ (standard library), Agda 2.8.0 and the registered Cubical 0.9 library.

~~~powershell
python verification/paper2_geometry_origin/verify_internal.py
python verification/paper2_geometry_origin/verify_return_cost.py
python verification/paper2_geometry_origin/verify_charges.py
python verification/paper2_geometry_origin/verify_dependencies.py
python verification/paper2_geometry_origin/verify_pasts.py
python verification/paper2_geometry_origin/verify_standby.py
python verification/paper2_geometry_origin/verify_locality.py
python verification/paper2_geometry_origin/verify_public_replay.py
python verification/paper2_geometry_origin/verify_local_right.py
python verification/paper2_geometry_origin/verify_release.py
python verification/paper2_geometry_origin/verify_pending.py
python verification/paper2_geometry_origin/verify_open_rosters.py
python verification/paper2_geometry_origin/verify_routing.py
python verification/paper2_geometry_origin/verify_order_replay.py
python verification/paper2_geometry_origin/verify_record_scale.py
python verification/paper2_geometry_origin/verify_commitment.py
python verification/paper2_geometry_origin/verify_soldered_holonomy.py
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/PairCharge.agda
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/Interpolation.agda
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/Standby.agda
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/Substitutes.agda
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/PublicReplay.agda
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/LocalRight.agda
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/LocalRestriction.agda
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/Release.agda
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/Pending.agda
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/Routing.agda
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/OrderReplay.agda
agda --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/InternalLine.agda
agda --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/InternalRelay.agda
agda --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/ReturnCost.agda
agda --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/ReconciliationBound.agda
~~~

The Agda proofs check the separate charge client's minimal state, the integer interpolation obstruction, the information required by late readers, the local cost comparison for substitutes, adaptive replay, local receipt rights, cancellation, the separation forced by live prefix checks, opaque registration, a joint delivery bound, the effect of interchanging two calls and the central rectangle identity. The real-valued error margin, finite cardinality arguments, network selection proofs and causal-past bounds are analytic. Python checks finite cases and controls. This investigation is separate from the published papers and their default verification runner.
