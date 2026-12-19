# Which differences must a charge record preserve?

[PairCharge.agda](PairCharge.agda) checks a client with two repeatable acts. Each B costs one unit per earlier A. The public report gives length and cumulative charge. The client may ask for that report after any finite suffix, including the empty suffix.

* `two-tests` and `necessary` recover the full state (length, number of A acts, charge) from agreement now and after one B. The difference in charge reveals the A count.
* `run-correct` and `sufficient` show how those three numbers compute every future report. `minimal` proves that every exact code for this task must separate unequal reachable states.
* `Controls` shows why the query matters. Counts alone merge AB and BA forever. Charge distinguishes them now. A and B agree now but differ after a B. ABBA and BAAB are distinct histories with identical reports under every suffix.

This is minimality of distinguishable states for a specified client. It neither counts their number nor requires an observer to retain the entire history. The charging rule is an input. The proof assumes no spacetime.

From the repository root with Agda 2.8.0 and Cubical 0.9, run

~~~powershell
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/PairCharge.agda
~~~

## Can the realization pay for its own transfers?

[Internal realization](../../../verification/paper2_geometry_origin/internal_realization.md) and [return cost](../../../verification/paper2_geometry_origin/return_cost.md) include self-contained arguments and replay instructions. These four modules use Agda 2.8.0 with `--safe --without-K --no-libraries`.

* [InternalLine](InternalLine.agda) uses the original flat permission relation. `sweep` forces the audit sequence. `cut` bounds binary transcript capacity under exact reconstruction and `square` sums the cut heights. The assignment of independent inputs to the cuts is analytic.
* [InternalRelay](InternalRelay.agda) checks commutation at a shared duplex connector, startup, parity separation and the effect of a high input. The network induction and eligibility analysis are in the note.
* [ReturnCost](ReturnCost.agda) proves confinement and a distance bound for a lifted route assuming shortest paths and linearly priced correction of counts by loops. The note supplies that estimate and proves integer growth.
* [ReconciliationBound](ReconciliationBound.agda) constructs a stable layer of depth less than $r$ if $r$ tags suffice to distinguish the results of all words through depth $r$. The inventory argument instantiates these transitions by conjugation and multiplication by basic commutators.

## Can every restorable cut represent a spacetime event?

[Interpolation.agda](Interpolation.agda) treats a cut as a record of token membership. It assumes an executable binary union with both inclusions and a case split on membership. These are additional assumptions on which records can be restored.

* `Cuts.interpolate` places the union of two lower cuts below each of two common upper cuts.
* `cross-mm`, `cross-mp`, `cross-pm`, and `cross-pp` verify all four strict comparisons from $(0,\pm3,0)$ to $(5,0,\pm3)$ using integer Minkowski coordinates. Each squared spatial distance is 18 and the squared duration is 25.
* `no-point` proves that no integer point lies weakly between both pairs. One of the first two legs and one of the last two would each need at least three ticks, exceeding the five available.
* `Cuts.excludes` combines the arguments. A map from these cuts to integer events that preserves inclusion as a weak future relation and reflects strict future relations as inclusions cannot hit all four endpoints. Injectivity is unnecessary.

The module checks exact comparisons on the integer lattice in 2+1 dimensions. It assumes neither a causal interpretation of a cut nor that union closure follows from the two laws. Approximate comparisons and real-valued coordinates are outside this module.

~~~powershell
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/Interpolation.agda
~~~

## What must a receiver keep if it may never be asked?

[Standby.agda](Standby.agda) fixes the receiver's old information, the inputs still possible and a family of questions. The encoder acts before the choice of question. No more source data arrive after that choice.

* `Late.sufficient` stores the answer vector. `Late.Exact.factor` reconstructs this vector from any correct state, and `necessary` proves that inputs with equal stored states must agree on every answer.
* `Independent.injective` specializes this to independently variable answers. `Controls.no-one-bit` rules out a one-bit code for a late choice between two bits. The early choice and cached controls give working cheaper protocols.

The [note on late access](../../../verification/paper2_geometry_origin/standby.md) gives the separate finite counting argument and the trade with a restricted late reply channel.

## How much more does a third partner cost?

[Substitutes.agda](Substitutes.agda) takes as input the charge of one extra bit per other partner in each substitute's list. Let $s$ be the number of substitutes required with two partners, and $s+e$ the number with three.

* `endpoint-balance` and `interior-balance` check the marginal substitute charges. `gap` proves that an interior join costs exactly $2e$ bits more than an end join with an arbitrary common charge on the other side.
* `tie` and `cheaper` distinguish zero and positive excess. `cap-balance`, `cap-tie` and `cap-cheaper` specialize to appointing as many substitutes as possible up to a fixed cap.

The [selection proof](../../../verification/paper2_geometry_origin/locality.md) derives the count on forests and proves the global result. Agda checks the local arithmetic. It does not formalize the graph induction or choose the public gain profile.

~~~powershell
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/Standby.agda
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/Substitutes.agda
~~~

## Can an old client distinguish two realizations of a service?

[PublicReplay.agda](PublicReplay.agda) fixes a deterministic total command interface and allows any terminating adaptive test. A public refusal must be represented in the answer type if it can be observed.

* `Public.Related.preserve` proves that matching responses and related successor states suffice for agreement under every such test.
* `Public.first` and `Public.suffix` prove the converse by observing the first reply and by prefixing an arbitrary continuation. `Public.all-results` lifts agreement on tests returning a reply to tests returning any result.
* `Control.invisible` hides a backup flag through writes, reads and replay. `Control.visible` exhibits one extra public command that separates the same states.

The [network experiment](../../../verification/paper2_geometry_origin/public_replay.md) uses a relay failure to separate two implementations through an ordinary read. The graph and coding arguments are separate from the machine-checked replay proof.

~~~powershell
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/PublicReplay.agda
~~~

## Which rights can the holder of a receipt exercise alone?

[LocalRight.agda](LocalRight.agda) models a bare claim about a Boolean value, with no issuer-supplied opening.

* `Local.challenge→read`, `Local.read→challenge` and `Local.false-test` show that an exact local verdict on a bare claim is as strong as reading the bit. One fixed claim suffices.
* `Reciprocal.receipts` and `online` establish mutual authorization and a working connected service. `no-left`, `no-right` and the two challenge controls exclude the corresponding local powers.

[LocalRestriction.agda](LocalRestriction.agda) studies several partners at one receiver.

* `Sensitive.injective` proves separation on an anchor slice for any pair query with a witnessed sensitive input. The counting argument fixes one peer for the proof. The checker receives no such extra input.
* `Peers.sufficient`, `invariant`, `hidden` and `Exact.only-complement` characterize relative Boolean information. `Exact.Reset.correct` recovers an individual bit under the additional assumption that another peer can be reset locally to a known value.
* `Drop.injective` separates four assignments on two coordinates with all others fixed. One partner may be omitted without an update from the issuer, while a third partner stays in the list. `Drop.no-one-bit` excludes even a one-bit encoding that decodes correctly only on reachable receipts.

[The network argument](../../../verification/paper2_geometry_origin/local_right.md) converts those local distinctions into capacity bounds. The graph theorems are separate mathematical arguments.

~~~powershell
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/LocalRight.agda
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/LocalRestriction.agda
~~~

## When can an old judgment still be recovered?

[Release.agda](Release.agda) uses an old history, a new independent payload and the receipt on which a holder must act.

* `Extension.necessary` requires any executable old answer to agree across collisions in the current view. `sufficient` proves the converse with an executable choice of representatives. `left-inverse` and `from-left-inverse` characterize full return to the old receipt.
* `Parity.exchange` and `Parity.no-return` give commuting additions that cannot be cancelled by name alone. `with-payload` works with the departing value. `Fold.remove` transports last-step cancellation through any later list of commuting updates with the requisite token.
* `Prefix.Audit.only-complement` proves that agreement of current receipts forces agreement of the issued entries up to a common Boolean flip when all their prefix audits are still locally exercisable. Only the true and complemented claims and a last-position error are needed. The proof does not grant those rights.

[The release investigation](../../../verification/paper2_geometry_origin/release.md) gives the counting argument, decoder, expiry and symmetry controls, and consequences for network capacity.

~~~powershell
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/Release.agda
~~~

## Can a public power exist while a batch remains opaque?

[Pending.agda](Pending.agda) models named deposits and control over the destination of a collective answer.

* `Registry.gain` and `persists` establish a newly executable routing choice, preserved by further independent registrations. `invisible` and `no-verdict` exclude a nonconstant judgment of the deposited values from this view alone.
* `Pair.same`, `realizes` and `routed` check that all two-entry assignments can share the same public view, yet closing can deliver the correct parity to the chosen destination.
* `Joint.no-one-bit` shows that one local bit cannot support both a local full-list test and joint recovery of two named answers with just one later bit. It suffices to vary one other entry and require rejection of that single change. The proof even allows a sender knowing all three bits.

[The investigation](../../../verification/paper2_geometry_origin/pending.md) tests primeness against a placeholder and compares completed and stalled network histories. These selection results are separate from the Agda proof.

~~~powershell
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/Pending.agda
~~~

## When does a local handoff have to work everywhere?

[Routing.agda](Routing.agda) starts with a successor operation whose finite forward powers can take any site to any other. A new call may be partial. It must have at least one successful input and a unique output wherever it succeeds.

* `Orbit.Delivery.common` turns successful delivery with the same public test results in either order into a local interchange rule, assuming those tests distinguish recipients.
* `Orbit.Cyclic.classify` propagates one successful call around the old route. The call is total and behaves everywhere as a single power of the successor. `Orbit.converse` checks functionality and interchange in the reverse direction.
* `Orbit.Cyclic.Two.square` and `commute` show that any two such calls can be taken in either order with a common endpoint. No equality of call witnesses or uniqueness of the exponent is required.

The [latency and failure investigation](../../../verification/paper2_geometry_origin/routing.md) uses this lemma on a finite ring. Prices, diameters and lattice growth are outside the Agda proof.

~~~powershell
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/Routing.agda
~~~

## How much of an execution order has to survive?

[OrderReplay.agda](OrderReplay.agda) allows the two orders to have different effects. A holder must reproduce the realized operation on an input chosen after encoding.

* `Detached.agree`, `distinguish` and `same-effect` test whether schedules with the same public summary can use the same code. The last step requires observations that separate sites.
* `Calls.necessary` and `sufficient` prove counts-only replay of all two-letter words exactly when the calls commute.
* `Calls.Central.normal` computes the remaining effect from a crossing count when exchanging the calls introduces a central operation. `rectangle` computes its exponent as the product of side lengths.

The word proofs use nonnegative counts. The [economic comparison](../../../verification/paper2_geometry_origin/order_replay.md) gives separate proofs for signed words, record sizes and competing delivery networks.

~~~powershell
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/OrderReplay.agda
~~~

## Must a winning exchange leave a stable outcome?

[Exchange.agda](Exchange.agda) distinguishes comparing proposals at the inherited history from improving the outcome of a chosen proposal.

* `Selection.Variation.equilibrium` proves stability if each improving exchange has a qualifying rival at the original decision and the ranking favors its outcome.
* `Ring.conserved`, `unique-step`, `current`, `period` and `trail` give a unique forward transfer of one excitation at every activation. After three transfers the holder returns and the record has grown. Reversing a handoff requires an extra countersignature under this public protocol.
* `Ring.Test.no-lift` and `misaligned` witness the two obstructions. `Ring.no-descent` excludes strict descent on every step of the projected three-state cycle.

The energy account covers the excitation alone. [The equilibrium investigation](../../../verification/paper2_curvature/exchange_equilibrium.md) treats stochastic sampling and the cost of retaining independent answers separately.

~~~powershell
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/Exchange.agda
~~~

## Can each region exercise a right while its population stays nonthermal?

[LocalEquilibrium.agda](LocalEquilibrium.agda) encodes two local bits by an ordered pair of levels with total energy three.

* `Regions` verifies nondestructive reads, writes, an involutive swap with a port, commutation at distinct indices, reversal of local equivalences and energy conservation. `Reindex.natural` changes indexing along an injection.
* `Reservation.same-budgets` transfers feasible exact standby plans between full-support populations on this interface. It does not constrain average running costs.
* `Examples.matched` and `persistent` check equal mass and mean for three populations that survive repeated physical mirror swaps. `transitive-action` requires uniform weights if the full cycle also preserves the population.
* `Products.common-ratio` extracts the equalities for positive independent product weights to be geometric. `Examples.hidden-nongeometric` shows why balancing just one shell falls short.

[The cost comparison](../../../verification/paper2_curvature/local_equilibrium.md) adds the noise model, actual correction charges and the difference between visible and replayed levels.

~~~powershell
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/LocalEquilibrium.agda
~~~

## How much history does an exact read require?

[HistoryAccess.agda](HistoryAccess.agda) tracks permutations of independently readable pair registers at fixed energy.

* `Routing.update` and `one-read` maintain the current address of a pre-named site without a transcript.
* `Routing.Tests.Service.named` and `late` show that a history-only message must distinguish conflicting destinations for any promised query. The decoder may inspect the whole final state.
* `Control.distinct`, `size` and `untouched` give exponentially many exchange histories with the same endpoint action. `Control.lost` shows how retaining the address of one site can lose a second site's answer.

[The observer calculation](../../../verification/paper2_curvature/history_equilibrium.md) treats distributional mixing, physical readout and finite memory. The Agda proof concerns exact deterministic recovery.

~~~powershell
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/HistoryAccess.agda
~~~

## When does refreshing an old commitment require a new physical read?

[Refresh.agda](Refresh.agda) treats exact recovery with a complete physical word and a bounded observer memory.

* `Cut.no-repair` and `capacity` bound what can survive a collision, including all future interrogation without an outside copy.
* `Full.Now.masked` and `live` prove that if both answers can reach every word and memory has two states, the decoder must use a binary mask. `Signal.necessary` and `sufficient` characterize precisely which sensor transcripts permit the required change of mask.
* `Full.Blind.Connected.protected` rules out one fully blind step without a protected copy under the connectivity and fixed-point assumptions. `Active.retained` gives an active alternative. `Flip.aligned` tests the fixed-point assumption.

[The access calculation](../../../verification/paper2_curvature/active_observation.md) adds random tickets, read costs, imperfect recovery and an entropy budget. The rates and the probabilistic bounds are analytical results with Python checks.

~~~powershell
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/Refresh.agda
~~~

## How far can a boundary intervention change cumulative energy?

[BoundaryOrder.agda](BoundaryOrder.agda) compares two paths of bounded cell levels with a common sequence of directed exchange attempts.

* `decide`, `order` and `translate` verify the local update, preservation of order and compatibility with adding a constant to a height profile.
* `PathModel.discrepancy` bounds both differences of every prefix sum by $3(k-1)$ for $k\ge1$ throughout arbitrary finite traces from a common word. A controller may change any of the first $k$ cells while preserving their total. Either path may leave them alone.

[The stationary calculation](../../../verification/paper2_curvature/boundary_equilibrium.md) proves the equivalence of the probability kernels, takes the stationary limit and derives the entropy and Gibbs results. The deterministic formalization needs neither a probability law nor stationarity.

~~~powershell
agda --transliterate --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/BoundaryOrder.agda
~~~
