# Research log for the applications of Paper 0

**15 December 2026 · Papers 1–5 · v1.6.0**

[Paper 0 §4](../../papers/foundations_reality.pdf#page=9) reconstructs the possible public records and the marked history at finite resolution. To apply it here, fix the information a reader keeps and the questions the reader must answer. Two cases with identical records and different required answers refute sufficiency. A decoder proves sufficiency. A claim of minimality needs both directions. The following entries are in research order.

**Follow-up on Wall 1.** [Continuation and delayed command choices](../../proofs/agda/Wall1/Continuation.md) records seven more checked modules, the six-, ten- and twelve-receipt bounds and the countermodel with a growing archive.

[The substitution investigation](../../proofs/agda/Wall1/Substitution.md) derives exact representation theorems for open Unit expressions. It includes [registered checker trials](../paper1_two_regimes/companion/selector.md) and a counterexample to the sufficiency of public state alone.

[Receiver access after erasure](../../proofs/agda/Wall1/ReceiverCost.md) proves an exact call count and an exact minimum of one local argument for an external reader when ground values collapse. It also checks [downstream verification](../paper1_two_regimes/companion/downstream.md), [function receipts](../paper1_two_regimes/companion/functional.md) and [swapped one-argument receipts](../paper1_two_regimes/companion/unary.md).

[Evidence after substitution](../../proofs/agda/Wall1/EvidenceHandoff.md) adds a [direct transfer check](../paper1_two_regimes/directed-evidence.mjs) on all 3,721 ordered residual pairs. The [fixed-request replay](../paper1_two_regimes/companion/link.md) contrasts forty comparisons with forty reissued instances.

[Fixed endpoint indices](../../proofs/agda/Wall1/EndpointCapacity.md) adds an [independent enumeration](../paper1_two_regimes/observation.mjs) of alternatives at 258 reachable pairs. In 732 two-operation trials each direct program tested distinguished 122 hidden values. The [four-grant observation](../paper1_two_regimes/companion/observe.md) checks what the native client can compare.

[Minimum retention](../../proofs/agda/Wall1/Retention.md) adds [independent checks](../paper1_two_regimes/retention.mjs) of positive obligations, linked and independent changes, the sharp equality bounds, all 64 patterns on six direct questions and the possible single-field replay expressions. The [native experiment](../paper1_two_regimes/companion/retention.md) compares nine ways of reopening each of three issued histories. The [source audit](../paper1_two_regimes/companion/retention-audit.md) identifies the surviving maps and the limits of the public replay rule.

[The founding computation](../../proofs/agda/Wall1/PositiveUse.md) adds a [two-process native replay](../paper1_two_regimes/companion/positive.md) of the registered Use and Compute judgments, a [source audit](../paper1_two_regimes/companion/positive-audit.md) and an [independent enumeration](../paper1_two_regimes/positive.mjs). Across 56,244 replies the input was always recovered without the program. All 18,540 ties for minimum depth agreed. Among 7,260 live input pairs, 5,425 admit one robust directed question.

[Which calls need a section?](../../proofs/agda/Wall1/Consumer.md) adds [consumer.mjs](../paper1_two_regimes/consumer.mjs) to the default run. It checks access on 493,408 open expressions and the symmetry bound on 3,873 homogeneous terms. The [native comparison](../paper1_two_regimes/companion/consumer.md) verifies the selected derivation and two actual publication judgments. The [source audit](../paper1_two_regimes/companion/consumer-audit.md) separates prior obligations and added observers. The optional `-OpenSeeds` branch runs [consumer.ps1](../paper1_two_regimes/companion/consumer.ps1).

[Which program was selected?](../../proofs/agda/Wall1/Branches.md) adds [branches.mjs](../paper1_two_regimes/branches.mjs) to the default run. Of 131,071 menus with a distinguished dependent call, forgetting its position saves calls in 87,002 and binary fields in 51,772. The [native check](../paper1_two_regimes/companion/branches.md) compares early choices, authenticated steps, fresh answers and the [actual earlier obligations](../paper1_two_regimes/companion/branches-audit.md). The optional `-OpenSeeds` branch runs [branches.ps1](../paper1_two_regimes/companion/branches.ps1).

[What survives authenticated replay?](../../proofs/agda/Wall1/Specialize.md) adds [specialize.mjs](../paper1_two_regimes/specialize.mjs) to the default run. It checks 1,210,778 ordered pairs, 47,262 splits of computation chains and 4,913 comparisons of grant requirements. The [native replay](../paper1_two_regimes/companion/specialize.md) checks all nine direct two-step starts, observes their common normalized image at a constant family and separates earlier permissions from the final map. The [client audit](../paper1_two_regimes/companion/specialize-audit.md) follows the shared instance into later continuation tests. The optional `-OpenSeeds` branch runs [specialize.ps1](../paper1_two_regimes/companion/specialize.ps1).

[One commitment, two clients](../../proofs/agda/Wall1/Fork.md) adds [fork.mjs](../paper1_two_regimes/fork.mjs) to the default run. Per alphabet it checks 63 pairs of uniform plans through length six and 7,381 independently reissued pairs through length four. [The native experiment](../paper1_two_regimes/companion/fork.md) compares eighteen archived RCS programs, eight Unit maps and sixteen typed spines. The reader reproduces all 2,304 target terms across the spines. [The audit](../paper1_two_regimes/companion/fork-audit.md) distinguishes the shared section from the choice introduced by the experiment. The optional `-OpenSeeds` branch runs [fork.ps1](../paper1_two_regimes/companion/fork.ps1).

[Generic access](../../proofs/agda/Wall1/Generic.md) adds [generic.mjs](../paper1_two_regimes/generic.mjs) to the default replay. Through depth three it compares 2,090,916 ordered pairs for both substitution orders. At depth two it checks 528,504 assignments with the method and result types visible. The [native probe](../paper1_two_regimes/companion/generic.md) uses a separate issuer and reader, verifies three output hashes and finds two conflicts among 42 typed trials when the method type is hidden. The [audit](../paper1_two_regimes/companion/generic-audit.md) tracks the original Use key. Run [generic.ps1](../paper1_two_regimes/companion/generic.ps1) separately or include it via `-OpenSeeds`.

[Authenticated transport](../../proofs/agda/Wall1/Transport.md) adds [transport.mjs](../paper1_two_regimes/transport.mjs) to the default replay. It tests 677 ground trees, 1,446 open tree expressions and 33,856 ordered pairs of normal forms. The [native probe](../paper1_two_regimes/companion/transport.md) checks two-step and three-step clients, substitutions into their evidence contexts, and all ten nonempty replacements of assumed transport functions by the recorded proof bodies. The [audit](../paper1_two_regimes/companion/transport-audit.md) distinguishes judgmental congruence from the receipt interface. Run [transport.ps1](../paper1_two_regimes/companion/transport.ps1) separately or include it via `-OpenSeeds`.

## 1. Which choice can a history identify?

[Paper 1, postscript 3c](../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=18) · [OrbitHistory.agda](../../proofs/agda/Wall1/OrbitHistory.agda) · [independent enumeration](../paper1_two_regimes/covariant.mjs)

The old interface reads a bit and flips the hidden bit. Conditional on a winner in the existing four-state contest, hold that command fixed and start at an unknown state. Three consecutive readings have parity $e$. The coordinates $(u,v)=(r(x),r(gx))$ put the command into the form $(v,u\oplus v\oplus e)$. The bit classifies the command up to old symmetries. Each orbit permits all four initial pairs. Even a fixed preliminary word followed by a second word chosen from the first reading cannot guarantee identification in two readings.

Agda checks both directions of the orbit classification, realization of both classes, the trajectory characterization and the adaptive obstruction. The independent search examines 24 commands and four starts for each of eight winners. The orbit is identifiable even though the set of available balanced questions is identical for all winners. The concrete renaming within an orbit remains invisible.

## 2. What does that force at Wall 1?

[Paper 1, replay](../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=18) · [OrbitDebt.agda](../../proofs/agda/Wall1/OrbitDebt.agda)

A common decoder must answer any later word query about the original command and state after both have been discarded. Rotating the triple and complementing its last two bits suffice. Conversely three elementary requests recover the triple. All eight triples occur. Sending the query first instead requires six distinct codes, the three coordinate projections and their complements. The two retractions prove the lower bounds.

The external compiler and evaluator already discharge every replay request in this contract. Even a contextual classification creates no live CL5 debt there. Loss of a needed bit and lack of a representable operation are distinct problems.

**A single extra request doubles the minimum.** Compile a prefix before seeing the input. Give the receiver the option of stopping there or appending one more winning command. The empty prefix and the hidden flip ask the same finished question but give opposite replies after extension. Every prefix acts by one of three rotations and one of four even complement masks. All twelve occur. The first two output coordinates as functions of the input already determine the rotation and mask. Thus twelve summaries are necessary even for this restricted option and sufficient for arbitrary later suffixes. The independent enumeration closes both operations on all 32 actual starts. Each finished query has exactly two extensions distinguished by the next reading.

The six-name export cannot support that new client by any decoder. In the formal ledger this becomes a live CL5 debt **if** the extension request is supplied and classified as contextual. Preserving one extra bit before erasure solves the information problem. The proof supplies no route for recovering that bit after erasure. It also leaves the activation and the origin of the export conditions open.

In [OrbitDebt](../../proofs/agda/Wall1/OrbitDebt.agda), `PrefixLower.retract` uses only two possible suffixes. On the eight triples, stopping at 000, 010 and 001 identifies the signed first coordinate. A single further reading after appending the winning command at 000 supplies the second sign. These four binary probes distinguish all twelve actions, and three could distinguish at most eight. `summary-correct` handles arbitrary suffixes. `Boundary.conditional` and `Boundary.repaired` compare the two ledgers for the extension request.

**Updated test.** Combining input calibration with inverse use derives the extension requirement. Independent late substitutions exclude every store with a fixed finite bound. A growing tree and a reconstructed word still suffice. Find a verified judgment licensing the late use, and test these alternatives at its own universe level.

## 3. What could determine probability?

[Paper 2 §6.3](../../papers/paper_2_the_great_occlusion.pdf#page=12) · [NaturalProbability.agda](../../proofs/agda/SelectionDepth/NaturalProbability.agda)

For assignments to all bare finite nonempty registers commuting with every grouping, the only marked law is the point mass at the mark. Without a mark no law exists. Agda checks the obstruction using additive cancellation, the point mass, and compatible readouts of a supplied source. The three-ticket example shows why retaining the preparation changes the question.

The manuscript also classifies positive integer multiplicities added under grouping and invariant under common replication. The solutions mix the point mass and the normalized counts with a single coefficient. Independence of the mark forces normalized counts. The separate orthogonal refinement argument assumes squared-norm geometry. These two arguments are mathematical proofs in the text. The finite control checks 15,414 instances of grouping consistency for example mixtures, including every surjection on up to four source labels with counts one or two.

**Next test.** Identify a physical preparation and the refinements it licenses without assuming the desired probability law. Neither complex amplitudes nor their geometry have been derived from the two roles.

## 4. When can a laboratory certify exclusion?

[Paper 3 §6.1](../../papers/paper_3_the_two_sides_of_the_turnstile.pdf#page=7) · [LocalCertification.agda](../../proofs/agda/SelectionDepth/LocalCertification.agda) · [relay control](../paper3_horizon_turnstile/verify_causal_locality.py)

Fix the target, deadline, allowed protocols and accessible reports. Exact verdicts require agreement on each reachable record. Otherwise the strongest sound positive and negative certificates quantify over every compatible scenario. The checked logic includes refinement, a finite classifier, and a counterexample to exchanging “each scenario admits a protocol” with “one protocol works in every scenario.”

At the specified deadline the one-bit model gives ensemble overlaps about 0.803265 and 0.849107. All scenarios attain 0.80 and exclude 0.85. They disagree at 0.83. The control checks every nonempty subset of the three scenarios and both endpoint scores. Both branches fail perfect recovery. In the paper a uniform bound on later correction gives a sufficient certificate when interception is excluded. Agda checks the logic of certification. The radiation model and quantitative inequalities have separate derivations in the paper.

**Next test.** Derive the required access and correction guarantees from a specific receiver and causal return path. The certificate alone supplies no objective collapse mechanism.

## 5. How much memory does continuing behavior need?

[Paper 5 §5.4](../../papers/paper_5_compression_is_not_a_witness.pdf#page=9) · [AgencyMemory.agda](../../proofs/agda/SelectionDepth/AgencyMemory.agda) · [calendar control](controls.py)

For a deterministic service with fixed interventions, equality of all future reply profiles gives the minimal reachable machine. Agda checks sufficiency, factorization, the lower bound, adaptive indistinguishability under relocation and a separating reset condition. The finite control minimizes the calendar machine and explores pairs of implementations to exhaustion. It finds four profiles with both probes, two without the duty probe, and two at fixed calendar value with the full interface. Assign a duty, reset only the worker and query the duty to separate the two specified placements.

**Next test.** Establish what a trusted intervention can actually isolate when recovery, external stores and autonomous updates are present. The bound concerns observable behavior across the chosen system boundary. It cannot establish self-maintenance or experience.

## 6. What would identify a learning policy?

[Paper 4, postscript 4](../../papers/paper_4_the_ladder_and_the_loss.pdf#page=10) · [PolicyIdentification.agda](../../proofs/agda/SelectionDepth/PolicyIdentification.agda) · [price control](controls.py)

With strict comparisons of profitable offers, the manuscript proves that replies ordered by cheapest, ratio, net and gross can change at most once per menu. Given those four row forms, Agda checks that three fixed trials or two adaptive trials are optimal. Agda also verifies the 12 strict choices for offers $(12,4)$ and $(20,c)$ at $c=6,10,13$. The control checks 14,390 strict integer pairs with gains up to 20 and both tie thresholds. The four columns are AAA, BAA, BBA and BBB.

The score $\gamma-2\kappa$ reproduces the ratio column on these trials. Keep gains at 12 and 20 and offer prices 1 and 2. Matching the ratio then requires a linear penalty weight of at least 8. The original prices 4 and 6 require at most 4. The manuscript and exact control establish this stronger exclusion only for a single fixed weight.

**Next test.** Run the [proposed forecast pilot](../../research_proposal_liam_grokking.pdf) separately from an intervention where an actual chooser sees both charges. No training, preregistration or empirical validation is claimed.

## Replay from the repository root

All six new modules passed fresh checks with Agda 2.8.0, built-ins and local imports. The Python controls require Python 3.9 or later with assertions enabled.

~~~powershell
$modules = 'Wall1/OrbitHistory', 'Wall1/OrbitDebt',
           'SelectionDepth/NaturalProbability', 'SelectionDepth/LocalCertification',
           'SelectionDepth/AgencyMemory', 'SelectionDepth/PolicyIdentification'
foreach ($module in $modules) {
    agda --no-libraries --safe --without-K --ignore-interfaces -i proofs/agda "proofs/agda/$module.agda"
    if ($LASTEXITCODE -ne 0) { throw "Agda failed on $module" }
}
python verification/finite_reports/controls.py
python verification/paper3_horizon_turnstile/verify_causal_locality.py
~~~

The wider replays also passed. The [Paper 1 runner](../paper1_two_regimes/README.md) uses Node.js 24 and registered Cubical Agda 0.9. It checked 309 local modules plus the generated replay and retained the original census of 5,523,888 histories. The default [physics runner](../../verify_all.py) requires the packages in [requirements.txt](../../requirements.txt) and passed 33 of 33 checks. The standalone controls above are additional to that count.

~~~powershell
./verification/paper1_two_regimes/verify.ps1
python verify_all.py
~~~
