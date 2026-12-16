# Wall 1 after discharge

[Orbit history and replay](../finite_reports/README.md) extend the four-state check in [covariant.mjs](covariant.mjs). Across all 24 commands the eight winners form two classes. Every visible initial pair occurs in each class. Three readings identify the class and suffice for replay. Closing both commands on all 32 starts yields twelve prefix actions. Each of the six final rows comes from exactly two actions, already distinguishable by one further command.

[Continuation and late substitution](../../proofs/agda/Wall1/Continuation.md) adds [continuation.mjs](continuation.mjs) to the same run. It checks all eight winners, inverse and input calibration rights, all block words through eight blocks and complete action closures for zero, one and two independent late choices. At two choices it finds 432 final readings and 6,912 prefix actions. Tying the two choices reduces these counts to 36 and 144. The reverse delivery order recovers each relative bit with one word. Restricting answers to those independent of the individual representatives leaves six final readings and twelve actions.

[Substitution and open results](../../proofs/agda/Wall1/Substitution.md) adds [substitution.mjs](substitution.mjs) and [evaluation.mjs](evaluation.mjs) to the same run. Independent saturation gives 2, 6, 74 and 16,430 distinguishable responses with zero through three selectors when constants are allowed. Tagged Unit substitutions recover all 202 tested seeds of depth at most two over two names. The full run checks 474 local Agda modules plus the generated replay.

[Receiver access after erasure](../../proofs/agda/Wall1/ReceiverCost.md) adds [normalization and opaque call costs](open-normalization.mjs) and [recovery using one local argument](contextual-receipt.mjs). The second control checks 2,837,520 replays across 7,882 sources. The optional `-OpenSeeds` branch also runs the [downstream consumer](companion/downstream.md), [three-process function receipt](companion/functional.md) and [one-argument receipt after erasure](companion/unary.md) against the separate pinned checkout. Each report includes a standalone command and the exact claims tested.

[Evidence after substitution](../../proofs/agda/Wall1/EvidenceHandoff.md) adds [directed-evidence.mjs](directed-evidence.mjs) to the default run. Of 3,721 residual pairs, 258 admit direct transfer. A test for equality gives 80 extra positives when used for direction. The new test agrees on every pair. Of 197 strict moves, 118 fail the additional requirement to preserve the input on ties. The optional `-OpenSeeds` branch also runs [link.ps1](companion/link.ps1). See the [audit of registered rules](companion/anchor.md) and the [fixed-target and witness experiments](companion/link.md) for its separate trust assumption and pinned output hashes.

[How many replies can one request have?](../../proofs/agda/Wall1/EndpointCapacity.md) adds [observation.mjs](observation.mjs) to the default run. The control checks 25,800 replays using one selector, the sharp family through $n=6$ and 732 fixed-endpoint trials using two selectors. The optional `-OpenSeeds` branch runs [observe.ps1](companion/observe.ps1). The [rule audit](companion/tie-audit.md) and [native comparison](companion/observe.md) distinguish required computation from an extra comparison supplied by a client.

[What must survive a change of context?](../../proofs/agda/Wall1/Retention.md) adds [retention.mjs](retention.mjs) to the default run. It checks 122 possible histories, 50,625 mixed equations, 41,745 positive checks, both orders of substitution on direct transfers and 35,258 reconstructions through a unary field. The optional `-OpenSeeds` run adds [retention.ps1](companion/retention.ps1), three issuers and 27 fresh receivers. See the [pinned results](companion/retention.md) and the [source audit](companion/retention-audit.md) for what a caller must supply.

[What does the founding computation actually require?](../../proofs/agda/Wall1/PositiveUse.md) adds [positive.mjs](positive.mjs) to the default run. It checks the field criteria, 56,244 pooled replies, 7,260 input pairs for directed questions and the minimum common reply cost through seven histories. The optional `-OpenSeeds` run adds [positive.ps1](companion/positive.ps1), which replays two pinned processes before and after generation. See the [native comparison](companion/positive.md) and [registration audit](companion/positive-audit.md).

[Which calls need a section?](../../proofs/agda/Wall1/Consumer.md) adds [consumer.mjs](consumer.mjs) to the default run. It checks access on 493,408 open expressions and the symmetry bound on 3,873 homogeneous terms. The [native comparison](companion/consumer.md) verifies the selected derivation and two actual publication judgments. The [source audit](companion/consumer-audit.md) separates prior obligations and added observers. The optional `-OpenSeeds` branch runs [consumer.ps1](companion/consumer.ps1).

[Which program was selected?](../../proofs/agda/Wall1/Branches.md) adds [branches.mjs](branches.mjs) to the default run. Of 131,071 menus with a distinguished dependent call, forgetting its position saves calls in 87,002 and binary fields in 51,772. The [native check](companion/branches.md) compares early choices, authenticated steps, fresh answers and the [actual earlier obligations](companion/branches-audit.md). The optional `-OpenSeeds` branch runs [branches.ps1](companion/branches.ps1).

[What survives authenticated replay?](../../proofs/agda/Wall1/Specialize.md) adds [specialize.mjs](specialize.mjs) to the default run. It checks 1,210,778 ordered pairs, 47,262 splits of computation chains and 4,913 comparisons of grant requirements. The [native replay](companion/specialize.md) checks all nine direct two-step starts, observes their common normalized image at a constant family and separates earlier permissions from the final map. The [client audit](companion/specialize-audit.md) follows the shared instance into later continuation tests. The optional `-OpenSeeds` branch runs [specialize.ps1](companion/specialize.ps1).

[One commitment, two clients](../../proofs/agda/Wall1/Fork.md) adds [fork.mjs](fork.mjs) to the default run. Per alphabet it checks 63 pairs of uniform plans through length six and 7,381 independently reissued pairs through length four. [The native experiment](companion/fork.md) compares eighteen archived RCS programs, eight Unit maps and sixteen typed spines. The reader reproduces all 2,304 target terms across the spines. [The audit](companion/fork-audit.md) distinguishes the shared section from the choice introduced by the experiment. The optional `-OpenSeeds` branch runs [fork.ps1](companion/fork.ps1).

[Generic access](../../proofs/agda/Wall1/Generic.md) adds [generic.mjs](generic.mjs) to the default replay. Through depth three it compares 2,090,916 ordered pairs for both substitution orders. At depth two it checks 528,504 assignments with the method and result types visible. The [native probe](companion/generic.md) uses a separate issuer and reader, verifies three output hashes and finds two conflicts among 42 typed trials when the method type is hidden. The [audit](companion/generic-audit.md) tracks the original Use key. Run [generic.ps1](companion/generic.ps1) separately or include it via `-OpenSeeds`.

[Independence](../../proofs/agda/Wall1/Independence.md) adds 13 safe modules to the default run. The separate [Python audit](../wall1_independence.py) checks 8,191 prefixes, separates 11,180,715 equal-length pairs through depth 12 and exercises the bounded head schedule for 100,000 steps. Run `python verification/wall1_independence.py` from the repository root.

[Delayed application](../../proofs/agda/Wall1/Behave.md) adds 17 safe modules and [behave.mjs](behave.mjs). The default run checks 144 calls, 74 choices before beta, 48 higher-order calls and 576 ordered pairs over 24 indices. Recovery holds on 196 pairs. The finite reductions cover 8,003 states and 28,984 directed edges. The infinite obstruction is checked on two finite prefixes and proved separately in Agda. With `-OpenSeeds`, the [native replay](companion/behave.md) checks eight calls, 24 dependent lifts and 14 tag trials.

[Representatives inside dependent programs](../../proofs/agda/Wall1/Represent.md) brings 17 safe modules and [represent.mjs](represent.mjs) into the default run. The finite checks include 115 positive comparisons, ten without normal forms, plus 289 fresh-function tests and 4,730 forks comparing old and extended reductions. [The optional native comparison](companion/represent.md) covers 48 client instances, six dependent cuts and eighteen lifts.

[Indexed projection](../../proofs/agda/Wall1/Project.md) adds 19 safe modules and [project.mjs](project.mjs) to the default run. The 28 finite calls yield 8,865 states and 41,219 edges with 294 substitution tests. The raw counterexample has a separate unbounded proof. [The optional native driver](companion/project.md) checks two declarations, three assignments to each, and twelve separately witnessed edges without adding a computation rule.

[Function-valued motives](../../proofs/agda/Wall1/FunIndex.md) includes 24 safe modules and [fun-index.mjs](fun-index.mjs). The finite checks cover 550 index trees, 356,400 readout comparisons, 515 binary words and 416 presentation tests. The [native probe](companion/fun-index.md) checks the point, a closed composite and a free index, including arity and hidden-pair controls. Run [fun-index.ps1](companion/fun-index.ps1) with the pinned repository or supply the same repository using `-OpenSeeds`.

[Transport and readout](../../proofs/agda/Wall1/Readout.md) includes 21 safe modules and [readout.mjs](readout.mjs). With at most six eliminators the bounded grammar gives 197 Unit results and 63,452 payload results, each with one of four sources. The [native probe](companion/readout.md) checks six constructor receipts against two Unit seeds, composition of assignments and independent positive controls. Run [readout.ps1](companion/readout.ps1) with the pinned repository or pass it via `-OpenSeeds` to the main runner.

[Joint selector tests](../../proofs/agda/Wall1/Coverage.md) add [coverage.mjs](coverage.mjs) to the default run. It checks 147 selector bodies against 885 input trees, all 16 single-selector panels and all 65,536 two-selector panels of retained positions. The [native probe](companion/coverage.md) checks direct and wrapped motives, the authenticated records after composition, and six selector implementations. Run [coverage.ps1](companion/coverage.ps1) with the pinned repository or as part of `-OpenSeeds`.

[Public reconstruction](../../proofs/agda/Wall1/Reflection.md) adds [reflect.mjs](reflect.mjs) to the default run. It tests 12,174 expressions at five substitutions of the later arguments. Two selector projections together admit 575 extra expressions. The [native probe](companion/reflect.md) checks whole functions, partial and complete calls, dependent receipts and the loss of a distinction after either projection. Run [reflect.ps1](companion/reflect.ps1) separately with the pinned repository or as part of `-OpenSeeds`.

[Return from a free argument](../../proofs/agda/Wall1/Return.md) adds [point-return.mjs](point-return.mjs) to the default replay. It checks the two interpretations on 2,090,918 trees, 160,000 ternary compositions and the three-tag lower bound. The [native probe](companion/point-return.md) compares calls on a supplied premise with the grants needed to implement it. Run [point-return.ps1](companion/point-return.ps1) separately or include it via `-OpenSeeds`.

[Authenticated transport](../../proofs/agda/Wall1/Transport.md) adds [transport.mjs](transport.mjs) to the default replay. It tests 677 ground trees, 1,446 open tree expressions and 33,856 ordered pairs of normal forms. The [native probe](companion/transport.md) checks two-step and three-step clients, substitutions into their evidence contexts, and all ten nonempty replacements of assumed transport functions by the recorded proof bodies. The [audit](companion/transport-audit.md) distinguishes judgmental congruence from the receipt interface. Run [transport.ps1](companion/transport.ps1) separately or include it via `-OpenSeeds`.

The [optional native checker exercise](companion/selector.md) is included in `-OpenSeeds`. To test fresh receivers too, invoke `./verification/paper1_two_regimes/companion/selector.ps1 -Repository $repo -Replay` from the project root with the companion checkout at `$repo`. A saved private instance reproduced both normalized answers and both substitution digests in all 74 cases. Saved publications alone cannot identify the earlier result.

**A certified end to debt discharge can be followed by open structural growth.** Starting from the three supplied acts, the bounded experiment advances after the owner-specific eliminator. In some runs different histories end with exactly the same executable tests. In others they disagree, even with the grammar held fixed. No run establishes the full blind spine or a halt at $M_{10}$.

This is a research implementation of [Paper 0 subsection 5.6](../../papers/foundations_reality.tex#L376) and [Paper 1, Technical Postscript 3a](../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L334). The [formal results](../../proofs/agda/Wall1/README.md) and the [machine-readable census](results.json) have different evidential roles. Agda checks the abstract theorems and the generated witnesses. Two finite programs check the histories. There is no verified translation from the full companion Rust kernel.

## The experiment in numbers

A history counts ordered choices of packages after the three founding acts, up to the first stop in the specified finite cone. A final basis records the set of installed declarations. Its profile records all currently executable observations, including derived ones. Counts are exact for these settings. They do not define probabilities.

| Grammar or control | Per-step budget | Scale $d$ | Maximal histories | Final bases | Final profiles |
|---|---:|---:|---:|---:|---:|
| Only the two prefix operations after repair | 5 | 5 | 2 | 1 | 1 |
| Prefix operations and free point constructors | 5 | 5 | 39,312 | 7 | 1 |
| Also allow free graph paths | 5 | 5 | 3,643,920 | 7 | 1 |
| Also observe motion using supplied univalence | 5 | 3 | 80 | 2 | 2 |
| Also allow regrouping components | 5 | 3 | 65 | 2 | 1 |
| Same, more permissive scale | 5 | 5 | 1,839,672 | 21 | 1 |
| Same grammar, larger budget | 7 | 1 | 2 | 1 | 1 |
| Same | 7 | 2 | 16 | 4 | 4 |
| Same | 7 | 3 | 156 | 3 | 1 |

The row with 1,839,672 histories traverses 2,049 distinct states. The two generic prefix operations arise separately in every history in this row, in either order. A one-loop graph appears strictly before a two-element table in 1,252,920 histories, and the reverse order occurs in 586,752. The post-run comparisons find no universal strict precedence among the seven tracked capabilities in this row. Equality of terminal profiles gives very little information about chronology. At $d=5$ every affordable positive gain suffices, so saturation is an expected control.

All 20 registered configurations include the unique first repair. For every one of the three budget-five threshold sweeps we also tested **all** nonnegative scales up to identical decisions. Each change occurs at some $d=c/g$ for positive integral observed gain $g$ and cost $c$. We include zero and every possible such ratio, even unreachable ones, and compress adjacent identical censuses. Rows start at the indicated inclusive breakpoint. In the direct graph language with motion, two terminal profiles occur throughout $3\le d<5$. Permitting component regrouping removes this split at budget five. It does not guarantee convergence at larger budgets.

## Why histories disagree

At budget seven and $d=2$, take the owner payment, then a package giving totals and two tags, then the empty type. A table of every width through eight is now available. Compare the following offers.

| Offer | Cost | New tests now | New tests if taken second | Sufficient second? |
|---|---:|---:|---:|---|
| One free loop | 4 | 6 | 5 | Yes |
| Two free loops sharing a base point | 6 | 3 | 2 | No |

Both can implement a nontrivial finite permutation around a loop. This single shared gain is counted once. Taking the one-loop offer first leaves the two-loop offer with $2\cdot2<6$. In the other order, $2\cdot5\ge4$ keeps the one-loop offer eligible. At $d=3$ the residual two-loop offer also clears the bar. A separate split at $d=2$ concerns whether the section operation participates in the early package supplying two tags. The four combinations occur. Varying the table bound from eight to six or twelve leaves this four-profile result intact. Adding extra finite separation tests changes the number of histories from 16 to 150. The observer matters.

[Convergence.agda](../../proofs/agda/Wall1/Convergence.agda) isolates the general condition. Assume persistent, decidable observations. Whenever a sufficient move at $H$ would add something still missing at a state $K$ covering $H$, require **some** sufficient move at $K$. Then induction on histories shows that every certified terminal profile above the start contains every reachable profile. Two terminating histories therefore agree. This theorem neither assumes termination nor proves it for unlimited search. Its two-offer counterexample shows that even commuting additions can violate the condition at a stricter threshold.

## The joint first step

At the founding boundary, the one-nullary presentation incurs the linked dependent elimination and computation question. Under opaque pointed interpretations the old uniform use fails the two-point separation test. The singleton response computes on the constructor. [Founding.agda](../../proofs/agda/Wall1/Founding.agda) proves its unique eligibility among independent extras and padded repairs, and recovers the same computation from the successor census. The proof requires the old opacity assumption and an independently available local repair. It would not exclude a genuinely different repair with no such decomposition.

After repair, at the singleton-only basis, each prefix operation adds one generic service. Combining the two adds two. Their costs are 4 and 3. [JointStep.agda](../../proofs/agda/Wall1/JointStep.agda) proves that if joint gain is subadditive and joint cost is superadditive, any sufficient pair has a sufficient member under a common linear threshold. Hence **no choice of that threshold alone makes this pair prime here**.

We also counted the uniform substitution compiler as a separate service in one sensitivity test. [SubstitutionObjects.agda](../../proofs/agda/Wall1/SubstitutionObjects.agda) proves that the two operations construct this compiler and that the compiler with unit recovers both. This extra weighting raises the joint score to three. At budget seven the joint package clears the threshold while neither separate operation does precisely for $7/3\le d<3$. At $d=5/2$ it enters a five-way first open choice. Seven of 52 maximal histories take it immediately. Removing this additional test gives zero of 29. Neither result forces the package. The empty type costs one and remains an eligible competitor throughout that interval. This intervention deliberately tests a valued conjunction and supplies no independent reason to value it.

## What is generated

[The input](b3.json) normalizes the three supplied declarations $\mathcal U_0:\mathcal U_1$, $1:\mathcal U_0$, $\star:1$. The optional original-source check pins the archived one-nullary source receipt and compares its frame shape and level. This file contains no next-act table. The rules below and the decision to admit a fresh computational head are **experimental inputs**.

[generate.mjs](generate.mjs) builds a finite vocabulary from the budget and the boundary. It generates every nonempty package of distinct normalized atoms whose additive cost fits. The vocabulary of primitive schemas is fixed within a run. Each state recomputes what can be used and which services follow by closure. The only newly inherited obligations in this fragment are the eliminator contracts, settled on publication for every fresh schema. It does not infer new arbitrary semantic clients.

| Code | Meaning | Cost |
|---|---|---:|
| `E` | Complete the old owner's elimination and linked constructor computation | 1 |
| `D0`, `D1` | Represent substitutions from each proper prefix of a generic small two-entry display. These are dependent totals and sections | formation + introduction + one observation per omitted coordinate |
| `F` followed by $n$ | $n$ nullary constructors with finite case analysis, including zero constructors | $1+n$ |
| `T` with an arity list | Free one-sorted inductive algebra with recursive arguments, dependent induction and constructor computations | $1+\sum_i(1+r_i)$ |
| `G` with ranks | Optional free graph, a disjoint collection of bouquets of loops | $1+\sum_i(1+2r_i)$ |

Constructor labels and order are immaterial. Leafless recursive signatures collapse to the empty carrier, as every finite constructor tree must have a leaf. Marked recursive interfaces with different arity multisets remain distinct. Graphs have unmarked vertices and edges. The algorithm enumerates finite directed edge multisets, contracts a spanning forest and keeps the sorted list of component cycle ranks. These canonical bouquets themselves fit within the raw cost limit. Zero-rank-only graphs give finite tables. Raw edge identities are absent from this experiment. The numerical cost is a convention on normal forms, not measured running time or a proven minimum description length.

[model.mjs](model.mjs) computes $J(H)$ under the following public observation conventions.

* The singleton code is already present. A local owner payment adds no generic service. Each generic prefix API, marked free inductive API and normalized graph service is one test. Every newly available finite table width is one test, whether primitive or derived. A table supports exhaustive cases. For totals, enumerate indexed pairs. For sections, enumerate tuples. Iterate to closure using only available base sizes and fiber sizes. The width cap includes intermediates. The optional separation control also counts each external label set with a split injection into some represented finite table.
* The graph regrouping control permits decomposition into components using empty and unit fibers and reassembly by represented finite sums. [Components.agda](../../proofs/agda/Wall1/Components.agda) proves the general construction for an accessible decomposition with decidable component labels. The program observes only graph questions within its own budget. It does not implement arbitrary homotopy equivalence checking.
* The motion control uses univalence to assign a permutation to a loop. It records one existential test for a moving finite label. The first table of width at least two must involve a directly available width at least two, since zero and one are closed under the available finite operations. A direct graph and such a table suffice. This assumes a universe-valued family rule. The generated positive replay verifies the repaired fixed-jet contract using the reader jet as an **external control**. Neither that jet nor univalence was discovered by the selector.
* The gain is $G_H(x)=J(H\oplus x)\setminus J(H)$. After a complete census, live debt requires full payment with all paid clauses connected. A clear ledger requires $G_H(x)\ne\varnothing$ and $d|G_H(x)|\ge c(x)$. Unknowns block certification. An infeasible debt blocks progress and never counts as a halt. For both regimes a sufficient proper subpackage disqualifies the package. On open stages a prime competitor wins by gain inclusion and weakly smaller cost, with one strict improvement. Otherwise both survive. Proper parts are entire independently publishable atoms or bundles in this experiment.
* [explore.mjs](explore.mjs) visits all eligible edges, memoizing installed bases and counting histories with exact integers. Termination here follows from the fixed finite vocabulary and strict addition. [assess.mjs](assess.mjs) reads the resulting graph afterwards. It cannot influence eligibility. A fork with disjoint reachable terminal profiles is counted as unjoinable. Failure of an immediate commuting square alone is insufficient.

## When can a finite table move?

[The comparison diagnostic](comparisons.mjs) runs after selection. It verifies each census digest and counts the first transaction that supplies an unmarked table of width at least two and the first that supplies a graph of positive cycle rank. The initial owner repair counts as transaction one. A bundle can supply both in the same transaction.

All 39,312 histories in `ordinary` supply the table and none supplies a graph. In `full-budget-5` the table appears first in 1,097,208 histories and the graph first in 742,464. Fixing every entry pointwise forbids this moving self-equivalence. This control changes only which symmetries the diagnostic observes. The [path investigation](../../proofs/agda/Wall1/Paths.md) explains the extra conditions under which an action would require internal paths.

Run `node verification/paper1_two_regimes/comparisons.mjs --json` from the repository root. Each histogram key gives the first table and graph transaction numbers in that order. Zero indicates absence throughout that history.

## Two structural bounds

[SetBarrier.agda](../../proofs/agda/Wall1/SetBarrier.agda) proves that small set seeds, dependent sums and products, path types, well-founded trees with set labels and arbitrary small branching, and equivalent replacements preserve sethood. Every base loop then acts trivially, including on an externally chosen family. This excludes the twisted circle at **any depth** in that interpretation. Forming path types alone cannot introduce the required new paths. The small universe classifier stays external.

[Horizon.agda](../../proofs/agda/Wall1/Horizon.agda) gives a different result at the upper end. Suppose all small $m$-types with all maps are public, for finite $m\ge1$. These models already support the reader jet, a moving double cover and ordinary dependent constructions. Ask for a single public base and family realizing arbitrary indexed equivalences as transport between two poles. Translations on $K(\mathbb Z,m)$ recover their index by evaluation at zero. An answer within the old bound would make this index a retract of a path space of an $m$-type, contradicting its exact truncation level. Adjoining one formation rule on old inputs, $(m+1)$-truncated suspension, suffices. The whole extension stays in the original universe.

This is a strict gain relative to each specified model. The operation is already available with unrestricted suspensions and univalence. Moreover, indexing the comparison by all moved states of arbitrary paid twists is as strong as indexing by arbitrary pointed types. A twist times a pointed type contains that type as a retract of the moved states. Mentioning transport therefore gives no evidence of first activation at $M_{10}$. Determining whether the actual history exports the comparison, whether the operation is prime and what burden to assign remain open.

## Public resistance on a triangle

[resistance.mjs](resistance.mjs) is a separate finite experiment. It leaves the founding census and its results file unchanged. For each assignment of bit translations to three links it enumerates reachable link states, tests recodings, and counts complete interleavings under two protocols. In the coupled protocol each assignment has 2,197 states, 8,112 transitions, 2,028 restrictions and 2,028 openings of peer options, regardless of whether a round trip flips a bit. Independent ports have no cross-influence under either loop action.

Run `node verification/paper1_two_regimes/resistance.mjs --json` from the repository root for the counts and an explicit trace. See [the research report](../../proofs/agda/Wall1/Commitment.md) for the protocol, stronger global-section test, proofs and interpretation.

## Reconciliation of marked interfaces

Run `node verification/paper1_two_regimes/reconciliation.mjs --json` for the [independent orbit census](reconciliation.mjs). It enumerates bijections between two sets of one to seven positions for every possible number of distinct labelled private marks on either side. It also checks a shared-mark control at each size. Graph traversal uses independent permutations fixing each side's own marks. The program separately verifies that exactly the same classes are recovered by recording which left marks coincide with which right marks.

The 210 cases cover 363,752 matching instances, counting a matching once in each case in which it occurs. The [proof and counting formula](../../proofs/agda/Wall1/Reconciliation.md) explain why either unmarked side gives just one class and two privately marked sites can distinguish more. The census is independent of the founding history search.

## Occlusion and fixed proposals

Run `node verification/paper1_two_regimes/occlusion.mjs --json` for the [finite authorization check](occlusion.mjs). For two to four positions it enumerates one or two ordered public queries, with repetitions, over every bijection and every partition of the possible target marks for each query. It computes target recoding orbits independently of the graph, then compares direct verdicts with the [permission theorem](../../proofs/agda/Wall1/Occlusion.md). An additional test restricts source permutations to those fixing one mark.

The 130,910 query systems give 1,955,970 tests of nonempty policies. The experiment checks individual implications, the number of compatible rules, and whether both outcomes are forced. Queries are fixed when the hidden mark varies. Each has its own view and no other query's answer is automatically supplied to the verdict.

## Optional checks for sealing

[The study](../../proofs/agda/Wall1/Sealing.md) uses three local Agda modules in the default suite. The following command also checks a pinned archived equation and compiles [SealingWitness](companion/SealingWitness.agda) directly against the Agda source tree of the companion release.

```powershell
./verification/paper1_two_regimes/verify.ps1 -Source ../atomic-m1-integrated/docs/open_s0/source_adequacy/source.json -SealReceipt ../atomic-m1-integrated/docs/open_s0/fresh_head_admission/result.json -CoherenceDepth ../coherence-depth
```

Each parameter is optional. [sealing.mjs](sealing.mjs) checks the recorded receipt against its SHA-256, checks the declaration, uses, equation and seal linkage, and inspects raw syntax at 65 private depths. It does not rerun the Rust kernel. [check.ps1](companion/check.ps1) needs Git and the `agda` tree of [v0.1.2-lmcs-artifact](https://github.com/efficient-novelty/coherence-depth/tree/v0.1.2-lmcs-artifact) in the named local repository. It extracts the pinned Git tree into a new directory in `_build/paper1`, leaving the source checkout untouched. The upstream Cubical indexed-pattern warnings concern reduction on transported arguments. The conclusions here use propositional paths.

## Independent extension

[The research report](../../proofs/agda/Wall1/Amalgamation.md) separates context formation, execution and renewed eligibility. Seven local Agda modules and [the finite audit](amalgamation.mjs) run by default. To include the typed proof against the archived E-1 source, add `-Atomic ../atomic-m1-integrated` to the command above, or run it separately.

```powershell
./verification/paper1_two_regimes/companion/schema.ps1 -Repository ../atomic-m1-integrated
node verification/paper1_two_regimes/amalgamation.mjs --json
```

[SchemaAmalgamation](companion/SchemaAmalgamation.agda) uses the three files Schema2, KernelBridge and CountingLemmas from Agda tree `f29f95bde3e78140250ee395b5f5ab5bdc79bd74` at atomic-m1-integrated commit `2f7145be3ce89fa282378fb5fd59014fc309363a`. The script needs Git and Agda and extracts those files into a fresh directory in `_build/paper1`.

The audit reconstructs marginal decisions from the same observations and checks the stored census digest in each of the 20 runs. Of 38,802 forks with disjoint declarations, 34,797 permit both immediate orders. It separates exact or larger common bases from a shared terminal test profile and records individual rejection reasons in each direction. The JSON option returns per-run counts and examples. Counts sum over settings and reached bases, without weighting by the number of paths. A selectable package is a public proposal. The audit makes no inference about local execution of an already installed operation.

## Delivery and shared observations

[The delivery report](../../proofs/agda/Wall1/Delivery.md) distinguishes a joint record from a requirement to recover an old answer through the receiving interface. The default suite includes ten local safe Agda modules and [delivery.mjs](delivery.mjs). Run `node verification/paper1_two_regimes/delivery.mjs --json` for all counts, controls, orbits and examples. It checks 347,138 systems of overlap readings by inspecting 85,930,522 assignments, then tests a separate class of 331,997 lossless updates on pairs.

To check the open seeds directly, add `-OpenSeeds ../atomic-m1-integrated` to the suite command or run this standalone from the repository root.

```powershell
./verification/paper1_two_regimes/companion/open-seeds.ps1 -Repository ../atomic-m1-integrated
```

[The native probe](companion/open-seeds.rs) checks 11 substitutions, 22 native B3 returns, and 22 authenticated UPA-1 computation and transport pairs. The run includes the six ordered pairs from a three-variable context, exchanges, repeats and closure at Unit. The experimental checker reopens a package validated against its GF2 and BR-1 origin. This is a probe of existing authority, with no new production rule or history act.

The [offline script](companion/open-seeds.ps1) requires Git, tar, Rust 1.88.0, Agda 2.8.0 and cached crates and sparse-index records for the locked dependencies. It extracts commit `2f7145be3ce89fa282378fb5fd59014fc309363a` into a fresh ignored build directory. The UPA-1 proof source, manifest, lock and packet are additional files in the companion checkout, pinned by hash. The script prints the path to the full JSON receipt, checked against SHA-256 `9d4b76f9135ff406d1dddd65b8fcc4a66279a93f879c242159e32e77114cb6ea`. The Agda proofs use propositional equality. Equating them with the Rust verifier would require a separate adequacy proof.

## Receiver-only replay

[The receiver report](../../proofs/agda/Wall1/Receiver.md) distinguishes the seed, the delivered section, the audit evidence and the route. The default suite checks the four `Receiver*.agda` proofs and [receiver.mjs](receiver.mjs). The diagnostic exhausts the partitions of up to six histories. It checks 44,168 observation pairs against 8,509,544 storage choices in total. A second enumeration tests recovery for 42,324 combinations of substitution-uniform positions and arbitrary auxiliary partitions on two and three values.

The suite option `-OpenSeeds ../atomic-m1-integrated` checks eight proofs against LambdaUnit and runs all ten Rust probes in isolated builds. To run only the receiver diagnostics from the repository root, use

```powershell
node verification/paper1_two_regimes/receiver.mjs --json
./verification/paper1_two_regimes/companion/open-seeds.ps1 -Repository ../atomic-m1-integrated -Receiver
```

[receiver.rs](companion/receiver.rs) checks two typed substitutions that agree on every remaining field. It compares their answers, rejects crossed claims and replays the retained images after reopening. Three positive controls keep the old value in the second position, supply it separately or identify it with the existing value. For the varying motive, B3 checks the local term in the smaller telescope. UPA-1 checks the original computation and transport after substitution. The full `receiver.json` receipt must have SHA-256 `be51b9d94ca4286d598b380b9628bc10d626c2b900859a46f8f8b360cfc812ce`. The same toolchain and authority pins as the open-input probe apply.

## Comparison action

[The comparison report](../../proofs/agda/Wall1/Action.md) asks whether a client can need the action of a comparison even when the section and all its ordinary results agree. The default suite checks six `Action*.agda` modules and [action.mjs](action.mjs). The diagnostic checks every permutation on one through eight labels for actions of the cyclic groups of orders one through sixteen. It also checks generalized quaternion groups of orders 8, 16, 32 and 64, including all surjective output coordinates from two copies.

To inspect these counts and run the optional native probe independently, use

```powershell
node verification/paper1_two_regimes/action.mjs --json
./verification/paper1_two_regimes/companion/open-seeds.ps1 -Repository ../atomic-m1-integrated -Action
```

[action.rs](companion/action.rs) compares an actual UPA-1 computation with hypothetical comparison operands. B3 checks an identity-function test without a supplied element. Two checked substitutions vary only a comparison variable. The probe also matches a stock-checked client against the UPA-1 operand and computes one candidate application externally. The two checkers verify the premises separately. Neither verifies the composed conclusion through its tested entry point. The script pins `action.json` to SHA-256 `efa4c4511a4e856a1510559a190ba1e790ed42857163b12c381e88e6f35c662a` and uses the open-input probe's toolchain and authority pins.

## Composition

[The composition report](../../proofs/agda/Wall1/Composition.md) tests application of one independently authenticated operand. The default suite checks [CompositionScope](../../proofs/agda/Wall1/CompositionScope.agda), [CompositionSyntax](../../proofs/agda/Wall1/CompositionSyntax.agda) and [composition.mjs](composition.mjs). The census exhausts all nonempty families of observation partitions on one through four labeled rows. It compares common refinements, available Boolean gates and the smallest missing joint answer.

The optional `-OpenSeeds` run includes both additional commands below. To run the components directly from the repository root, use

```powershell
node verification/paper1_two_regimes/composition.mjs --json
./verification/paper1_two_regimes/companion/mixed.ps1 -Repository ../atomic-m1-integrated
./verification/paper1_two_regimes/companion/open-seeds.ps1 -Repository ../atomic-m1-integrated -Composition
```

[mixed.ps1](companion/mixed.ps1) extracts LambdaUnit from Agda tree `0f6274c475f2e5f5f6f447310f4135b68f67a991` of the native probe revision. It checks four composition proofs, the delayed-use proof, the computation routes proof, the reverse transport proof and the bare symmetry control with warnings treated as errors. [CompositionLocal](companion/CompositionLocal.agda) requires one premise at exactly the target context. [CompositionBridge](companion/CompositionBridge.agda) proves substitution with a fixed schema at all typed instances. [CompositionClient](companion/CompositionClient.agda) checks the three beta steps and deletion control. [CompositionDependent](companion/CompositionDependent.agda) checks the guarded dependent result.

[composition.rs](companion/composition.rs) verifies a stock function and the exact UPA-1 transport in a fresh world. Its two experimental profiles check the result independently or derive it from a checked open codomain. Nine certificates, six sets of substitution trials and sixteen negative or unresolved controls are included in `composition.json`. The script checks SHA-256 `fa5add2366183fb2f49cf9b4f5fad71bbd9ffe7d29063cfa5660b8e21a7b5179`. The runner extracts `open.dependent` from the saved file, replays it in a fresh process and compares the returned judgment with the exact request. The same Cargo and authority pins apply as for the open-input probe. With that build's Cargo environment, `--replay` on the probe accepts a single proof object on standard input, for example the `open.dependent` member of the receipt. The two original checkers are unchanged. No general translation from their decisions to Agda is claimed.

## Delayed use

[The handoff report](../../proofs/agda/Wall1/Handoff.md) compares a persistent Unit rule with a promised response to future inputs. The default suite runs three `Handoff*.agda` modules and [handoff.mjs](handoff.mjs). The census checks 3,495 substitution systems and observations, including every relabeling of three states. It compares direct enumeration of natural choices with normalization and splitting.

To run the census and the two optional checks independently, use

```powershell
node verification/paper1_two_regimes/handoff.mjs --json
./verification/paper1_two_regimes/companion/mixed.ps1 -Repository ../atomic-m1-integrated
./verification/paper1_two_regimes/companion/handoff.ps1 -Repository ../atomic-m1-integrated
```

[HandoffClient](companion/HandoffClient.agda) checks how the original section can be rebuilt after a typed substitution. The [native runner](companion/handoff.ps1) uses the Rust toolchain, offline cache and revision of the open-input probe. It copies the pinned CRP-1 sources into a fresh build and constructs a separate binary from the checker prefix and [handoff.rs](companion/handoff.rs). The saved state, later inputs, reconstructed evidence and independent comparison are produced by separate invocations. The public record and local verifier remain necessary. A separate fixed client premise names the old seed.

| File in the reported build directory | SHA-256 |
|---|---|
| `boundary.json`, archived CRP state before Functions | `9DC3F1EE7344995233CCA659BBE3393D3314D84C20A7180064B5C2D976381254` |
| `premise.json`, fixed client commitment | `E57B339727BA0B3F3062DA74E1C2A871008B9F3BD14F22F16B8700FF093E3D5B` |
| `handoff.json`, final report | `DD7B6F1575E1A3103B45C5FEB9B8EA3F0147F95C3946AA20C0D01B0B21802EB3` |

The runner compares direct and reopened evidence, checks six staged substitutions for the fixed premise, tests all 17 coherent CRP grant sets, exercises fourteen negative controls and checks three contextual programs at both an open variable and the Unit constructor. The suite includes both optional checks under `-OpenSeeds`.

## Open Unit comparisons

[The research report](../../proofs/agda/Wall1/Point.md) distinguishes substituting a whole judgment, keeping the exact evidence and constructing a new answer. The default suite checks four `Point*.agda` files and [point.mjs](point.mjs). The optional `-OpenSeeds` suite also runs [point.rs](companion/point.rs). To run the two experiments separately, use

```powershell
node verification/paper1_two_regimes/point.mjs --json
./verification/paper1_two_regimes/companion/handoff.ps1 -Repository ../atomic-m1-integrated -Point
```

The census compares direct search with the endpoint criterion on all 512 monotone assignments of subsets of three colors. Of 169 with an inhabited initial fiber, six fail the return computation. It also checks 558 instances of the equation for invertible changes of fiber.

The [native runner](companion/handoff.ps1) uses the same pinned CRP-1 checkout as the delayed-use experiment at `2f7145be3ce89fa282378fb5fd59014fc309363a`. It reopens the four grants for contextual Unit use and tests three substitutions, six changes of expected type, six changes of continuation input and a constructor transport control. Adding only Functions enables a return by a small arrow. The public permission changes while the backend stays fixed.

| File in the reported build directory | SHA-256 |
|---|---|
| `point-boundary.json`, reopened state before Functions | `CEFCA9FE271840F841B801378D98D200F6C12CF321C270748172029FACED173A` |
| `point.json`, final report | `DBAE4C36E675CC75D7BA1D338C7FB996D969C3B7412AF4E958F348068CD22FCB` |

## Preserving a dependent input

[The research report](../../proofs/agda/Wall1/Suffix.md) distinguishes retaining a witness at its own index, returning it to the constructor and extending arbitrary dependent clients of the point. The default suite checks six `Suffix*.agda` modules and [suffix.mjs](suffix.mjs). The optional `-OpenSeeds` run also checks [suffix.rs](companion/suffix.rs). Run the experiments separately with

```powershell
node verification/paper1_two_regimes/suffix.mjs --json
./verification/paper1_two_regimes/companion/handoff.ps1 -Repository ../atomic-m1-integrated -Suffix
```

The census compares full-environment search with the greatest old element criterion for all 512 families of the previous palette. A return exists for 164, every dependent point client extends for 20, and 12 of those have changing fibers. It also checks 178 comparisons after exchanging the two colors.

The [native runner](companion/handoff.ps1) reopens the same pinned four-grant state used above. The evidence for the original use and its linked commitments agrees before and after adding Functions. The extra grant permits both product implementations. The equation at the function carrier and ordinary function beta pass separately. CRP-1 lacks a direct certificate for the composite application equation. The probe separately verifies the typed specialization of the carrier transport and both endpoint conversions.

| File in the reported build directory | SHA-256 |
|---|---|
| `suffix-boundary.json`, reopened state before Functions | `CEFCA9FE271840F841B801378D98D200F6C12CF321C270748172029FACED173A` |
| `suffix.json`, final report | `6C85479074986CD62C46F7F347E0E623D6E1BF748BACEB37182A1E43DC71048B` |

## Projection choice

[The research report](../../proofs/agda/Wall1/Choice.md) compares two precommitted client substitutions, their external replay, a common evaluator and the exact representation of its responses. Four `Choice*.agda` files and [choice.mjs](choice.mjs) run by default. The `-Source` option also runs [choice-source.mjs](choice-source.mjs), and `-OpenSeeds` includes the [native probe](companion/choice.rs).

```powershell
node verification/paper1_two_regimes/choice.mjs --json
node verification/paper1_two_regimes/choice-source.mjs ../atomic-m1-integrated/docs/open_s0/source_adequacy/source.json
./verification/paper1_two_regimes/companion/handoff.ps1 -Repository ../atomic-m1-integrated -Choice
```

The census compares two exhaustive counts of monotone evaluators on the two-slot model. Of 3,342 completions, 100 respect the color exchange and one introduces no new individual action. The structural audit checks the original parameters, Use port and linked Compute premise and equation. It also checks reordered family records and rejects thirteen in-memory mutations. The full suite pins the original bytes separately.

The [native runner](companion/handoff.ps1) uses the same four grants and revision as the previous two probes. Four processes issue the earlier records, supply five later assignments, reopen and replay, then compare against direct execution. The experiment checks 30 substitution triangles and 30 further constant-motive images. The earlier commitments are additional client data. The published state does not record the choice of projection.

| File in the reported build directory | SHA-256 |
|---|---|
| `choice-boundary.json`, reopened state before Functions | `CEFCA9FE271840F841B801378D98D200F6C12CF321C270748172029FACED173A` |
| `choice-commitments.json`, the two client assignments | `E82EF1502E735E9DD6ADCAE957EB309548E464AEA964092B8CCDA2BCC74E31E1` |
| `choice.json`, final report | `0B0ACC792170571F3D5BE2C4481A891DFD378CB1A9C69DC483F6C0080135DF66` |

## Idempotent substitutions

[The report](../../proofs/agda/Wall1/Image.md) explains seven `Image*.agda` proofs, the [bounded enumeration](image.mjs) and the [CRP-1 comparison tests](companion/image.rs). The proofs and enumeration run by default. The `-OpenSeeds` option includes the Rust tests. To run the two experiments separately, use

```powershell
node verification/paper1_two_regimes/image.mjs
./verification/paper1_two_regimes/companion/handoff.ps1 -Repository ../atomic-m1-integrated -Image
```

Each of three variables has 100 possible normal images with at most two calls. Of the million simultaneous substitutions, 557 are idempotent modulo constructor computation. The script checks both splitting equations and every renaming, including the 138 cases missed by retaining only literally fixed names.

The [native runner](companion/handoff.ps1) uses the same pinned sources as the projection test. It reopens the four-grant state, checks typed substitutions, compares the constant and generic families and separates direct computation from a pair of authenticated steps. The report contains the positive bridges, comparison refusals and the additional dependent transport test. No further rule is published.

| File in the reported build directory | SHA-256 |
|---|---|
| `image-boundary.json`, reopened state before Functions | `CEFCA9FE271840F841B801378D98D200F6C12CF321C270748172029FACED173A` |
| `image.json`, final report | `CCC0A45153B14D54576F6DB3B8379C97B4713C94C916444F9C2F935E603AF3F3` |

## Computation routes

[The report](../../proofs/agda/Wall1/Routes.md) compares both orders of contraction for one nested Unit application. The default suite runs five `Routes*.agda` modules and [routes.mjs](routes.mjs). The `-OpenSeeds` option also runs the [typed proof](companion/RoutesClient.agda) against the pinned LambdaUnit source and the [native CRP-1 probe](companion/routes.rs). To run the three experiments separately, use

```powershell
node verification/paper1_two_regimes/routes.mjs
./verification/paper1_two_regimes/companion/mixed.ps1 -Repository ../atomic-m1-integrated
./verification/paper1_two_regimes/companion/handoff.ps1 -Repository ../atomic-m1-integrated -Routes
```

The finite checks enumerate 17,066 marked inputs on one through four seed states, and all 256 bit-valued squares, including irreversible edges. The native test reopens the same four grants as the image probe. It verifies four local uses of three distinct instances. It separately checks explicit substitution into the predicate, composition at the exact intermediate type, an ordinary constant predicate, naming and inlining the seed, and refusals. The extra composition check is experimental. No new inference rule is installed.

[Reverse transport](../../proofs/agda/Wall1/Reverse.md) adds two default Agda proofs. The same `-Routes` invocation records `reversal` in `routes.json`. It checks the reversed request, the identity before and after adding Functions to a separate copy, the refusal of direct stock retyping, the typed substitution and both endpoint bridges. The [mixed proof](companion/ReverseClient.agda) checks the composite programs and beta steps under substitution. Run it with `./verification/paper1_two_regimes/companion/mixed.ps1 -Repository ../atomic-m1-integrated`.

| File in the reported build directory | SHA-256 |
|---|---|
| `routes-boundary.json`, reopened state before Functions | `CEFCA9FE271840F841B801378D98D200F6C12CF321C270748172029FACED173A` |
| `routes.json`, final report | `E3CDF00FE3AB35425F2CB3F3B8E774BAD7CCC5CAD19FD5F00F81E3EEE701DDDF` |

## Multi-site client origin

[The investigation](../../proofs/agda/Wall1/Origin.md) tests the handoff, compares competing reverse implementations and looks for a common origin of public distinctions. The default suite checks nine `Origin*.agda` modules and [origin.mjs](origin.mjs). The optional `-OpenSeeds` run adds [OriginClient](companion/OriginClient.agda) to the pinned mixed checks. For the two diagnostics separately, run

```powershell
node verification/paper1_two_regimes/origin.mjs
./verification/paper1_two_regimes/companion/mixed.ps1 -Repository ../atomic-m1-integrated
```

* Of the 15 equivalence relations on the four presentation pairs, eight force the chosen crossed request. Counting separately per relation gives 29 invariant policies accepting all direct matches. Simultaneous flip allows two policies. Independent flips force the universal policy.
* Of 256 admission tables for marked two-element comparisons, four are invariant under independent recodings. Three are everywhere available, including two that retain only one comparison class. Only the universal policy is both available and blind to the receiver's mark.
* The 4,096 loopless directed graphs on four labeled slots give 531,441 combinations of a graph and a subset of its edges granted reverse. In 490,683 combinations every original edge has a return. This coincides exactly with reachability within each undirected component. The minimum numbers of individual grants are zero, one, two and three for 1,688, 1,650, 630 and 128 graphs respectively. No prices are assigned to inference schemas.

These enumerations concern the finite models. The LambdaUnit extension checks evidence chains and later inputs. It installs no reverse rule in the native checker.

## Retention and open selection

[The report](../../proofs/agda/Wall1/Retain.md) pairs a fixed replay test with an application of the unchanged open selector. The default run includes five `Retain*.agda` modules and [retain.mjs](retain.mjs). The existing `-Atomic` option also runs [retain-archive.mjs](retain-archive.mjs) against the V22 files. For the two checks alone, run from the repository root

```powershell
node verification/paper1_two_regimes/retain.mjs
node verification/paper1_two_regimes/retain-archive.mjs ../atomic-m1-integrated
```

The archive check pins these files in `docs/open_s0/route_descent_v22/` by SHA-256.

| File | Digest |
|---|---|
| `fixtures.json` | `D6A02C3DABD84DF15E022CF8DC65CA7F8123C6A6DFA268A0D329480D4E10F9B2` |
| `finite.json` | `269CEE9BA3D6FE22D5B63392B8C25A0C31DAFCEB0FEB18FF33957F0E9AA4D004` |

It checks two elementary certificates, three refusals, the two future partitions, the fixed call and 62 bounded oriented routes. These are conditional contract variants. The checker does not authenticate a historical extension adding swap.

The separate post-seal experiment imports `sieve` from [model.mjs](model.mjs). Each command is an atomic offer with one unit of cost at scale one unless otherwise stated. It enumerates all 24 permutations and all 256 deterministic tables. The eight winning permutations have one gain profile, two conjugacy classes under the old private changes and four assignments of marks. Counting one test per reading orbit instead gives sixteen winners. The controls vary cost, permitted commands and an unrelated competitor. The script also checks the schema fields across the 20 original configurations. The four-state cone does not modify those configurations or their receipts.

## Covariant integration and the founding boundary

[The report](../../proofs/agda/Wall1/Covariant.md) connects the eight `Covariant*.agda` modules to [covariant.mjs](covariant.mjs). The default runner includes this check. To see the histogram for each of the 20 registered configurations, run

```powershell
node verification/paper1_two_regimes/covariant.mjs --detail
```

The script checks 24 commands against four old automorphisms and finds two orbits of four winners. Public nested cases on both coordinates remove every fresh reading. It then replays the original census using the existing selector and checks every digest and history count. Distances count open steps after the unique Unit payment. `Infinity` counts histories reaching a relative halt without the requested width. The query about a width runs after selection. A finite table may be derived by a service or supplied directly.

The extra budget-seven sensitivity check tests all first-step breakpoints of cost divided by gain at observation bounds 6, 8 and 12. It uses integer products and runs the complete histories at scale 7/8. These additional configurations leave the archived manifest unchanged. The script checks the finite models. It does not determine which operations on an opaque carrier are publicly authorized.

## Opaque access

[OpaqueAccess](../../proofs/agda/Wall1/OpaqueAccess.agda) belongs to the default run. The optional `-CoherenceDepth` check also runs [SealingWitness.Policy](companion/SealingWitness.agda) against the pinned raw admissibility record. [The access note](../../proofs/agda/Wall1/Opaque.md) distinguishes the record test from the uniform reader theorem and gives both stand-alone commands.

## Reproduction and trust boundary

From the repository root, with Node.js 24, Agda 2.8.0 and registered `cubical-0.9`, run

```powershell
./verification/paper1_two_regimes/verify.ps1
```

Optionally supply `-Source ../atomic-m1-integrated/docs/open_s0/source_adequacy/source.json` for the pinned companion check. The proof and census suite is self-contained apart from the indicated tools and Cubical library.

For just the numerical checks and to inspect the two futures of a common state, run

```powershell
Set-Location verification/paper1_two_regimes
node --test test.mjs
node run.mjs
node trace.mjs cost-7-scale-2 E D0+F2 F0
node trace.mjs cost-7-scale-2 E D0+F2 F0 'G(1)'
node trace.mjs cost-7-scale-2 E D0+F2 F0 'G(2)'
```

Set `SHOW_ALL=1` in the environment to display insufficient offers. The default run compares with [results.json](results.json). Only `--write` replaces the receipt. `--emit` writes `_build/paper1/Replay.agda` relative to the repository root. [emit.mjs](emit.mjs) constructs checkable Agda declarations and open computation equations for all 44 normalized schemas through budget eight, with 66 additional graph-and-table payment checks. The independent breadth-first audit recomputes the normalized catalog, bundle prices, finite closure, selection and every eligible edge in the 20 configurations. It uses the same declared mathematical conventions. The cross-check does not prove that those conventions exhaust the actual executable judgments of a larger calculus.

The central unresolved question is which public tests and free extensions follow from the founding history itself. None of the histories independently derives a universe of higher inductive types, modalities, a jet or the full printed spine. All halts are relative to a declared cone.
