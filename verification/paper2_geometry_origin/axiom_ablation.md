# Which part of “two” survives a change of formulation?

Stream A · A22 · 19 December 2026 · [Paper 0](../../papers/foundations_reality.tex) · [Agda](../../proofs/agda/RecordGeometry/AxiomAblation.agda) · [Exact enumeration](verify_axiom_ablation.py) · [Campaign evidence](campaign_bridges.md)

## 1. Fix what must be explained

Paper 0 distinguishes a **completed record** from a **rule governing the next step**. At finite resolution a completed record has a nonempty support X of possible labels and a mark $a\in X$. The reader knows the candidate alphabet Ω. For every event B the reader can ask whether B meets X and whether it contains a. Restriction to earlier records must preserve support images and marks. A single missing answer at depth one already refutes a decoder advertised for all finite histories.

The proposed Law of Form adds coherent witnesses, invariance, determinate execution of complete instructions and local compatibility. The proposed Law of Becoming requires an actualized step to be admissible, sufficient, prime and unbeaten, with consequences for later choices. **It does not promise an event, a tie-breaker or continued growth.** See the principles in [the source](../../papers/foundations_reality.tex) around lines 541 and 670 and the scope discussion around 912. Finite prices below implement a test instance. Paper 0 does not identify selection with minimizing a universal numerical bill.

Use three distinct criteria.

1. **Loss of information.** Forget a field. Can two legal records with the same remainder disagree on a required answer? For a finite exhaustive model this is equivalent to failure of a decoder. A decoder exists exactly when every fiber is constant.
2. **Failure of an invariant policy.** Specify allowed input transformations, their action on outputs and the eligible set. Can one select an eligible output equivariantly for every input in scope?
3. **Independence of a bridge.** Hold the stated base hypotheses fixed and exhibit admissible extensions that disagree on the proposed conclusion. A conditional implication, a failing sufficient condition or an absent derivation alone does not do this. The [evidence table](campaign_bridges.md) keeps these levels separate.

## 2. Four rivals

### Coherence alone

For the same support {0,1} and two identical eligible offers, let one history record 0 and another record 1. The singleton event {1} separates them. A catalogue of both histories has no answer to which was marked without a further index. This is Agda's **form-loss**. Branch-relative accounts can give an index or change the question. Neither their consistency nor their ontology is refuted. A singleton support already determines the mark at a completed step.

### Selection alone

The same mark 0 can accompany support {0} or {0,1}. The possibility of 1 differs (**mark-loss**). Independently, put two local clients in charge of the same immutable slot. Each can fill it once. Their cost vectors are (0,1) and (1,0), with a local budget of one. Each locally unique cheapest answer can be written and no single bit extends both (**no-merge**). A reconciliation protocol could defer one write, choose a total order or treat the receipts as provisional. That changes the premise that both are final in the same sense. The counterexample tests a weakened local rule. Paper 0's own notion of qualification already presupposes admissibility.

### One deterministic extremal rule

Take two distinct adequate, prime, equally priced repairs and a third redundant bundle. With no available unit neither repair suffices under the budget. With one unit both qualify. The conditional test permits waiting and either licensed mark. If a complete pre-choice input x is unchanged by an allowed swap g exchanging the two repairs, an equivariant deterministic resolver would satisfy
$$
 f(x)=f(gx)=g f(x).
$$
Neither repair is fixed. Agda proves **stabilizer**, **no-total**, the oriented control **oriented** and the separate permission checks **open-valid** and **no-unlicensed**.

**Sharp criterion.** For a finite group acting on a finite input set and covariantly on eligible output sets, an equivariant selector exists exactly when each orbit representative has an eligible output fixed by its entire stabilizer. Necessity is the displayed identity. For sufficiency choose one such y per representative x and set $f(gx)=gy$. If $gx=hx$, then $h^{-1}g$ fixes x and hence y, so the output is well-defined. Require nonempty eligibility for totality, or restrict the domain to live offers.

Three controls matter. A third tied option fixed by the swap can win. An inherited orientation that transforms with the labels can distinguish the binary alternatives. If the two alternatives are identified in the public quotient, choosing their orbit answers the coarser question. A tie in cost alone is insufficient for the obstruction. Returning both eligible options is also equivariant.

**One successful rival encoding.** A single two-bit symbol (both possible?, actual bit) encodes all four completed binary registers. Relabelling flips only the second bit. Agda proves **roundtrip** and **natural-pack** under the binary swap. More generally use one object $(X,a)$ with pushforward $(f[X],f(a))$. A single transition relation can return exactly the pairs satisfying a conjoined coherence and eligibility test. These moves preserve both answers and leave the occurrence of a particular tied successor unsettled. Counting symbols, sentences or relation signs cannot establish the number of primitive laws.

### A third law or a third question?

With fixed X={0,1} and mark 0, the eligible set can be {0} or {0,1}. Asking whether 1 qualified separates those records (**no-eligible-decoder**). If the recorded prefix already determines all offers, obligations and comparisons, eligibility can be recomputed and the pair is sufficient again. A question is additional only relative to the information retained.

For pre-choice probabilities, invariance under every permutation of an unmarked finite transitive tie forces equal weights by normalization. A swap of just the first two of three options instead permits both (1/3,1/3,1/3) and (1/4,1/4,1/2). Both allow the same support, eligibility and realized first option. Under arbitrary merging, uniform weights on each bare alphabet cannot be coherent, since collapsing two of three gives 2/3 on one of two labels. Carrying fine multiplicities supplies extra structure. For a completed pointed register even the Dirac measure at its mark is natural, but describes the recorded outcome. None of these arguments produces a particular draw. See also [NaturalProbability](../../proofs/agda/SelectionDepth/NaturalProbability.agda).

A serialized global tick can be added to two commuting updates without changing the terminal public log. If intermediate order is observable, the two serializations instead answer a new question. Dimension is likewise absent from the bare register. Attaching a dimension label is a conservative expansion until it constrains a test. The direction-only contrast in Target A supplies such a test. These observations concern the record interface, without asserting that arbitrary clocks or dimensions satisfy all physical bridge assumptions.

## 3. Extending the monotone question theorem

Paper 0 treats normalized monotone event questions for $(X,a)$ and subset reports for $(X,E,a)$. Combining the two gives a useful further check. **Independent eligibility yields five monotone questions in exactly three information classes.** The same argument covers any finite nested sequence.

Let $S_0=\{a\}\subseteq S_1\subseteq\cdots\subseteq S_d=X$, allowing equality and every finite such register. Require a Boolean answer on events, false on the empty event and true on X, monotone in event inclusion. Demand compatibility with pullback of events along every surjection of supports that pushes each layer to its image. All events on Ω are evaluated after restriction to X. No layer is supplied to the decoder separately.

For any proper nonempty event, push forward along its indicator to two labels. This is a surjection. Each nested layer maps either to the side of the mark or to both sides. Thus the first layer meeting the opposite side and the side containing the mark determine the entire binary register. Including the empty and full endpoints gives $2d+2$ types. For $d=2$ the order is

| Event type | Meets X | Meets E | Contains a | Covers E | Covers X |
|---|---:|---:|---:|---:|---:|
| Empty | 0 | 0 | 0 | 0 | 0 |
| Outside E only, nonempty | 1 | 0 | 0 | 0 | 0 |
| Meets E, misses a | 1 | 1 | 0 | 0 | 0 |
| Has a, misses some E | 1 | 1 | 1 | 0 | 0 |
| Covers E, misses some X | 1 | 1 | 1 | 1 | 0 |
| Full | 1 | 1 | 1 | 1 | 1 |

All adjacent comparisons really occur. Choose a mark and two new points in each successive layer. Grow the event by adding one point per layer from outermost inward, then the mark, then the remaining points from innermost outward. This single chain traverses all types. Hence monotonicity forces a single threshold between successive types. Conversely every threshold is one of the tests “meets $S_i$” or “covers $S_i$”, which commute with pullback by the direct-image condition. At the singleton these coincide. This gives exactly $2d+1$ questions.

“Covers” and “meets” at the same layer recover one another by negating the answer on the complementary event. Each layer is recovered from its singleton membership answers. To separate an intermediate layer, keep all lower layers equal to {0} and all upper ones equal to {0,1}, varying only the layer in question between these sets. For the top layer vary support on fixed Ω. For the bottom layer vary the mark inside a common two-point set. Thus every one of the **$d+1$ classes** is indispensable for the enriched target. The result concerns unrestricted nested registers, not a subfamily whose layers are linked by a known computation.

**Verification boundary.** Agda **threshold** proves the exhaustive four-interior-bit step for d=2 given monotonicity. The indicator reduction, general proof and interpretation above are analytic. Python independently constructs all nested registers on four candidate labels for d=1 through 4, including variable supports, generates monotonicity constraints from single-label enlargements and groups answers by identical observational partitions. Register counts were 32, 108, 256 and 500. Question counts were 3, 5, 7 and 9. Recovery classes were 2, 3, 4 and 5. These are counts for a specified report convention. The bridge from reports to explanatory roles remains an additional argument.

## 4. B21 audit and a cheaper peer

The specified two-fault local scrub test and the stale-ack examples replayed successfully. Peer-assisted correction in Part 2 of [the probe](../probes_b/peer_cut_scrub_and_stale_ack_probe.py) is printed as a full backup result. Part 2 computes the collision buckets, without actually decoding each trial from a backup. Here is a smaller, executable replacement control.

For the same six profiles encoded as four even-parity cells, a single flip reaches one of eight odd words. With equiprobable profile and flipped cell, a blind decoder gets at most 8 of 24 exact matches, attainable by one guess per bucket. Different priors change that average. One bucket has four possible originals, so a reliable peer label must have at least four values even given the corrupted word. Pair every even word w with its bitwise complement. There are four pairs. Keep the pair index in **two trusted peer bits**. Within a pair the distance is four, so at most one member is within distance one of the received word. The script reconstructs all 24 flipped and six clean cases and rejects all binary peer labellings. Joint storage is **4+2=6** for this code. A full standalone backup still takes three peer bits. The two-bit peer needs the local word. The local six-cell code can withstand a flip in any cell without a peer. These fault models have different trust assumptions. The 2×2 matrix charges storage used by the recovery path, which can differ from storage provisioned.

For acknowledgements carrying only a tag, assume every age from 1 through D can still arrive, a current acknowledgement must be accepted and there is no other source of freshness. Each consecutive block of D+1 generations needs distinct tags. Otherwise at the later generation the identical acknowledgement must be both accepted and rejected. Cycling D+1 labels suffices. Thus $\lceil\log_2(D+1)\rceil$ bits are sharp even beyond binary-counter policies. If only ages 1 and 3 can arrive, alternating two tags works despite a maximal delay of three. Repeated resets, loss of the local generation, and forged acknowledgements are outside this model. B21 Agda checks particular natural-number epochs. Its Python checks power-of-two counters for D=1 through 7.

~~~powershell
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/AxiomAblation.agda
if ($LASTEXITCODE) { throw 'A22 Agda failed' }
python -B -X utf8 verification/paper2_geometry_origin/verify_axiom_ablation.py
if ($LASTEXITCODE) { throw 'A22 ablation failed' }
~~~
