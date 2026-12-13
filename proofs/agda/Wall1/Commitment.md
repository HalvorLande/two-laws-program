# Commitment, public resistance and the first moving loop

Research report on priorities 1 and 2 of the [Wall 1 investigation](README.md). The starting points are [Paper 0 on commitment](../../../papers/foundations_reality.tex#L338), [Paper 2 on the redundancy of flat horizons, v1.2.0](https://github.com/HalvorLande/two-laws-program/blob/v1.2.0/papers/paper_2_the_great_occlusion.tex#L99) and [Paper 5 on public resistance](../../../papers/paper_5_compression_is_not_a_witness.tex#L146). The [previous study](Paths.md) considered the representation of comparisons by paths.

**Reciprocal, irreversible constraints can operate with trivial holonomy.** Even the number of alternatives open to one site can depend on another site's choice. Every permitted round trip of the shared record can still return it unchanged. The converse fails too. A system may have a moving loop on its transmitted data and no influence on another site's permissions.

The qualification matters. Calling two contexts redundant can mean that their common information can be expressed in one coordinate system. It can also mean that one actual context can replace both, including their private data and separate powers to act. The first property does not entail the second. A theorem below gives precise hypotheses for a reduction to one chart.

## 1. Two experiments with different variables held fixed

| Question | Held fixed | Varied | Observable |
|---|---|---|---|
| Can one commitment constrain another site? | Prior world, sender, receiver, receiver's test | Sender's legal choice | Receiver's admissible options in the resulting worlds |
| Is a comparison sensitive to the route? | Entire world, input value, start, end, endpoint test | Passive comparison route | Answer to that test on the delivered value |

In the first experiment the history changes. In the second it stays fixed. A round of negotiation ending with the old displayed value belongs to the first experiment. Counting it as a transport loop would already assume a connection between these two operations.

Here *trivial holonomy* means that **every** closed comparison walk fixes **every** payload in the specified fiber. This is exactly the global zero-motion reading under test in Paper 2. No claim about vanishing local curvature is needed.

## 2. Priority 1. What commitment entails

[Commitment.agda](Commitment.agda) uses ordinary safe Agda without K. A system supplies histories $H$, offers $O(h)$, a decidable admissibility judgment $L(h,x)$ and integration

$$
A(h)=\sum_{x:O(h)}L(h,x), \qquad I:\prod_{h:H} A(h)\to H.
$$

It also supplies chosen observations $F$ and a predicate $R(h,f)$ meaning that $f$ is committed at $h$. A step retains every old fact. Strict commitment adds a witness

$$
\sum_{f:F} R(I(h,a),f)\times\neg R(h,f).
$$

Strictness is an explicit strengthening of retention. Past decisions may remain true while current permissions shrink, grow or change. Nothing requires an entire local configuration to persist. Decidability concerns validation of one supplied offer. Autonomous choice, a time bound on validation, and discovery of all offers are separate requirements.

### The square and its limits

A recoding consists of invertible changes of histories, legal acts over each history and fact names, preserving and reflecting truth. Its square is

$$
\rho_H(I(h,a))=I'(\rho_H h,\rho_{A,h}a).
$$

[Recoding and Reach](Commitment.agda#L46) construct identity, inverse and composition, transport strictness, and simulate arbitrary finite legal runs in both directions with the corresponding endpoints and length. [Requests](Commitment.agda#L651) also proves agreement on refusals given a compatible bijection of raw offers. These are pointwise laws. They provide an executable example of a commuting square without a demand for distinct identity proofs. They do not classify all possible higher coherence data.

* **Directed irreversibility.** In a nonempty run, the first new fact survives. A return by legal integration would make it true before its introduction. Recovering an earlier description by a function can still be easy. In `Tape` dropping the last bit does precisely that. In `Toggle` the update is injective and retains its one fact, yet two steps return to the start. Retention alone is too weak.
* **The converse costs an observation language.** [Ancestry](Commitment.agda#L586) admits as a fact any finite ancestor of the current history, counting the history itself. Integration extends every witness. If no step can be undone by any legal run, the new history is a fresh ancestor of itself. With these observations strict commitment is equivalent to absence of legal reversal. This is a semantic characterization. It supplies no general decision procedure for ancestry and no license to treat that predicate as an old public test.
* **Distinguishability up to renaming.** Stable individual marks suffice to exclude a disguised return. So does a finite, complete, duplicate-free enumeration of the initial true facts. An injective translation back would have to fit those facts and a new one into the old list. A third sufficient condition is a well-founded legal past. A recoding back would produce indefinitely earlier copies of the same run. See [Observation](Commitment.agda#L195) and [Past](Commitment.agda#L634).
* **An unanchored counterexample.** [Shift](Commitment.agda#L474) takes integer histories with all facts $f\le h$ committed. Each legal step adds one. Translating histories and fact names down by one carries the new state back to the old presentation. This preserves truth and the integration square. The example has no marked origin and an infinite past. Finiteness of the single run by itself would not exclude this example.

[The discrete tape](Commitment.agda#L263) has both binary continuations at every depth. Opposite labels at the same position forbid any common extension under fixed labels. All bit bijections recode the system, yet nonempty extensions remain distinguishable even under arbitrary system recodings. Its identity proofs are unique and every internal loop acts trivially. Thus reversible presentation changes and indefinite strict growth can coexist in sets. The recodings act externally. Requiring each recoding to be an internal path usable at every open dependent motive is an extra demand studied in [DependentReplay](DependentReplay.agda).

## 3. Priority 2. A shared arena that stays flat

[Resistance.agda](Resistance.agda) instantiates the same `System`. Two sites start with identical vacant private cells and one empty common log. Either can independently commit to either bit once. These private choices commute when made by separate owners. The world records each choice and the order of public events. It does not expose a global timestamp ordering independent private acts. The run derivations retain their order.

After choosing, either site may write 0 or 1 to the common log. It may also endorse the current signal precisely when the signal matches its own private choice. The signal is the last written bit, initially 0. Endorsement appends a signed event and leaves that bit unchanged. Admission factors through just the private cell and one public bit, which can be cached. The reference implementation can recover the bit from the log. Public delivery is atomic. The model assumes no failures, cost budget, mutual exclusion scheduler or distributed consensus protocol.

A fact is a locked private value or an exact public prefix, including the predecessors of the signed event. Every legal act adds a fact and preserves old ones. The sum of the number of locked cells and public log length increases by one, so [Rank](Resistance.agda) excludes a return by any system recoding at any stage. Both roles can continue at arbitrary finite horizons. Swapping the sites, their private choices and the signatures recodes the full protocol, including rejected requests.

### A test that survives renaming

At a fixed world with both cells locked, one sender can choose either of two legal writes. In one outcome the receiver can endorse. In the other it cannot. The possibilities have cardinalities **three and two**. The proof rules out even an arbitrary bijection of the two legal cones. No comparison of route labels enters this test. It holds for every pair of private choices, every inherited tape and both directions of influence. There is no assumption that the sender knows which option the recipient privately prefers.

Here is one run with both cells locked to 0.

| State | Public signal | Left options | Right options | Public events |
|---|---:|---:|---:|---:|
| After both private commitments | 0 | 3 | 3 | 0 |
| Left writes 1 | 1 | 2 | 2 | 1 |
| Right writes 0 | 0 | 3 | 3 | 2 |

The first action disables the right's endorsement and the reply restores the left's. The final signal and permissions agree with their initial values. The histories provably differ. Alternative first writes 0 and 1 after the same prefix have no common continuation preserving both exact prefixes. Serializing the two writes commits to one order.

### What prevents collapse?

There are two independent witnesses.

1. At a reachable state with cells 0 and 1 and signal 0, the sites have three and two legal choices simultaneously. One unmarked menu cannot reproduce both, even up to arbitrary renaming.
2. No function of one site's private cell and the **entire** public log predicts the other's legal cone up to isomorphism in every reachable preparation. Fix one site's choice and change only the other's. The visible input is identical while the predicted cardinality would have to change.

Conversely, two views with matching logs glue to a unique global state. A central simulator can retain both roles, both private cells and the log. The impossibility applies to erasing the distinctions while retaining the interfaces. It gives no lower bound on how many computers must implement them.

### What exactly is flat?

Let $\phi_i:T\simeq T_i$ encode the public tape at site $i$. Either of two channel labels can carry it from $i$ to $j$ by $\phi_j\phi_i^{-1}$. Induction over all finite routes proves that intermediate frames cancel. Every loop fixes every tape. Every shared update, including an irreversible append, commutes with relay after conversion of coordinates. The receiver decodes the actual new log and applies its own guard. The concrete right-hand encoding even exchanges all owner signatures on the wire.

[Overlap.counterexample](Resistance.agda) combines reachability, reciprocal influence, unequal simultaneous menus and trivial transport at one and the same world. The private cells are outside the overlap. A stronger assumption that **all** individuating data form a common covariant record would exclude this example. That is precisely the hypothesis to examine before using flatness to infer redundancy.

## 4. Independent finite experiment on a cycle

[resistance.mjs](../../../verification/paper1_two_regimes/resistance.mjs) checks a different model with three sites and three links. On each link the translation is identity or bit flip in both directions. The parity of the three flips determines the round trip. All eight assignments are examined. All eight simultaneous changes of local binary coordinates preserve parity, and exhaust the four assignments of the same parity from any starting assignment. The checker verifies local transition correspondence under both orientations.

Each endpoint of a link may make one permanent claim and later seal it. In the coupled protocol the first claim restricts the other to its translated value. A matching second claim permits the first site to seal. In the control, each port acts independently. Each site sees just its two incident links. Read-only bit transport is available in both protocols. Interventions on permissions and passive transport are separate operations.

**Exact counts per edge assignment** follow. Each row represents four assignments with identical counts. A restriction or opening is a lost or gained peer option over one enabled transition from one reachable state. Histories count distinct orders of accepted actions, including those ending with the same record. They are counted by enumerating each link's runs and interleaving three four-step runs.

| Protocol | Loop action | States | Transitions | Restrictions | Openings | Maximal histories | Global bit sections |
|---|---|---:|---:|---:|---:|---:|---:|
| Independent | Identity | 15,625 | 75,000 | 0 | 0 | 479,001,600 | 2 |
| Independent | Flip | 15,625 | 75,000 | 0 | 0 | 479,001,600 | 0 |
| Coupled | Identity | 2,197 | 8,112 | 2,028 | 2,028 | 17,740,800 | 2 |
| Coupled | Flip | 2,197 | 8,112 | 2,028 | 2,028 | 17,740,800 | 0 |

For example, in the all-identity triangle A claims 0 on AB. B's claim of 1 is refused. B's claim of 0 restores A's ability to seal. C's available actions are unchanged. The remaining choice counts after the first claim are $(2,3,4)$. Each local view in the coupled case leaves 13 possible states of the opposite link.

The last column tests an additional requirement. A single bit at each vertex would have to agree along *every* link. In the moving case closing the cycle would require a bit equal to its negation. Pairwise commitments are consistent because the two ports of one site need not carry the same bit. A moving comparison can obstruct a global record even while local interactions execute. These are exact results in a bounded protocol, independent of the Agda counterexample.

## 5. When does a single chart suffice?

[PublicTransport.agda](PublicTransport.agda) considers one connected diagram with chosen reference routes and total equivalences $T_e:P_s\simeq P_t$ on the displayed data. These may be just the common part of larger views. A walk may traverse an edge in either direction. All conclusions concern the specified fibers.

**Shared records.** A coherent record assigns $x_v\in P_v$ with $T_e x_s=x_t$. Its value at the reference vertex $r$ is fixed by every loop. Conversely a fixed value extends by the chosen routes. For set fibers these operations are inverse, including the compatibility evidence. Consequently the shared records form precisely the fixed part of the fiber. The rest of the fiber may still move.

**Observed motion.** If two passive routes from the same input to the same endpoint give different answers to the same local test, returning along the inverse of the second gives a moving loop. The converse holds given tests which can produce a distinguishing observation for any two provably distinct values at the reference site. Carrying the probe with the value can mask the difference. For an invariant pairing, a probe that detects motion of a value around a loop must itself move when transported around that loop. Under separation in both directions there is motion on the probes exactly when there is motion on the values for that loop.

**Reduction.** Define a single chart to consist of equivalences from one reference fiber to every other fiber that reproduce every edge comparison, all designated marks and the answers to all common-named permission queries. [Snapshot.Connected.Marked](PublicTransport.agda) proves this exists exactly when the following three conditions hold.

1. Every round trip acts trivially.
2. The marked records agree under each comparison.
3. For every payload and common query, the permission answer agrees under each comparison.

Necessity follows by reading the chart in both directions. For sufficiency, transport along each chosen reference route gives the required coordinates. This is a strong reduction preserving the interface. It is stronger than packing all local tables into one large state.

### Repeated irreversible commitments

[Dynamics](PublicTransport.agda#L452) additionally assumes a common vocabulary of act names, coherent initial records, agreement on admissibility and a commuting square on **accepted** acts

$$
T_e(U_s(q,x))=U_t(q,T_e x).
$$

The allowed updates $U$ need no inverse. The square propagates along backward comparisons because the *comparisons* are invertible. Under these hypotheses trivial holonomy is necessary and sufficient for a single chart that also reproduces integration. With certified finite coverage and decidable endpoint equality, failure of that reduction produces an explicit moving loop.

There is a stronger constraint on actual generation. Every record reached from a shared seed by any finite sequence of these named acts remains loop-fixed. For the induction step, if $T_w x=x$ and $q$ is legal, then

$$
T_w(U(q,x))=U(q,T_w x)=U(q,x).
$$

If every reference value is generated this way, the system admits a single chart. Even if the surrounding fiber has a moving sector, those acts cannot reach it. Private inputs, acts whose names transform, and additions to the comparison graph fall outside the fixed-vocabulary argument. The two-site system has covariant public delivery and private guards. There is no common guard on public logs alone.

## 6. How can motion first appear?

[FirstMotion.agda](FirstMotion.agda) analyzes a transition from a connected flat diagram to a larger one on the same sites. Each site has a map $K_v$ from old to new payloads. On every retained edge require

$$
T'_e K_s=K_t T_e.
$$

New edges are allowed. The maps $K_v$ need not be invertible. Calling a payload *fresh* means it has no preimage under $K_r$ at the reference site.

**On the old graph, motion requires at least two distinct fresh values.** Every inherited fixed value stays fixed by the commuting square. If a loop moves $y$ to $z$, it also moves $z$, by injectivity of the loop action. Neither can be inherited. This gives two fresh values on one orbit. One new value is insufficient, including when all the old values change spelling. Conversely, if $K_r$ reflects equality, an existing moved value stays moved along its old loop.

**With new edges, there are two possible witnesses.** Use the old reference routes to assign inherited values at each site. For any exhibited moving return, the classifier constructs at least one of the following, assuming decidable payload equality and decidable membership in the inherited image.

* A new edge disagrees with the reference assignment of a particular inherited value.
* Two distinct fresh values are related by a return.

The second witness includes the actual motion. Two unused fresh values alone imply nothing. The cases may coexist. For a moved pair, test its endpoints for inheritance. If either is inherited, follow the moving walk on that value and locate a comparison that fails to agree with its reference assignment. All old edges agree by the square and old flatness. Thus the offending edge is new. The search only examines the supplied finite walk and the two membership questions. Without any decision assumptions, agreement on all inherited assignments together with at most one fresh value excludes motion.

Both mechanisms have witnesses. A second link can exchange two unchanged bits where the first preserves them. Alternatively, two existing links can agree on all saved records and differ only on two additional payloads. These examples establish attainability, without identifying a law that selects the enlargement. A birth of new sites without inherited reference routes requires additional data.

## 7. Consequence for Wall 1 and the papers

The unrestricted inference from zero holonomy to the redundancy of all horizons in [Paper 2 §2.3, v1.2.0](https://github.com/HalvorLande/two-laws-program/blob/v1.2.0/papers/paper_2_the_great_occlusion.tex#L99) has a countermodel under the operational reading above. A narrower statement supported by the proofs is

> Trivial transport around every loop permits a common description of the compared data. To replace the participating contexts by that description, their individuating records, permissions and permitted updates must also agree under the comparisons. Locally retained commitments can keep the contexts operationally distinct.

[Paper 5's public resistance](../../../papers/paper_5_compression_is_not_a_witness.tex#L146) motivates a real test of interaction. The results distinguish this test from the requirement of a moving loop. They do not test self-maintenance, sentience or the physical viability of a horizon. No conclusion about cosmological dynamics follows from the countermodel alone.

For [Paper 1](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L164), a passive discrepancy forces motion **if** the comparisons must be realized as transport in one family. `Snapshot.Realize` turns this into the motion part of a fixed-jet question in every such realization. An extension to the sealed jet, the authorized origin of the question and unavailability of an adequate implementation still require evidence. None is licensed merely by the existence of interacting sites.

The next discriminating question is which already authorized use could demand a new comparison that disagrees on inherited data, or a pair of new states that a return must exchange. A first cut that merely adds one value on an unchanged flat comparison graph cannot by itself achieve that. The two-site and triangle tests stipulate their sites, legal acts and observations. They establish no generation of those inputs from the founding boundary and no autonomous selection of one eligible act.

## Reproduction and scope

Run `./verification/paper1_two_regimes/verify.ps1` from the repository root. For the finite results and the trace alone run `node verification/paper1_two_regimes/resistance.mjs --json`. See the [verification guide](../../../verification/paper1_two_regimes/README.md) for prerequisites.

`Commitment` and `Resistance` are safe intensional Agda modules without K. `PublicTransport` and `FirstMotion` are safe Cubical Agda modules over the existing graph and family formalization. Their use of the Cubical metatheory for positive representations is separate from the question of which types and rules are available at a founding stage. The triangle model is checked by enumeration and assertions, with no claimed formal equivalence to the Agda example.
