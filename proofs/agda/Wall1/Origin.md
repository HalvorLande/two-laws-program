# Where does a public client come from?

**Independent sealing and equivalence-invariance alone do not force all three capabilities.** They can force a particular handoff once we know which changes of presentation are admissible over the shared record. The same two histories can then support either one class of reversible comparisons or two distinguishable classes. The difference is what the old record fixes, which old actions survive and what the later client may test.

This follows the [forward transport investigation](Reverse.md). It tests the proposed origin principle for [Wall 1](../../../wall_1_progress.md). The orders of two independent seals, a delayed callback and an unbounded family of new computations are all included as controls.

| Proposed inference | Strongest result here |
|---|---|
| An equivalent producer must be accepted | Exactly when the joint request lies in the orbit of a direct match, for all invariant policies accepting direct matches. There is a local test on the overlap. |
| Acceptance entails a reverse | A promise to deliver evidence to the original port yields a return. Faithful readback makes it a section. Injectivity of the forward action also gives the other round trip. |
| Therefore Functions | A single exception suffices on one pair. Uniform symmetric retyping and simple arrows have exactly the same atomic reach in the stated one-input calculus. |
| Two sites generate a binary client | Two strict acts supply distinguishable retained facts. A public export must preserve a test separating them. A singleton public service can ignore the difference. |
| Two sites generate moving loops | A surviving freedom to move a position while fixing the old record can produce a split at a later marked request. Paths require an additional realization or natural replay contract. |

## 1. The fixed consumer and the independent producer

Let $w(b)=r(P,b,*)$, $A=D(w(b))$ and $B=D(b)$. A consumer sealed at $A$ receives an independently supplied $d:B$. We distinguish three judgments.

1. Is the pair of interfaces admissible?
2. Must the receiver get actual evidence at the original $A$, preserving a specified observation of $d$?
3. Can the current public basis execute that delivery?

### When refusal violates invariance

Write $(a,b)$ for consumer and producer presentations. Let $E$ be admissible changes of the **joint** request over its fixed history. A policy accepts every direct match $(s,s)$ and respects $E$. Then

$$
  (\text{every such policy accepts }(a,b))
  \quad\Longleftrightarrow\quad
  \exists s.\ E((s,s),(a,b)).
$$

[OriginHandoff](OriginHandoff.agda), `Boundary.exact` and `force`, proves both directions. The orbit itself is the least accepting policy. Hence a producer-only change from $(a,a)$ to $(a,b)$ makes refusal inconsistent. An admissible simultaneous change $(a,a)\mapsto(b,b)$ also suffices if the two local changes can be recombined independently (`Mix`). Under simultaneous relabeling alone, matching labels remain an invariant and a policy can reject the crossed pair.

**An exact overlap test.** [OriginOverlap](OriginOverlap.agda) gives each local change a restriction to the shared record. Two local changes glue when their restrictions agree. Local moves have reverses and compose, and restrictions respect composition. In this model the criterion becomes

$$
 \exists m:a\to a,\ n:a\to b.\quad
    \operatorname{res}(m)=\operatorname{res}(n).
$$

Here $m$ preserves the consumer presentation and may act on its coordinates. To see necessity, take any direct match reaching the pair and precompose both of its moves with the reverse of the consumer move. Sufficiency follows by gluing. If the consumer must remain pointwise fixed, a producer change restricting to the identity suffices. When all consumer self-changes act trivially on the overlap, this restriction is necessary too.

`Test.local-must` and `Test.shared-reject` keep every local move available. A private relabeling acts trivially on the overlap. A flip of a shared convention changes it. Only the first contract forces acceptance. This tests the equivalence assumption independently of reverse programs.

### What a successful delivery proves

Let the forward action be $f:A\to B$ and let $o:B\to O$ be the agreed observation. Require a receipt for each offered witness

$$
 \operatorname{Receipt}(b)=\sum_{a:A}o(f(a))=o(b).
$$

[OriginHandoff](OriginHandoff.agda), `Channel.Port.extract` and `implement`, makes this delivery necessary and sufficient for servicing all admitted pairs when the crossed pair is required. The other three requests have identity or forward implementations. `Service` indexes the requirement by later histories. It does not generate those histories.

Projecting the receipt gives $r:B\to A$. If $o$ reflects equality then $fr=1_B$. If $f$ is injective as well, $rf=1_A$. The controls isolate each premise. Universal approval can coexist with no possible receipt. A constant observation can hide a wrong answer. Forgetting a bit can admit a faithful section without recovering that bit. For the concrete same-evidence conversion, both raw round trips preserve the variable.

### The solitary control

[OriginLock](OriginLock.agda) uses the actual two-step histories of [IndependentFork](IndependentFork.agda) in both orders, with the bits indexing presentations. The producer-only renaming acts on that fork. Its extension over the extra typing and audit data is a separate test.

| Consumer's freedom | One owner | Two owners |
|---|---|---|
| Can choose the common computed port before sealing | `solitary` prepares $B$ and accepts by identity | `coordinated` reaches the matching pair |
| Must use the old port $A$ for a fresh $B$ | `bound-alone` rules out forward-only repair | `blocked` rules it out with both facts retained |

`persists` allows arbitrary substitutions of the data inside the fixed rigid family application. Replacing the family itself with a constant can erase the comparison, as [ReverseOrder](ReverseOrder.agda) predicts. `common` lets both parties answer at a normalized public type if the original port was never owed.

There is a further constraint on the solitary escape. Preserving an already chosen consumer $k:A\to R$ requires a factorization $k=\ell f$. This works for a consumer designed through $B$. The ability to do it for **every** consumer already yields a left inverse by taking $k=1_A$. See `Draft.extract`, `rebuild` and `Controls.no-rewrite`. Thus both the date and the content of the commitment matter.

### Which reading applies to the program?

[Paper 0, Definition 2](../../../papers/foundations_reality.tex#L251) requires equivalence-invariance across structurally equivalent candidates. [Canonicity and local discharge](../../../papers/foundations_reality.tex#L263) concern closed constructions and burdens actually introduced. [Commitment](../../../papers/foundations_reality.tex#L338) constrains later history. These clauses support the refusal theorem once the request is public and the change admissible. They do not specify an independent input service for every open family.

In sibling `../book/appendices/app_a_two_laws_formal_axioms.tex`, lines 98–114 and 158–169, equivalence must preserve public ports and audit conclusions. Lines 126–148 take the least typed congruence containing the verified equations. Lines 240–278 and 300–330 require a positive activation and total specialization of registered families. The distinction is decisive here.

* **Judgmental reading.** If the verified computation belongs to that congruence at this instance, predicate congruence gives $A\equiv B$. Symmetry and conversion already type the very same $d$ at $A$. See `OriginLock.Conversion`. This requires no new object operation and no second site.
* **Directed checker reading.** The original transport profile exposes only its specific forward consequence. [The native control](../../../verification/paper1_two_regimes/companion/routes.rs) refuses the reversed telescope. [ReverseOrder](ReverseOrder.agda) supplies the unbounded obstruction in the specified first-order closure. The sibling `../atomic-m1-integrated/docs/open_s0/beta_transport/RESULT.md` lines 35–59 explicitly identifies the `judgmental_fresh_head` equation and limits of that verifier. See also `pen_contextual_rules/RESULT.md` lines 31–42 there.

Consequently a missing checker operation cannot by itself establish underivability in the full quotient. The four-grant experiment already includes Unit elimination. It begins after the minimal three acts.

## 2. Competing payments for the same handoff

[OriginCompetition](OriginCompetition.agda) holds the original input and target fixed. In `Unit.Trial` a bare permission $A_0$ reverses just this pair. Permission $F$ admits simple arrows, introduction, application and forward replacement under those arrows. Neither permission is a cost assignment.

$$
  \text{one-input program from }B\text{ to }A
  \quad\Longleftrightarrow\quad A_0\ \lor\ F.
$$

`necessary` audits any program. Without an arrow use or a bare exception it would give a prohibited forward derivation. `sufficient` constructs both alternatives. Deleting either one while keeping the other misses the obligation. This is the [essential-use](EssentialUse.agda) issue in a concrete setting.

The two optional proofs share the same pinned LambdaUnit context. [OriginClient](../../../verification/paper1_two_regimes/companion/OriginClient.agda) adds one reverse schema for the fixed Unit computation. `prepared` is available before the datum exists, `later` specializes it at fresh inputs and `along` preserves receipts under mixed substitution. Both round trips keep the raw variable. `stock-fails` concerns literal stock typing. The extension grants evidence chains only. [ReverseClient](../../../verification/paper1_two_regimes/companion/ReverseClient.agda) instead transports the identity at $Q(y)=D(y)\to A$. Both composites reduce to the original variable. LambdaUnit encodes contextual parameters with backend functions in both experiments.

### A third competitor changes the uniformity argument

For any graph of authorized same-evidence changes between atomic ports, compare a single schema allowing each authorized edge backward with simple arrows and forward replacement alone. With one open atomic input, no other source of evidence and an atomic goal,

$$
 \text{arrow program exists}
 \iff \text{undirected walk exists}
 \iff \text{symmetric replay exists}.
$$

`Graph.Language.Sem` interprets each atom by walks from the starting port and each arrow by a function between interpretations. Forward replacement in a domain uses the inverse walk. Evaluating any program at the empty walk therefore extracts connectivity, even with arbitrarily nested intermediate arrows. Conversely `compile` uses the identity trick at every reversed edge. See `to-schema` and `to-arrow`. This concerns existence of atomic answers. It says nothing about equality of program histories, all dependent types or first-class outputs.

[OriginFuture](OriginFuture.agda) tests two infinite families. On isolated pairs every finite list of ground exceptions misses a fresh pair. On detours $a\to m_i\to b$ alongside $a\to b$, a single return $b\to a$ closes every detour. In both cases a uniform symmetry schema and arrows suffice. Counting equations alone cannot justify a cost comparison.

### When does a callback separate the proposals?

[OriginCallback](OriginCallback.agda) shows that a reusable evaluator with one code can replay a fixed return indefinitely. For an injective forward action, all faithful sections even agree pointwise. Storing one earlier choice becomes consequential when future inputs can distinguish the choices.

`Shifts` gives a precise stronger contract. Let $s_a$ be a reversible change sending a base point $a_0$ to $a$. For each earlier choice $i$ vary the computation on $(b,x)$ by applying $s_{g_i(b)}^{-1}$ to $x$. Calling its inverse at $(b,a_0)$ recovers $g_i(b)$. Conversely any code evaluating $g_i$ implements that inverse. The two coding tasks are equivalent **on the same carrier**.

If these choices cover every external response $B\to A$, the common code supports natural currying and evaluation, with uniqueness when evaluation separates codes. For all binary toggles, a diagonal argument rules out even the input carrier as the code. This supplies a conditional route to function representation. Coverage, a reusable eligible carrier and a common evaluator are extra demands. A fixed Unit callback does not supply them. No necessity or cost advantage of the full dependent Functions package follows.

## 3. One model for handoff, distinction and paths

Use the delivered inverse and injection from step 1 to obtain an alignment $f:X\simeq Y$. Fix $x:X$ and mark $y=f(x)$. Let $r:Y\to W$ be the older observation that **every** alignment must preserve. A later client asks whether a particular operation takes $x$ to $y$.

[OriginSites](OriginSites.agda) proves an exact criterion. Every competing alignment $g$ preserving $r$ differs from $f$ by a symmetry $h=g f^{-1}$ of the target preserving $r$. Hence a hit and a miss require

$$
  \exists h:Y\simeq Y.\quad rh=r\quad\land\quad h(y)\ne y.
$$

The equalities of actions here are pointwise. Conversely, if the old authorization includes $f$, is closed under such target changes and retains those actions at the later marked history, $f$ and $hf$ supply the two comparisons. See `Residual.Late.necessary` and `Early.sufficient`. The maximal policy admitting all alignments over $r$ realizes the equivalence.

**There is a tension between faithful delivery and moving loops.** If the same faithful observation used for the particular delivery is also fixed across all competing alignments, it forces $h(y)=y$. Even maximal admission then has no split (`Joint.Realized.rigid`). A moving comparison needs freedom left by the shared record and a later observation fine enough to see it. The old observation itself can never do so (`no-old-test`).

### Where could the second position come from?

With decidable equality of positions, the motion criterion is equivalent to the existence of another $z\ne y$ with $r(z)=r(y)$. [OriginBirths](OriginBirths.agda) constructs the transposition directly. For a particular pair, recognition of the two endpoints suffices. No group of motions must be postulated in advance.

The same module connects this to [two strict commitments](SnapshotExchange.agda). A fact already present at the intermediate history and a newly acquired fact survive at the end. An export preserving that intermediate test distinguishes them. An injective forward service with faithful fixed-port delivery then transfers them to two distinct positions. If the shared observation identifies their readings, the transposition preserves that observation. Under persistent permission for the old alignments, the later test distinguishes two operations.

* **Binary distinction.** Any code that answers the later hit test must separate the two actions. With a decidable test, `ask` and `choose` exhibit a Boolean retract of admitted operations. These are metatheoretic maps. No internal Bool eliminator is derived.
* **Paths.** `distinct` gives inequivalent paths for natural dependent replay realizing the observation. `transport-data` supplies the interface of [ReconciliationTransport](ReconciliationTransport.agda). In a common transport realization it forces distinct paths and a moving loop. This leaves the requirement to realize actions as transport explicit. The [partial overlap theorem](PartialReconciliation.agda) can distinguish joints without providing such reversible actions.

### Matched controls on the same two histories

[OriginControls](OriginControls.agda) uses [IndependentFork](IndependentFork.agda), including both commitment orders.

| Public service or permission | Outcome |
|---|---|
| A single public answer while both owners keep their own facts | Full handoff and trivial return action. This is consistent with the [Unit-only closure](SubstitutionObjects.agda#L265). |
| Reversible delivery in the owners' private frames | Both local values are preserved. Independent coordinate changes commute with delivery. [One comparison class](PrivateFrames.agda) suffices. |
| The owner address is fixed by every alignment | Even the maximal compatible policy excludes a split. |
| Owner addresses are available, the old comparison constraint ignores address, and all old alignments survive a later fixed test | Two inequivalent operations, a Boolean retract and the conditional transport result above. |

Both orders yield the same final world. `Live.no-order` proves that a decoder of that world alone cannot recover which owner committed first in both executions. A named intermediate boundary can be retained separately. The [guarded fork](GuardedFork.agda) also illustrates why having two possible first moves need not allow a crossed pair. Both fork models already have external choices.

The generic history proof needs no inequality of owners. Its hypothesis is a test that keeps two strict commitments distinguishable. Thus two owners alone are insufficient, and a single history with an earlier binding commitment can face the same problem. This agrees with [Paper 1's allowance for distinct contexts with trivial loop action, v1.2.0](https://github.com/HalvorLande/two-laws-program/blob/v1.2.0/papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L224).

## Next priority

[Follow-up result](Retain.md) — Action codes preserve the archived observation. In a four-state open field, all eligible reversible commands distinguish the two old actions. Whether the field is licensed depends on the seal.

**Test whether the earlier seal must retain the individual actions or may retain their common answer alone.** Fix one archived public permission before a private address is chosen. Determine which changes act trivially on the shared record. Then compare a replay retaining each action with a replay storing only its earlier equivalence class. Use exactly the same later, independently authorized observation in both trials.

If an old identification survives every legal extension, `unstable` excludes the proposed split. If the late test is already guaranteed and the old actions are individually owed, then identifying them loses a public distinction. The central origin question is whether both promises can be witnessed before introducing the desired capability. This is a test of [the ledger criterion](../../../papers/paper_1_the_law_of_appearance.tex#L528), independent of which syntax eventually pays.

[Verification and finite controls](../../../verification/paper1_two_regimes/README.md#multi-site-client-origin) cover the Agda modules, the optional mixed proof and the finite enumerations.
