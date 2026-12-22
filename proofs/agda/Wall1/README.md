# Wall 1. What can the founding questions force?

Companion to [Paper 1](../../../papers/paper_1_the_law_of_appearance.tex), §3 and Technical Postscript §§1–3d, and to its [proof-theory archive](../../../papers/wall_1_proof_theory.tex), §§3e–3an.8.

[Independence](Independence.md) links 13 safe modules. [Every stream](FlatIndependence.agda) supports continuing public growth under two explicit valuations. The [memory bound](FlatCapacity.agda), [replay cost](FlatStress.agda) and [one-value obstruction](FlatReplay.agda) separate the different restrictions on flat histories. [Law 0, stated formally](LawZero.md), also holds of this history. [A stronger Law 0](LawZeroStrong.md) excludes it and forces finite products and sums. It does not give everyone [the right to replay](LawZeroReplay.md) past calls.

[Delayed application](Behave.md) links 17 safe modules. The [first-order record count](BehaveSpineCount.agda) is $n+k$ on admitted calls. [One generic call](BehaveAlias.agda) can miss failure after identifying two names. A [finite family of tests](BehavePanel.agda) covers inputs convertible by the old rules. [Dependent comparison](BehaveSection.agda) works even when a function has no old representative.

[Representatives inside dependent programs](Represent.md) links 17 safe modules. [A single test](RepresentProbe.agda) detects common reducts under a fresh binder. [The structural criterion](RepresentDomain.agda) and [closure under old conversion](RepresentClosure.agda) yield conservative comparisons through [dependent cuts](RepresentDependent.agda). The [native checks](../../../verification/paper1_two_regimes/companion/represent.md) compare eight clients.

[Indexed projection](Project.md) links 19 safe modules. [One equation](ProjectImageObservers.agda) classifies observations of represented codes. [The first reader](ProjectGraph.agda) has an exact return criterion. [Nested projections](ProjectTrees.agda) and [shape certificates](ProjectTyped.agda) support conservative comparisons. [Unrestricted confluence fails](ProjectKlop.agda). The [native replay](../../../verification/paper1_two_regimes/companion/project.md) checks the edges separately.

[Function-valued motives and the free Unit index](FunIndex.md) links 24 safe modules. [The old prefix](FunIndexClosedCalls.agda) supports $n+4$ fully applied binary behaviours. [A free index](FunIndexTrees.agda) lets one selector test retain both arguments. [The no-decoder theorem](FunIndexOpacity.agda) separates external comparisons from internal projections.

[Can the registered comparison itself supply a readout?](Readout.md) links 21 safe modules. [A finite stack of predicate and evidence pairs](ReadoutExchange.agda) preserves the old Unit and payload judgments. [Exactly $n+2$ payload answers](ReadoutRank.agda) remain up to constructor comparison, and [all first-order replacement tests](ReadoutPanel.agda) still miss the same hidden branch. [The finite comparison model](ReadoutModelFinite.agda) identifies an extra binary choice when the action on evidence is left open.

[Which substitutions detect a hidden operation?](Coverage.md) links twenty safe modules. [Joint coverage](CoverJoint.agda) characterizes finite tests of binary value selectors. In the [family example](CoverFamilyPanel.agda), keeping both arguments can still hide a missing lambda. [Checked Unit trees](CoverTreeRows.agda) attain the sharp height bound. [Every replacement](CoverPrefixPanel.agda) over the original predicate and two data values misses the same hidden branch.

[When does a backend assignment have a public presentation?](Reflection.md) links twenty-two safe modules. [One permitted sample per slot](ReflectCriterion.agda) suffices for reconstruction of a checked dependent assignment. [Free return](ReflectReturn.agda) fails this test for every implementation over the predicate alone. [Two projections](ReflectSelector.agda) can conceal an operation outside the grammar.

[Return from a free argument](Return.md) links twelve safe modules. Two independently insufficient comparisons together allow return. [Typed substitutions](ReturnSound.agda) preserve the separating interpretation. [Tree tests](ReturnTrees.agda) determine which requests already force general return. [Shared readers](ReturnClients.agda) require a separate code for their programs.

[OrbitHistory](OrbitHistory.agda) proves that parity of three visible readings classifies the two winning orbits. It rules out a two-reading strategy even with adaptive words. [OrbitDebt](OrbitDebt.agda) proves the eight-record and six-query bounds. Appending to a prefix requires twelve summaries. With the six-way compiler alone the extension request is impossible. The proof separates this obstruction from the premise activating a contextual request. See the [research log](../../../verification/finite_reports/README.md) for the assumptions and the remaining activation problem.

[Continuation and delayed command choices](Continuation.md) derives extension from reusable calibration and inversion. The weaker contracts need six or ten receipts. The joint contract needs twelve. With independent late substitutions, a family of conditional flips realizes every Boolean table and excludes any fixed finite capacity. The tree and word implementations show why this still leaves the contextual classification open.

[What must a receiver be able to do after erasure?](ReceiverCost.md) follows a registered verification into a changed context. It derives the exact number of calls needed to reproduce two opaque tests and proves an obstruction for arbitrary checkers admitting independent open placeholders. One stored function suffices for a fixed typed receiver. An external reader can already use a first-order expression with one local argument. Checking an offered receipt after erasure requires exactly the distinctions in the remaining normal form.

[Evidence after substitution](EvidenceHandoff.md) identifies the source information in a fixed transport goal. It gives a decision procedure for direct transfers, a test that turns separate solutions into one open program, and a counterexample when coincident indices must retain the same witness. In a model supporting dependent functions and pairs, the latter requirement can force unbounded trusted information at selector depth two.

[How many replies can one request have?](EndpointCapacity.md) tests that extra requirement against the registered computation. [EndpointCapacity](EndpointCapacity.agda) gives a finite list at every fixed pair with one late operation, exact minima of $n+1$ on a single family, and an infinite lower bound at one pair with two independent operations. The lower bound concerns direct programs. A function-valued alternative can depend on just the endpoint indices.

[What must survive a change of context?](Retention.md) proves that one separating comparison with a repeatable independent reference can force unboundedly many records. [ReboundCheck](ReboundCheck.agda) identifies the exact extra permission. [FieldDecision](FieldDecision.agda) decides replay from a finite family of Unit expressions, and [UniversalFields](UniversalFields.agda) characterizes fields supporting every prior choice. [PositiveReplay](PositiveReplay.agda) shows when even one positive equation forces the exact reply without cross-history comparisons. The [native replay](../../../verification/paper1_two_regimes/companion/retention.md) and [rule audit](../../../verification/paper1_two_regimes/companion/retention-audit.md) test which information is actually lost.

[What does the founding computation actually require?](PositiveUse.md) traces the [registered equation](../../../verification/paper1_two_regimes/companion/positive.md) through its actual substitution. [BlindRecovery](BlindRecovery.agda) and [SectionBoundary](SectionBoundary.agda) recover the input from the reply of any direct section without knowing which one. [FiniteObserver](FiniteObserver.agda) classifies robust finite tests and [PositiveMove](PositiveMove.agda) proves a sharp expression-size bound for the common positive judgment.

[Which calls need a section?](Consumer.md) compares [three inputs to the same receiver](../../../verification/paper1_two_regimes/companion/consumer.md). [ConsumerDecision](ConsumerDecision.agda) tests whether a normal expression can be obtained by fully applied calls. [ConsumerInput](ConsumerInput.agda), [ConsumerAction](ConsumerAction.agda) and [ConsumerModel](ConsumerModel.agda) distinguish closed testing, contextual answers, full Unit products and arbitrary domains. [ConsumerSymmetry](ConsumerSymmetry.agda) shows why a semantic swap cannot be spelled in the homogeneous Unit grammar.

[Which program was selected?](Branches.md) links fourteen safe modules. [BranchOpaque](BranchOpaque.agda) proves the least call count and binary capacity needed to return a chosen answer at an opaque family. [BranchHead](BranchHead.agda) treats a bare family and its lambda expansion separately. A fixed direct evaluator with Unit-valued auxiliary operations cannot switch between these presentations. [BranchGround](BranchGround.agda) tests earlier Unit and evidence fields under a common substitution.

[What survives authenticated replay?](Specialize.md) links fifteen safe modules. [SpecializeReplay](SpecializeReplay.agda) reconstructs the normalized inputs of outer Unit steps from their endpoints and reduces acceptance to individual rechecks. [SpecializeFiber](SpecializeFiber.agda) counts all earlier normalized starts at a fixed opaque type. [SpecializeMemory](SpecializeMemory.agda) gives the exact extra capacity for a later dependent lambda. [SpecializeSupport](SpecializeSupport.agda) classifies permission tests relative to a shared public state.

[One commitment, two clients](Fork.md) links fifteen safe modules. [Recovery](ForkRecovery.agda) establishes the least record for the second assignment given the first answer. [Kernel classification](ForkKernels.agda) reduces inclusion of all stock comparisons on the two source variables to one test in the tree family. At every depth $k$ there are $2^k$ assignments with equal comparison relations, a common method type and no substitutions between distinct members. A [single equation at a fresh variable](ForkExtension.agda) characterizes when a decoder can extend to the generic query. Its counterexample satisfies every tree restriction on delivered inputs while excluding the generic target query.

[Generic access](Generic.md) links fifteen safe modules. [One section](GenericCallPaths.agda) gives two ways to reach the same open type. [A reader of the delivered application](GenericService.agda) can commute with all further substitutions and still have no generic extension. [Two normal types](GenericObservation.agda) recover exactly the edits preserving the point when the first tree is live. [One additional generic pair](GenericPair.agda) restricts the change to identity or freezing. [An exact lower bound](GenericCost.agda) shows how many distinct answers a single result type can hide.

[Authenticated transport](Transport.md) links seventeen safe modules. [Directed replay](TransportGraph.agda) at a closed tree costs height plus one. With small functions, [testing the original sections](TransportCanonical.agda) identifies natural transport up to predicate comparison. [Confluence](TransportJoin.agda) gives an exact decision on open trees with the Unit equation admitted. The [generic application](TransportExtension.agda) and [two-type](TransportObservation.agda) requirements both have new exact criteria in this stronger conversion.

[Substitution and open results](Substitution.md) traces these rights to the founding question and the registered Unit checker. Projection tests require truth tables. Adding constant bodies gives a unique reduced tree. One substitution using Unit elimination can force retention of the entire seed if later endpoint challenges are owed. Private receipts pass a bounded replay. The final test separates an external archive from a common evaluator usable inside its own language.

**The blind generation problem remains open.** A single representation principle gives both adjoints to context reindexing. At a contractible owner, both can reuse one existing fiber code. The repaired transport test fixes the jet and family throughout, computes holonomy from the connection, and distinguishes a representable question from a payable one.

The [two-regime experiment](../../../verification/paper1_two_regimes/README.md) tests what can happen after an owner-specific discharge. Open selection can resume growth. Its chronology and even the final capabilities depend on the scale, the observation language and which free extensions are admitted.

## 1. A presentation-invariant test for direct use

The proposed rule treats the typed questions that admission publishes as public clients. Merely checking an implementation of an answer creates no further client. Keep the question, its exact levels, public equations, support and shared premises fixed as it moves through checked changes of presentation.

Let $t=(q,c)$ pair a question with a capability at its actual levels. Write $t\sim u$ for an allowed change of presentation carrying **both** parts, and $W(t)$ for a checked replay of the question with that capability removed. Replaying an equation *question* means forming its context and typing both sides. Solving it requires the actual equation for the very filler supplied to its use port.

The strongest direct-use trigger compatible with deletion is

$$
  \operatorname{Must}(t) \iff
  \forall u,\ t\sim u \;\Longrightarrow\; \neg W(u).
$$

**Candidate clause.** For each positively witnessed client, activate a direct requirement for an operation only upon proof that deleting it prevents every equivalent presentation of the client. Retain the original use and computation ports until a common filler satisfies them. Count an activated requirement as live debt only with a certificate that the exact public basis lacks the required interface. If any test remains unresolved, withhold a halt certificate.

[EssentialUse.agda](EssentialUse.agda) proves three facts for any supplied equivalence relation.

* Transitivity transports this predicate to every representative. Reflexivity proves deletion really prevents the local replay.
* Suppose $E$ is invariant and $E(t)\Rightarrow\neg W(t)$. If $E(t)$ holds, transport it to any $u\sim t$ and apply local soundness there. Hence $E\subseteq\operatorname{Must}$. This upper bound is sharp.
* A **single** successful deletion anywhere in the class refutes every such trigger. No enumeration of equivalent presentations is required for this direction.

The finite procedure `Orbit.Scan.decide` accepts representatives with equivalence witnesses. A replay refutes necessity. To establish necessity, every submitted representative must fail by proof, and a coverage theorem must reduce any possible successful replay to one on the list. Missing evidence leaves the result pending. The predicate is invariant. Completeness of an implementation on the full quotient is an additional obligation.

This is a test for **individual** indispensability. Alternative realizations can make each of two operations individually dispensable while at least one is needed. Their disjunction must then stay on the ledger. The test alone cannot generate those disjunctions or choose the universal interface owed for a use.

## 2. A decisive test at the supplied three acts

The supplied boundary $B_3$ names $\mathcal U_0:\mathcal U_1$, $1:\mathcal U_0$ and $\star:1$. Its one nullary-constructor question is

$$
  \Gamma=(P:\Pi_{u:1}\mathcal U_0,\ b:P(\star)),\qquad
  \Gamma\vdash f:\Pi_{u:1}P(u),\qquad
  \Gamma,f:\Pi_{u:1}P(u)\vdash f(\star)\doteq b:P(\star).
$$

The first two context entries are public parameters. The last equation shares the requested $f$. The three acts are inputs throughout.

With telescopes, variables, atoms, sorts and substitution trusted, exactly four permissions suffice to pose this spelling.

| Operation | Domain and codomain levels | Occurrences in the archived three judgments |
|---|---|---|
| Product formation | $(0,0)$ and $(0,1)$ | 3 and 3 |
| Application | $(0,0)$ and $(0,1)$ | 1 and 8 |

`B3.pose` builds the de Bruijn typing derivations and `B3.requires` inverts them in this small grammar. The level 1 accounts for $\mathcal U_0:\mathcal U_1$. The two level pairs are distinct. Neither packaging the context nor writing definitions for the answers is needed to pose these judgments.

`Bound.b3-bound` lifts the **exclusion** to any larger presentation system that accepts the indicated replay. Thus a direct deletion trigger cannot require a sum at *any* levels, or fresh higher-level product interfaces, from these questions. Bundling the parameters using a sum cannot change the result. The necessity of the four permissions in the small grammar need not persist in a larger one. A separate law assigning both adjoints to an essential projection, or requiring public representation of telescope extension itself, escapes this exclusion. Its source and polarity would have to be justified independently.

[FirstStep.agda](FirstStep.agda) adds two checks on any purported first step.

1. If **every** discharge, including its computation evidence, translates back into the old basis, `AcceptS0` is impossible. A live obligation would become both derivable and certified underivable. The special case of entirely unpaid clauses follows from the existing `GuardedStep` conservativity axiom. A new public export can carry authority that its transparent implementation lacks. The descent premise must be checked in the chosen basis.
2. For a general pointed owner $(A,a)$ the semantic use contract $\prod_{P:A\to\mathcal U_0}P(a)\to\prod_xP(x)$ implies $\prod_x(a=x)$ by testing $P(x)=(a=x)$ on reflexivity. Conversely a contraction gives a response with propositional computation. Two points, with a family inhabited only at the distinguished point, refute an owner-uniform solution. This control concerns a pointed owner without initiality. It neither replaces the registered unit by a Boolean nor proves the required judgmental computation rule.

The existing owner-specific eliminator with admitted computation has a restricted continuation that halts. Under the direct-use rule, a sum introduced solely by packing the context cannot justify the printed joint layer. Adding free aliases cannot discharge the surviving client.

### Which representation principle gives both adjoints?

[AdjointIndependence.agda](AdjointIndependence.agda) isolates the split substitution equation. Constant extension along $\Gamma\times 2\to\Gamma$ has a section given by evaluation at the first point. In poset-valued families its right adjoint needs binary meets, its left adjoint binary joins. A fork with two maximal points has just the right adjoint, its opposite just the left, and the discrete pair neither. These are tests of splitting alone. They make no claim about initiality of the registered unit.

[SubstitutionObjects.agda](SubstitutionObjects.agda) works with small decoded types, all maps between them, and $\operatorname{Rep}(X)=\sum_{c:\mathrm{Code}}(\operatorname{El}(c)\simeq X)$. The codes can live one level up. A displayed telescope consists of represented entries and can exist before its total space has a code.

**Proposed rule.** Given an independently justified essential display, represent the space of substitutions back into it from each proper prefix that fix that prefix. Retain the witness of agreement and the original object level. The stronger global version `Public.Closure` asks for this over arbitrary displayed boundaries $r:X\to Z$ and displayed extensions $Y$ over $Z$.

$$
\operatorname{Over}(r,Y)=
\sum_{h:X\to\sum_{z:Z}Y(z)}(\operatorname{pr}_1\circ h=r)
\simeq \prod_{x:X}Y(r(x)).
$$

`Triangle.classify` pairs a section with $r$ in one direction and transports the second components along the boundary equality in the other. This calculation uses the metatheory. The rule asks for a **public code** for its result.

For a single display $(a:A,p:P(a))$, `At.Prefixes` needs only two instances.

| Prefix held fixed | Substitutions | Universal property for every test type $C$ |
|---|---|---|
| Empty context $1$ | Points of the total space $L(P)$ | $\operatorname{Hom}(L(P),C)\simeq \operatorname{Hom}(P,\Delta C)$ |
| Owner $A$ | Sections $R(P)$ of the projection | $\operatorname{Hom}(C,R(P))\simeq \operatorname{Hom}(\Delta C,P)$ |

Here $\Delta$ is reindexing along the projection to the base. The two comparisons give $L\dashv\Delta\dashv R$ when supplied uniformly. `carry` transports the local requirement along equivalences of the **marked** owner and its fibers. `Adjoints` checks naturality in both variables and base substitution for varying owners. The proof does not identify different public code names, recover a lost boundary from an unmarked total space, or establish invariance of a particular history verifier.

With a code for $1$, `derive` obtains both coding operations from global closure. Conversely `assemble` flattens finite telescopes using totals and represents the solution space using sections. Thus this formulation is exactly as strong as both coding operations in this model. `UnitOnly.closed` and `UnitOnly.no-two` show that closure is compatible with a single code and no two-point type.

### What happens at the founding owner?

[SectionProbe.agda](SectionProbe.agda) assumes a pointed owner $(A,a)$, small constant families, pointwise arrow families, all family maps and a split section operator $E_P:P(a)\to\prod_x P(x)$ with propositional computation at $a$. Naturality just for maps from the constant unit family is equivalent to two open equations for the same operator,

$$
 E_{\Delta A}(a)(x)=a,\qquad E_{\Delta A}(a)(x)=x.
$$

Test the constant and variable sections. Together the equations contract $A$ to $a$. Transport then shows that sections agreeing at $a$ agree everywhere. Applying $E$ to arrow families gives both adjoints as evaluation at $a$, with inverse transposes, naturality and triangle identities up to pointwise equality. No public identity motive or function extensionality is used. The two-point example with equal endpoint types satisfies the split computation rule and fails this test.

There is a stronger check on novelty. `At.Contracted.reuse` in [SubstitutionObjects.agda](SubstitutionObjects.agda) takes just a contraction and a code for $P(a)$. Since $1\simeq A$, that very code represents **both** the total space and the sections. The code equalities `same-left` and `same-right` hold by reflexivity. This is a semantic example. Exporting the maps and their computation rules in the founding grammar is a separate demand. The archived point computation gives no open judgmental equality $x=\star$, and arrow-valued motives cannot be silently assumed before their formation rule is public.

## 3. The fixed-jet test at the other end

Let $T$ be the jet actually sealed at $M_9$, with unit $\eta_B:B\to TB$. Write $L(T)$ for the six remaining fields of the companion `HorizontalLiftPkg` after fixing its `jetData` to $T$. The negative audit tests a connection for **every** jet. The positive package chooses the identity jet. A proof of $\neg\prod_T L(T)$ and a witness of $\sum_T L(T)$ do not decide $L(T_{\rm sealed})$.

[FixedJet.agda](FixedJet.agda) transcribes the eleven jet fields and fixes that index. **$L(T)$ is inhabited exactly when there is a uniform map**

$$
 r_{B,x,y}:(\eta_B x=\eta_B y)\to(x=y),\qquad
 r_{B,x,x}(\mathsf{refl})=\mathsf{refl}.
$$

* `recover` applies the forward connection on the small family $P(z)=(x=z)$ to reflexivity. The identity law gives the displayed normalization. Path induction gives $r(\operatorname{ap}_\eta p)=p$.
* `build` uses ordinary path induction along $r(\alpha)$ to transport any family, pairs the result with the endpoint, and composes two loop actions. These implications concern inhabitation. No uniqueness of all the record fields is assumed.
* `pull` transports inhabitation backward along a comparison preserving the unit propositionally. In particular two such comparisons in opposite directions preserve the answer. `from-evaluation` suffices even for an opaque jet if the public grammar supplies $e_B:TB\to B$ and $e_B(\eta_B x)=x$ together with the needed path rules.

The all-family quantifier matters for `recover`. A second test covers even a **single** twisted family. For any normalized dependent action $a$ on that family, path induction gives

$$
 a(x,y,\operatorname{ap}_\eta p,v)=\operatorname{transport}_P(p,v).
$$

Therefore a loop killed by $\eta$ must act trivially. This argument uses neither flat descent nor a composition axiom. On the double cover of the circle classified by the Boolean swap, ordinary transport flips the sheets by univalence.

| Reading of the predecessor | Checked consequence |
|---|---|
| Concrete companion jet $TB=(1\to B)$, $\eta(x)(u)=x$ | $r(\alpha)(i)=\alpha(i)(\star)$ supplies the entire package. Every normalized action agrees pointwise with ordinary transport on these paths, and `reader-holonomy` proves the flip. With those equations and the necessary path rules available, this transport is already derivable. |
| Constant jet $TB=1$ | The same eleven fields hold. Its unit kills the circle loop. Even a normalized action on that one cover is impossible. Hence no construction can work uniformly from the eleven fields alone. |
| Particular opaque sealed jet | Check the actual exported equations and permitted derivations. The ambient implementation alone does not certify a public derivation. Without that evidence or a complete negative certificate the disposition remains `Unknown`. |

A further control, `constant-readout`, leaves `conn` unchanged and sets `holonomyLoop` to the identity everywhere. All six fields still check, while `connection-still-flips` proves that the actual connection swaps the sheets.

### The repaired contract

[Connection.agda](Connection.agda) fixes $q=(T,B,P,x,\ell,v)$ before a candidate is chosen, with $\ell:x=x$ in $B$ and $v:P(x)$. A connection is a family of equivalences $k_{yz}(\alpha):P(y)\simeq P(z)$ for $\alpha:\eta_B y=\eta_B z$, normalized at reflexivity. The lift pairs $z$ with the transported point. Holonomy and the two-loop observable are computed from the same $k$. A payment requires

$$
  k_{xx}(\operatorname{ap}_{\eta_B}\ell)(v)\ne v.
$$

`bad-readout-rejected` rules out the independent identity readout. `Relabel` preserves the moved-point test by conjugating the action and transporting the input. Composition on arbitrary jet triangles is an additional property, proved for descended families. The all-family version `Global` still requires and suffices for the pointed path retraction above.

Path induction fixes the observation on base loops. The new question is whether that action extends to **all paths between images**. `Problem.complete` and `Payment.observed` separate this extension from the existing motion of the family. Three controls show why the distinctions matter.

* [JetSeparation.agda](JetSeparation.agda) uses the same eleven-field jet (groupoid truncation) and the same base $S^1\times\operatorname{Susp}(S^1)$ throughout. A double cover from the first coordinate has compositional transport and flips the sheets. Paths from the north pole to the second coordinate admit no normalized action. Such an action would recover every meridian label from a path in the truncated base, making the circle a retract of a set. The swap refutes that conclusion.
* [ExtraTransport.agda](ExtraTransport.agda) gives two compositional actions with the same observed flip for the projection $S^1\times 2\to S^1$. They differ on a path of images with no base path. A fiber relabeling interchanges the choices and precludes a fixed cross-component map. This is a local test, with no claim that this projection is a natural jet on every type.
* [PaymentCode.agda](PaymentCode.agda) uses global substitution closure plus codes for $1$, the empty type, paths, $B$, $TB$ and the fibers of $P$. It codes the payment at the original object level, using contractible fibers to express equivalences. `Control.uninhabited` gives a code in the full interpretation for the impossible constant-jet case. Forming the question proves neither feasibility nor a need for new public machinery.

`Ledger` fixes the request throughout. Live debt needs verified use and a proof that no payment is derivable before extension. Discharge needs a payment with a replay after extension. An old payment excludes debt, impossibility excludes discharge, and translating all replays back to the old basis precludes advance. The host must supply the origin and public derivability predicates for the linked histories. An unresolved search provides no negative certificate.

## 4. Consequences for a blind run

To force the joint layer, the founding history still has to justify the essential display and the two boundary tests, establish which public operations are missing, and settle the shared unit computation. It must also generate the inductive clients. At the other end it must supply a positive use and certify non-derivability at the actual sealed jet. Neither an absent receipt nor a successor name supplies these witnesses.

The seven-rule experiment targets a circle immediately after the joint layer. Paper 1 instead puts natural numbers and binary trees there. The separate U8 experiment takes earlier macro candidates from an archived branch and explicitly gates the connection on a jet and a fibration. Its `SPlus` trace also includes a nonempty-list round before `PathP` and six further rounds after `M10`, reaching its depth limit. This is evidence about a ranked candidate pool. It cannot certify the paper's exact blind sequence or a debt-free halt. The conclusions here do not rule out all possible richer laws.

## 5. Open selection after discharge

[Paper 0 §5.6](../../../papers/foundations_reality.tex#L376) allows contextual sufficiency to change when no inherited obligation remains. The existing [halt theorem](../LawV2/ContextualInternalizationAndCensus.agda) excludes a positive-cost **demand-connected** step when every question is already derivable. The new selection branch compares open offers after a certified clear census.

| Module | Mechanized result |
|---|---|
| [Marginal](Marginal.agda) | A newly executable query needs a linked answer and old refutation. Rollback excludes gain. Recoding preserves audited threshold counts for distinguishable observations under explicit compatibility hypotheses. |
| [TwoRegimes](TwoRegimes.agda) | Recover the guarded debt test before independent primeness and dominance checks. Prove finite open progress, conditional invariance including aliases, and show how an old sterile payment can lead to two eligible open choices. Using every paid clause in one proof alone does not establish primeness. |
| [Founding](Founding.agda) | For the one-constructor contract with old opacity and the local response available separately, unrelated offers and padded payments fail. Reopening the successor recovers the linked computation. |
| [JointStep](JointStep.agda) | Under a linear scaled threshold, if costs are superadditive and gains subadditive then any sufficient pair has a sufficient member. |
| [Convergence](Convergence.agda) | With persistent decidable tests, residual sufficiency implies equality of terminal profiles up to mutual inclusion. Two commuting offers with an overlapping gain can fail this condition. |
| [Components](Components.agda) | Restrict and reassemble represented disjoint families using totals, unit, empty and decidable component labels. |
| [SetBarrier](SetBarrier.agda) | Set seeds, sums, sections, paths, well-founded trees and equivalent replacements preserve sethood at any depth. No base loop moves a value. |
| [Horizon](Horizon.agda) | In each bounded model of small positive-truncation-degree types, motion can coexist with a further strictly new transport comparison at the same universe level. The comparison also has an independent formulation without a motion premise. |

The [research report and trace explorer](../../../verification/paper1_two_regimes/README.md) document the cost model, scope of observation, remaining unproved bridges and reproducible results. The abstract equivalence theorems presuppose verified matches on histories, tests and costs. They do not supply an extractor for arbitrary presentations.

## 6. When does actualization owe a path?

[Read the investigation](Paths.md). Invariance admits indefinitely growing discrete models. A demand for an invariant member of an old orbit can force identifications. A demand to transmit values along every comparison can instead require distinct paths. The two demands have different tests.

| Module | Mechanized result |
|---|---|
| [DiscreteGrowth](DiscreteGrowth.agda) | Unique eligible growth at every finite horizon, preservation of old distinctions and trivial loop action. |
| [DependentReplay](DependentReplay.agda) | Extract paths from open dependent replay without univalence. Derive inverse laws for the comparison map under two computation tests. |
| [FreeComparison](FreeComparison.agda) | A finite test decides when given actions can run on a set base. A failed test forces distinct paths. Mutual simulation of a client can change the free completion. |
| [SymmetricChoice](SymmetricChoice.agda) | Supported choice under a swap requires equal images. A moving family can execute transport without a section. |
| [Involution](Involution.agda) | A circle and the classifying space of the order-two group execute the same flip. Only the latter realizes a nontrivial order-two loop. |
| [LocalClassification](LocalClassification.agda) | Classify marked 1-types by extension of prescribed fixed values and a faithful client for the return. |
| [FiniteClocks](FiniteClocks.agda) | Detect all positive powers by arbitrarily large finite cycles or a record of occurrences. An order-two equation rules out a future three-state rotation on the same return. |

## 7. Commitment and public resistance

[Read the investigation](Commitment.md). A legal choice at one site can change the number of options at another while every loop of the shared record acts trivially. Reducing the whole system to one reference chart requires agreement on the relevant records, tests and updates. A moving return can coexist with globally shared records on the same diagram.

| Module | Mechanized result |
|---|---|
| [Commitment](Commitment.agda) | Legal integration, persistent facts, simulation under recoding, strict commitment, ancestry, distinguishability and countermodels. |
| [Resistance](Resistance.agda) | Two private commitments, a common public log, reciprocal changes in admissibility, irreversible branches and flat delivery in arbitrary frames. |
| [PublicTransport](PublicTransport.agda) | Single-chart reduction, shared sections, route tests, moving probes and the closure of generated records under transport-compatible acts. |
| [FirstMotion](FirstMotion.agda) | On a previously flat graph, localize new motion to a disagreeing additional comparison on inherited values or two fresh values on one orbit, under the stated hypotheses. |

The [independent triangle experiment](../../../verification/paper1_two_regimes/resistance.mjs) separates reciprocal constraints, moving bits and agreement on a global record.

## 8. Reconciliation after independent commitments

[Read the theorem and its limits](Reconciliation.md). An admissible overlap can have several inequivalent realizations even when the two local histories are fixed. The decisive question is whether admission may already use the relation between the two private marks. The [finite check](../../../verification/paper1_two_regimes/reconciliation.mjs) computes the equivalence classes with up to seven positions per site.

| Module | Mechanized result |
|---|---|
| [IndependentFork](IndependentFork.agda) | Irreversible private commitments in either order and independent changes of coordinates. |
| [PartialReconciliation](PartialReconciliation.agda) | A single shared position suffices under explicit symmetry and retention hypotheses. |
| [Reconciliation](Reconciliation.agda) | Reversible admission, equivalence under changes of presentation, stability under adding marks, and lower bounds on representations. |
| [TwoPins](TwoPins.agda) | Exact classification of two-position policies and a one-bit implementation at fixed endpoints. |
| [ComparisonData](ComparisonData.agda) | Shared signature for reversible operations and two distinguishable outputs. |
| [ReconciliationTransport](ReconciliationTransport.agda) | A positive transport realization, distinct paths in every such realization, and a moving return. |

## 9. Occlusion and public authorization

[Read the proof and countermodels](Occlusion.md). A local relay can align two private marks without revealing the receiver's mark to the sender. A binding delivery promise at one input changes what must be admitted. For fixed public questions there is an exact graph criterion and an [independent finite diagnostic](../../../verification/paper1_two_regimes/occlusion.mjs).

| Module | Mechanized result |
|---|---|
| [PrivateFrames](PrivateFrames.agda) | Separate local encoding and decoding, indistinguishable views, alignment only and flat composition. |
| [OccludedReceipt](OccludedReceipt.agda) | One guaranteed delivery in two hidden states forces distinct comparisons under the stated symmetries. |
| [BoundaryScope](BoundaryScope.agda) | A remote update can withdraw a comparison. An outstanding authorization, a request argument and a permanent public mark have different consequences. |
| [PublicAuthorization](PublicAuthorization.agda) | Existential and universal public permissions, exact descent, and strict separation of three service guarantees. |
| [PublicMenu](PublicMenu.agda) | Graph reachability exactly characterizes entailment of permissions under target covariance and fixed public tests. |
| [MarkedMenu](MarkedMenu.agda) | A single hidden coincidence can force all comparisons when the other source positions are interchangeable. Includes a finite decision procedure. |

## 10. Sealing and private extensions

[What survives a seal?](Sealing.md) distinguishes structural fillers, weakening, interpretations of old observations and new permissions. It follows the first admitted unit computation and proves that a binding address can constrain which extensions are legal.

| Module | Mechanized result |
|---|---|
| [SealedSubstitution](SealedSubstitution.agda) | Public terms, contracts, grammars and linked discharges agree under substitutions agreeing on the old context. |
| [FreeObservation](FreeObservation.agda) | Old adaptive clients agree through a common interpretation. Provenance and persistence have different hypotheses. |
| [SealedDelivery](SealedDelivery.agda) | Exact decoder criterion, a private relay preserving the public equation, and the alternative between two comparisons and a blocked extension. |
| [Optional companion check](../../../verification/paper1_two_regimes/companion/SealingWitness.agda) | Structural factorization, the scope of active-site determinacy and direct tests of two archived records. |

## 11. Independent extension after a promise

[Can a private act survive someone else's promise?](Amalgamation.md) constructs joint contexts, replays private programs and derives two executable comparisons at a common prefix when matching requests can run in indistinguishable issuer views. The report also tests whether two selectable offers survive each other's acceptance.

| Module | Mechanized result |
|---|---|
| [SeparatedContexts](SeparatedContexts.agda) | Unique pasting for substitutions with a fresh block, preservation of separate checks and a mixed constraint that blocks pasting. |
| [OwnerExtension](OwnerExtension.agda) | Inherited motives replay through projection. All new motives require contraction of the new owner. |
| [LocalExtension](LocalExtension.agda) | Replay of certified finite programs at equal owner views with preservation of facts. |
| [PromiseMenu](PromiseMenu.agda) | Executable comparisons from one history and a constructive alternative between a split and decoding a private bit. |
| [GuardedFork](GuardedFork.agda) | A decidable, cumulative two-site protocol with both first moves and no joint realization of crossed choices. |
| [ResidualDebt](ResidualDebt.agda) | Sound publication settles old S0 roots. Later paid clauses require support on fresh live questions. |
| [OpenExtension](OpenExtension.agda) | An exclusive service meeting the price threshold can keep an atomic open proposal eligible. |
| [Optional typed check](../../../verification/paper1_two_regimes/companion/SchemaAmalgamation.agda) | Natural legal mediation for independent entries of the archived E-1 model, including a dependent face control. |

## 12. Binding delivery and recovery

[When does preservation force delivery?](Delivery.md) derives a transfer from a shared position and an old readback obligation. It distinguishes independent actual commitments from re-expression of an open request. The [optional Rust probe](../../../verification/paper1_two_regimes/companion/open-seeds.rs) checks the two seed positions and the three overlapping pairs in the ambient calculus.

| Module | Mechanized result |
|---|---|
| [FreeOverlap](FreeOverlap.agda) | The free joint realization identifies precisely the old shared origins. |
| [OccupiedSlots](OccupiedSlots.agda) | Independent populated pairs need a recoverable triple. A fixed receiving pair cannot recover an independently varying old value. |
| [SlotDelivery](SlotDelivery.agda) | Substitution-uniform readback forces exchange for two positions. Extra storage permits another implementation. |
| [SlotRoutes](SlotRoutes.agda) | The route actions differ exactly on distinct inputs, which cannot satisfy all three agreements simultaneously. |
| [SeedReadback](SeedReadback.agda) | The readback fragment respects substitution by induction. Native and authenticated seed returns have the same action. |
| [ThirdChoice](ThirdChoice.agda) | On three values there are exactly two lossless permutation-equivariant updates with a fixed shared position. |
| [SnapshotExchange](SnapshotExchange.agda) | Two successive strict commitments give two retained facts. Reusable copies and active exchange give distinct programs. |
| [PublicProfiles](PublicProfiles.agda) | Finite search derives a matching row from transferred prohibitions. Separating shared tests determine the action. |
| [OverlapCycle](OverlapCycle.agda) | Matching along partial interfaces yields a fixed return exactly on rows that extend to a coherent triple. |
| [RecordTriangle](RecordTriangle.agda) | Three local uses of two records give a moving return by shared-coordinate equality alone, with an optional fixed idle row. |

## 13. Recovery from a designated interface

[Where must the old answer remain readable?](Receiver.md) separates preservation of a public operation from access to its inputs. A [native probe](../../../verification/paper1_two_regimes/companion/receiver.rs) checks the smaller application context, its authenticated pullback and two indistinguishable receiving views.

| Module | Mechanized result |
|---|---|
| [ReceiverMinimal](ReceiverMinimal.agda) | A guarded, prime repair can require an extra field. Two readings of one eligible state need not serve the same clients. |
| [ReceiverSection](ReceiverSection.agda) | Naturality forces evaluation at the point. The full response restores sections pointwise and replays dependent seed clients. |
| [ReceiverSupport](ReceiverSupport.agda) | Two trials can force placement even with arbitrary auxiliary resources. A conditional left inverse characterizes the alternative for a different output coordinate. |
| [ReceiverRoutes](ReceiverRoutes.agda) | The least joint information, a lower bound for extra labels and the exact condition for a common decoder across reversible routes. |

## 14. Comparison as a public input

[Can a public client need the comparison itself?](Action.md) derives a test from an identity function with a fixed domain. It checks the actual [Unit computation](../../../verification/paper1_two_regimes/companion/action.rs) and gives [finite controls](../../../verification/paper1_two_regimes/action.mjs) for the size of a distinguishing family and for recoding several copies at once.

| Module | Mechanized result |
|---|---|
| [ActionClient](ActionClient.agda) | A fixed family with generic evidence cannot tell the computation proofs apart. Holding the input type fixed exposes their pointwise action. |
| [ActionWitness](ActionWitness.agda) | On one proof-relevant motive, two distinct computation families survive all self-equivalences. The returned function distinguishes them at every seed. |
| [ActionBare](ActionBare.agda) | In finite fibers, reindexing and bijections allow a response without transport. Covariance under all payload maps forces computation. |
| [ActionSquares](ActionSquares.agda) | One fixed coherence square determines the computation proof at a given seed. Each proof can also induce its own squares. |
| [ActionLift](ActionLift.agda) | Two comparisons extend to one prescribed result only when both deliver it. A common output for every identity test forces path equality. |
| [ActionSize](ActionSize.agda) | If a power-of-two period returns and its half moves a state, the orbit includes at least that many distinct states. |

## 15. Composition and public scope

[When must independently verified judgments compose?](Composition.md) asks whether the public rules already cover a checked operator and a separately authenticated operand. It tests a dependent result whose specialized type fails the stock check. The [reproduction instructions](../../../verification/paper1_two_regimes/README.md#composition) cover the optional proofs against the pinned companion and the experimental Rust verifier.

| Module | Checked result |
|---|---|
| [CompositionScope](CompositionScope.agda) | Relates safety of a section's graph to application. With arbitrary decoders, closure is equivalent to common refinements of views. Finite bundles give the least closed extension. |
| [CompositionSyntax](CompositionSyntax.agda) | Application, codomain substitution and the concrete Unit test commute with reindexing in the production raw syntax. The raw reduct alone can forget the target. |

The four additional modules in the [companion directory](../../../verification/paper1_two_regimes/companion/) use its literal LambdaUnit grammar. `CompositionLocal` specializes an old body from one exact premise. `CompositionBridge` derives general cut under a stronger equation license. `CompositionClient` and `CompositionDependent` check the operator, a reflexive deletion control and the dependent result.

## 16. Delayed use after the issuer exits

[What must survive when the issuer disappears?](Handoff.md) tests a public contextual rule with inputs supplied after saving and reopening. It distinguishes use of the same rule, delivery of a particular earlier answer and a universal property for all admitted responses.

| Module | Checked result |
|---|---|
| [HandoffSyntax](HandoffSyntax.agda) | Duplicating the retired variables detects dependence on private data. A retraction gives the public template. A linked Unit packet at a later input recovers the original seed. |
| [HandoffRepresentation](HandoffRepresentation.agda) | Given coverage, uniform preparation is equivalent to an operation that preserves and normalizes old responses. Splitting such an operation through an eligible carrier is equivalent to representation. |
| [HandoffControls](HandoffControls.agda) | Hidden tags separate availability, stable preparation and representation in three small substitution systems. |

The optional [HandoffClient](../../../verification/paper1_two_regimes/companion/HandoffClient.agda) proof checks reconstruction of the specified section against the pinned backend calculus, even under a fresh dependent binder. [Run the controls](../../../verification/paper1_two_regimes/README.md#delayed-use) to reproduce the finite classification and four-process CRP experiment.

## 17. Open Unit comparisons

[Does the public Unit rule force open uniqueness?](Point.md) checks whether the two comparisons of the same Unit response follow from its registered use, computation, dependent replacement and changes of presentation. It distinguishes a change of the whole assignment from keeping the evidence and changing its type.

| Module | Checked result |
|---|---|
| [PointSyntax](PointSyntax.agda) | Complete normalization for the open constant-motive fragment, an infinite sequence indistinguishable by closed substitutions and independence of the two added equations. |
| [PointModel](PointModel.agda) | An ordered contextual model with closed Unit canonicity and failure of both open comparisons. Even a retained seed can leave independent inputs unrecoverable. |
| [PointIso](PointIso.agda) | Invariance under all compatible order isomorphisms in a restricted family of codes. Commutation with two maps that ignore their argument would force the equations. |
| [PointTests](PointTests.agda) | One family with three inequivalent open result types, an exact criterion for the return computation and a separate control with small arrows. |

[Run the checks](../../../verification/paper1_two_regimes/README.md#open-unit-comparisons) for the finite census and the optional CRP-1 experiment before and after Functions.

## 18. Preserving a dependent input

[Must an independent input survive Unit elimination?](Suffix.md) studies which calculations remain binding when an independent input arrives after the Unit variable. Restriction, returning a value to the point and extending all dependent clients have different requirements. Even uniform extension along every finite dependent context can hold without small function representation.

| Module | Checked result |
|---|---|
| [SuffixClients](SuffixClients.agda) | Identity-client criterion over the declared histories, collision test, extension for results varying with the index, and two sufficient constructions for dependent results. |
| [SuffixSyntax](SuffixSyntax.agda) | Exact classification of which indexed answers recover an independent input in the direct grammar. Includes typed substitutions and a raw production translation. |
| [SuffixDisplay](SuffixDisplay.agda) | Monotone returns below the given input extend every dependent point client. A restricted model iterates this construction through finite contexts with prefix substitution and recoding tests. |
| [SuffixCriterion](SuffixCriterion.agda) | A single small client detects all dependent extensions for a class of growing fibers. A greatest old element test decides the condition. |
| [SuffixExample](SuffixExample.agda) | Recovering every generated value may fail despite point computation. It can also succeed while a dependent client with inhabited targets fails. |
| [SuffixSize](SuffixSize.agda) | The two projections alone cannot share a small function code and evaluator in the ordered model. |

[Run the checks](../../../verification/paper1_two_regimes/README.md#preserving-a-dependent-input) for the direct search and optional native experiment with a second dependent input and a specialized transport at an application.

## 19. Projection choice

[Does the choice of projection have to survive?](Choice.md) compares an earlier commitment to return a stored value with one to return a later argument. A specific choice can be replayed from a saved substitution. A common evaluator would also introduce a program with the choice still open.

| Module | Checked result |
|---|---|
| [ChoiceSyntax](ChoiceSyntax.agda) | A fresh query recovers the behavioral key. Literal packet replay distinguishes more. Earlier Unit inputs alone cannot implement both branches by substitution in one evaluator. |
| [ChoiceCover](ChoiceCover.agda) | An evaluator inside a substitution-generated menu covers the menu only if one original template already does. Factorization through the earlier prefix is invariant under commuting isomorphisms. |
| [ChoiceTelescope](ChoiceTelescope.agda) | A two-slot evaluator in the ordered model admits a stable normalization and an exact seven-action image in a larger category of frames. |
| [ChoiceShape](ChoiceShape.agda) | No finite telescope of the specified displays has the order required to represent this scope. |

[Run the checks](../../../verification/paper1_two_regimes/README.md#projection-choice) for the finite census, optional structural audit of the source and four-process native replay.

## 20. Images of substitutions

[Do public normalizations need a new image type?](Image.md) tests whether an operation already required by the founding grammar forces a new type for its fixed records.

| Module | Checked result |
|---|---|
| [ImageUnit](ImageUnit.agda) | Every idempotent direct Unit substitution splits, including calls that disappear only after another substitution. |
| [ImageRank](ImageRank.agda) | The number of retained Unit names is minimal. Two splittings differ by renaming modulo computation. |
| [ImagePayload](ImagePayload.agda) | Arbitrarily many dependent inputs at different indices of one fixed family admit a typed splitting. Fixed assignments factor uniquely. |
| [ImageIdle](ImageIdle.agda) | Changing the family cannot hide a surviving extra call on the sole seed after restricting to the image. |
| [ImageFamily](ImageFamily.agda) | The founding pair admits three idempotent classes in the direct grammar. Only the identity preserves the generic result type. |
| [ImageSection](ImageSection.agda) | When the generic response determines the earlier record and accepts rebuilding, every successful normalizer splits through that record. |
| [ImageLinked](ImageLinked.agda) | A linked section with fixed earlier parameters is retained or rebuilt. One live dependent call characterizes the registered body among sections built from the seed. |

[Run the checks](../../../verification/paper1_two_regimes/README.md#idempotent-substitutions) for the bounded census and the optional native experiments with replay, transport and comparison.

## 21. Computation routes

[Do the two computation orders have to agree?](Routes.md) follows the two reductions of the same nested Unit call. When converted evidence can enter the next step, the final evidence agrees. The requests to the verifier differ.

| Module | Checked result |
|---|---|
| [RoutesAction](RoutesAction.agda) | Compatibility with the outer action suffices. For path actions a single anchored test detects whether the two outer proofs fit together. |
| [RoutesExchange](RoutesExchange.agda) | One reversible exchange of inputs tests agreement when the relevant evidence can be compared and the transported spare inputs remain distinguishable. |
| [RoutesSeed](RoutesSeed.agda) | A three-state marked example separates the two computations. A criterion using recurrence on the forward orbit determines exactly when local rules can do so. |
| [RoutesDirect](RoutesDirect.agda) | For a chain of dependent calls with fixed Unit arguments, local compatibility controls all completed reductions. With inverse actions and discrete names it controls every typed route in either direction. |
| [RoutesHigher](RoutesHigher.agda) | A fixed pair of identical paths can have two distinguishable families of comparison witnesses in an external model. Fixing the reflexive case leaves a contractible choice. |

[Run the checks](../../../verification/paper1_two_regimes/README.md#computation-routes) for the finite census and optional native probe. The optional [RoutesClient](../../../verification/paper1_two_regimes/companion/RoutesClient.agda) proof checks both orders under the explicit mixed substitution rule.

## 22. Does forward composition supply a reverse?

[Reverse transport](Reverse.md) gives the precise obstruction and tests a small function-valued predicate against the same registered Unit equation.

| Proof | Result |
|---|---|
| [ReverseOrder](ReverseOrder.agda) | A first-order forward specialization admits return exactly when all inputs still read by the template are unchanged. |
| [ReverseClients](ReverseClients.agda) | A route-independent client separates every strict contraction. The bound can be made stable under further substitution. |

The [mixed proof](../../../verification/paper1_two_regimes/companion/ReverseClient.agda) checks the reverse function, both composites and their behavior under substitution. The [native probe](../../../verification/paper1_two_regimes/README.md#computation-routes) checks the permission boundary and the two endpoint bridges.

## 23. Where does a public client come from?

[Independent sealing and equivalence-invariance](Origin.md) can force a handoff under a checkable condition on the shared record. An additional observation and persistence of old operations are needed to distinguish alignments.

| Proof | Result |
|---|---|
| [OriginHandoff](OriginHandoff.agda) | Exact criterion for invariant acceptance, fixed-port delivery, two inverse laws and the cost of rewriting an arbitrary draft consumer. |
| [OriginOverlap](OriginOverlap.agda) | Local changes glue when their actions on shared data agree. Matching the consumer's allowed action characterizes compulsory acceptance. |
| [OriginLock](OriginLock.agda) | Two commitment orders, flexible and bound solitary controls, persistent obstruction and the symmetric conversion alternative. |
| [OriginCompetition](OriginCompetition.agda) | Exact disjunction on one pair. Simple arrows and schematic symmetry have the same atomic reach in the one-input calculus. |
| [OriginFuture](OriginFuture.agda) | Infinite isolated pairs and infinite detours require different numbers of individual exceptions. |
| [OriginCallback](OriginCallback.agda) | A reusable primitive suffices for one delayed return. Representing a family of reversible shifts is equivalent to representing the indexed responses. |
| [OriginSites](OriginSites.agda) | A split requires a symmetry fixing the old observation and moving the later mark. Retaining the corresponding old actions suffices. |
| [OriginBirths](OriginBirths.agda) | From two strict commitments and a retained test to two positions, an exchange, a Boolean retract and conditional path separation. |
| [OriginControls](OriginControls.agda) | Matching fork histories support singleton delivery, reversible private frames or a split under different shared observations. |

[Verification](../../../verification/paper1_two_regimes/README.md#multi-site-client-origin) includes the optional [OriginClient](../../../verification/paper1_two_regimes/companion/OriginClient.agda) proof for a primitive reverse.

## 24. Can an open commitment expose an old symmetry?

[Retention and open selection](Retain.md) tests an archived pair of actions under one fixed observation. In a four-state model every eligible reversible command gives a unique positive reading in each old fiber. Retaining only the set of executable tests loses which point was marked.

| Proof | Result |
|---|---|
| [RetainSeal](RetainSeal.agda) | Exact replay needs a distinction left in the record. One action bit suffices. The composed question is paid if the operations and their composition are licensed. |
| [RetainPaths](RetainPaths.agda) | Set codes, univalent paths and set-truncated path witnesses can replay the call. Loops of a set-truncated base cannot. The moving loop cannot fix the new mark. |
| [RetainOpen](RetainOpen.agda) | The original binary example breaks the flip exactly when the probe distinguishes the positions. Its eligibility judgments leave the probe unspecified. |
| [RetainFrontier](RetainFrontier.agda) | Exact finite conditions for at least one, or every, eligible proposal to expose an old pair. |
| [RetainFour](RetainFour.agda) | A fully specified open cone forces immediate distinction. Two commands with the same profile mark opposite points. |

[Run the controls](../../../verification/paper1_two_regimes/README.md#retention-and-open-selection) for the finite cones and the optional pinned V22 archive.

## 25. Can an invariant law integrate a symmetry-breaking choice?

[Covariant integration](Covariant.md) proves the exact stabilizer theorem and applies it to every old automorphism of the four-state history. The experiment also tests the transition from the founding boundary to a carrier and from an exercised command to contextual debt.

| Proof | Result |
|---|---|
| [CovariantSeal](CovariantSeal.agda) | An old change extends exactly across the conjugation square. A self-change of the integrated action must commute. |
| [CovariantFour](CovariantFour.agda) | Recoding transports the law, the tied winners and their marks. Rigid offers still allow a visible flip. |
| [CovariantIntegration](CovariantIntegration.agda) | Every winner leaves only the identity on states. There is no fixed concrete winner. |
| [CovariantFirst](CovariantFirst.agda) | Applies the frontier criterion to the first gain satisfying a property, before an old pair exists. |
| [CovariantProps](CovariantProps.agda) | Two distinct universe codes and both adjoints are compatible with all small public fibers remaining propositions. |
| [CovariantAudit](CovariantAudit.agda) | A finite closure algorithm decides the original eligibility judgment and extracts programs for all six rows. |
| [CovariantCapacity](CovariantCapacity.agda) | Old unary words fail. Archived replay pays the comparison. Reusable codes for the entire family need six slots. |
| [CovariantCL5](CovariantCL5.agda) | Conditional hard payment leaves the origin of contextual use external. With full case access all six rows are old. |

[Run the diagnostic](../../../verification/paper1_two_regimes/README.md#covariant-integration-and-the-founding-boundary) for orbit counts, first-hit histories and threshold controls.

## 26. What does a seal actually hide?

[Opaque access](Opaque.md) closes the bounded investigation. In [OpaqueAccess](OpaqueAccess.agda) a receiver knows the isomorphism class of a signature with a reader and a flip. Every uniform Boolean observation factors through the visible coordinate. Adding a named command permits a covariant observation of the other coordinate. [SealingWitness.Policy](../../../verification/paper1_two_regimes/companion/SealingWitness.agda) checks why the raw admissibility record by itself leaves the export decision open. These tests do not derive a physical horizon restriction.

## Evidence and reproduction

The Agda proofs can be checked without the companion Rust projects. From `proofs/agda` with Agda 2.8.0, run

```powershell
foreach ($file in Get-ChildItem -Path 'Wall1/*.agda' -File) {
    if (Select-String -Path $file.FullName -Pattern 'OPTIONS.*--cubical(\s|$)' -Quiet) {
        agda --transliterate --no-default-libraries -l cubical-0.9 -i . $file.FullName
    } else {
        agda --transliterate --no-libraries -i . $file.FullName
    }
    if ($LASTEXITCODE -ne 0) { throw "Check failed for $($file.Name)" }
}
```

Four hundred forty-nine modules use `--safe --without-K`, including the small `--cubical-compatible` comparison signature. The twenty-three Cubical modules use `--safe --cubical --guardedness` and require the registered `cubical-0.9` library. All 472 are separate from the thirteen production modules. The ten optional companion modules are counted separately. The numerical experiments are separate finite implementations. The optional native probes check a narrow class of Rust judgments. A Rust-to-Agda adequacy theorem and an integrated replay of autonomous selection remain open.

### Sources inspected

* `atomic-m1-integrated/docs/open_s0/` — `m1_integrated/RESULT.md`, `source_adequacy/source.json`, `pf_causal_typed/result.json` (the three source judgments and 15 uses), `fresh_head_admission/RESULT.md`. Supplied boundary digest `blake3:4ca5ab35cee3dd5b4773370648fdf5b02fb65a697ac7dee2603ad2ac3c4705d4`.
* The same directory contains `fixed_adjunction_v4/result.md`, `pen_unit_audit/RESULT.md` and `pen_contextual_rules/RESULT.md` on the owner-specific adjunction, the open unit judgment and which motives are licensed.
* `atomic/crates/pen-gf2-agda/src/` — `translator.rs` lines 3196–3367 (`fiberJetTower`), `gf2_v2.rs` lines 4084–4234 (models, counterexample and package). `atomic/crates/pen-engine/src/o7m4_synchronized_runner.rs` lines 625–660 record the jet receipt. A receipt by itself does not specify which implementation equations are public.
* `atomic/crates/pen-gf2/` — `tests/u8_blind_connection_shootout.rs` lines 255–312 and `src/u8_connection_arena.rs` lines 20–89. See also `atomic/docs/261124_u8_blind_results.json`, `unified_arena.tagged_layer_path_ready.rollout_s_plus`.
* In this repository [the contextual compiler](../LawV2/ContextualInternalizationAndCensus.agda) takes the two use flags as input, and [the connection compiler](../LawV2/FiberTransportDebtV6.agda) takes the use and non-internalization flags as input. Their congruence proofs assume equal input lists. Extracting those inputs from equivalent histories is a separate step.
