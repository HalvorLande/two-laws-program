# Wall 1 progress

**13 December 2026 · Paper 1 v1.2.0** now reports the selection, access, reconciliation and fixed-jet results. [Read the paper](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf) or start with the [proof map](README.md#paper-1-v120). **The origin of the public questions remains open.** A regulative law can leave ties, and in the four-state model no invariant choice of a concrete winner exists.

From $\mathcal U_0:\mathcal U_1$, $1:\mathcal U_0$ and $\star:1$, which public operations can be justified from the resulting history itself? Which capabilities are inevitable across all maximal histories? [Paper 1, §§3.3–3.6](papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L164) and [Technical Postscript 3d](papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L465) distinguish this problem from reproducing a preassigned sequence. No founding experiment has autonomously generated the proposed spine through $M_{10}$ with its universe levels respected and premature halts excluded. [Paper 0](papers/foundations_reality.tex#L416) leaves the choice among eligible continuations open. The [research index](proofs/agda/Wall1/README.md) gives the details across 26 investigations.

## 1. What can activate a debt?

For a public question and a capability at its actual levels, write $t$ for the pair. Let $W(u)$ witness a successful replay after deleting the capability from presentation $u$. The strongest invariant trigger sound for individual deletion is

$$
\operatorname{Must}(t)\iff \forall u\sim t,\ \neg W(u).
$$

[EssentialUse.agda](proofs/agda/Wall1/EssentialUse.agda) proves invariance and maximality for a supplied equivalence relation. One successful replay refutes necessity across the class. A positive result from finite search requires a coverage proof. Alternatives can also make each operation individually dispensable while leaving a disjunctive obligation.

A working verifier must connect three kinds of evidence.

1. **Origin.** Identify an exercised public question, its shared premises, levels and linked computation. Checking the implementation of an answer alone cannot create its own demand.
2. **Necessity and debt.** Establish what every equivalent replay must preserve and certify that the sealed basis lacks the required interface.
3. **Payment.** Supply a verified extension answering that same question. If every answer translates back into the old basis, the proposed advance fails the [first-step test](proofs/agda/Wall1/FirstStep.agda).

An unresolved search leaves the question open. It licenses neither a debt claim nor a halt. The existing [contextual compiler](proofs/agda/LawV2/ContextualInternalizationAndCensus.agda) and [transport compiler](proofs/agda/LawV2/FiberTransportDebtV6.agda) still take crucial use or non-internalization evidence as inputs.

## 2. What the founding acts can force

The first client asks for a section of $P$ through $b:P(\star)$ and a computation at $\star$ for that very section. The [archived-source audit](verification/paper1_two_regimes/choice-source.mjs) checks this linkage.

| Finding | Consequence for activation |
|---|---|
| [Founding replay and level audit](proofs/agda/Wall1/README.md#2-a-decisive-test-at-the-supplied-three-acts) | With telescopes available, the question can be posed without a dependent sum. The archived spelling uses product formation and application at $(0,0)$ and $(0,1)$. Packaging the parameters cannot make a sum indispensable. |
| [Adjoint independence](proofs/agda/Wall1/AdjointIndependence.agda) and [substitution objects](proofs/agda/Wall1/SubstitutionObjects.agda) | A split reindexing alone forces neither adjoint. In the decoded-family model, representing all substitutions fixing each boundary yields both adjoints by their universal properties. Global closure is equivalent to having both coding operations. A universe containing only Unit can satisfy it. |
| [Section probe](proofs/agda/Wall1/SectionProbe.agda) and [open Unit comparisons](proofs/agda/Wall1/Point.md) | Under the stated naturality assumptions evaluation at the point supplies both adjoints. For a contractible owner the same fiber code can serve both. Computation at the point alone leaves the required open comparisons unsettled. |
| [Two-regime selection](proofs/agda/Wall1/TwoRegimes.agda) and [convergence](proofs/agda/Wall1/Convergence.agda) | Open offers can resume growth after a certified clear census. The [bounded runs](verification/paper1_two_regimes/README.md) depend on costs, observations and permitted extensions. Even terminal capabilities can differ. |

The first unresolved transition is already here. What independently requires the two boundary tests, and what makes their answers new public capabilities? The subsequent inductive clients also need a source.

## 3. When does public use require paths?

**A useful positive result emerged from reconciliation.** If independently committed contexts must retain their legitimate local operations, one shared position can suffice to force inequivalent comparisons between the same endpoints. A retained input on which the operations disagree witnesses the distinction. Requiring all those operations to act by transport then forces distinct paths. See [PartialReconciliation](proofs/agda/Wall1/PartialReconciliation.agda), [ReconciliationTransport](proofs/agda/Wall1/ReconciliationTransport.agda) and the [hypotheses and controls](proofs/agda/Wall1/Reconciliation.md).

The conditions matter. [DiscreteGrowth](proofs/agda/Wall1/DiscreteGrowth.agda) allows continuing invariant growth with trivial loop action. [SetBarrier](proofs/agda/Wall1/SetBarrier.agda) shows why the specified closure operations on set-valued seeds cannot produce moving loops. [DependentReplay](proofs/agda/Wall1/DependentReplay.agda) extracts a path from sufficiently natural dependent replay. Its anchored identity test is an external assumption until licensed internally.

The subsequent investigations traced where a binding observation could come from.

| Question | Result and evidence |
|---|---|
| Does sealing preserve access through private extensions? | [SealedSubstitution](proofs/agda/Wall1/SealedSubstitution.agda) preserves the linked public record under agreeing substitutions. [SealedDelivery](proofs/agda/Wall1/SealedDelivery.agda) gives the recovery criterion. A surviving equation alone does not guarantee a receiver can execute its previous decoder. See [Sealing](proofs/agda/Wall1/Sealing.md) and [Occlusion](proofs/agda/Wall1/Occlusion.md). |
| Can independent promises force a specific action? | [Independent extension](proofs/agda/Wall1/Amalgamation.md), [delivery](proofs/agda/Wall1/Delivery.md) and [receiver access](proofs/agda/Wall1/Receiver.md) identify when uniform recovery forces an exchange or a designated position. Extra storage or a different permission can change the conclusion. |
| Must a program or a comparison itself be represented? | [Comparison action](proofs/agda/Wall1/Action.md) and [composition](proofs/agda/Wall1/Composition.md) separate verified inputs from permission to combine them. [HandoffRepresentation](proofs/agda/Wall1/HandoffRepresentation.agda) characterizes representation given coverage, stable normalization and a splitting through an eligible object. [Dependent inputs](proofs/agda/Wall1/Suffix.md) and [projection choice](proofs/agda/Wall1/Choice.md) show when retaining a substitution already suffices. |

## 4. Latest results on normalization and computation order

[ImageUnit](proofs/agda/Wall1/ImageUnit.agda) and [ImageRank](proofs/agda/Wall1/ImageRank.agda) prove that every idempotent substitution in the direct Unit grammar splits through a minimal set of coordinates, unique up to renaming. [ImagePayload](proofs/agda/Wall1/ImagePayload.agda) extends splitting to arbitrarily many dependent slots of one fixed family. On the founding pair, [ImageFamily](proofs/agda/Wall1/ImageFamily.agda#L223) finds three classes in the direct grammar. Only the identity preserves the generic result type. [ImageLinked](proofs/agda/Wall1/ImageLinked.agda#L375) characterizes the registered section by one remaining dependent call. The [image report](proofs/agda/Wall1/Image.md) explains why a representing context still need not be a single small type.

For $a=r(\Delta P(\star),b,\star)$ and $w(y)=r(P,y,\star)$, compare

$$
w(a)\longrightarrow a\longrightarrow b,\qquad
w(a)\longrightarrow w(b)\longrightarrow b.
$$

The [native probe](verification/paper1_two_regimes/companion/routes.rs) checks the individual transports. Using the first converted judgment as the next premise requires a further inference. With that inference, [RoutesClient](verification/paper1_two_regimes/companion/RoutesClient.agda#L118) proves identical terms and result types for dependent continuations. The [derivation histories remain distinct](verification/paper1_two_regimes/companion/RoutesClient.agda#L291) under every admitted mixed substitution.

[RoutesAction](proofs/agda/Wall1/RoutesAction.agda#L67) supplies the naturality square by path induction when the outer proof is one generic homotopy. [RoutesDirect](proofs/agda/Wall1/RoutesDirect.agda#L620) extends local agreement to all typed routes for reversible actions with discrete names in the specified reduction grammar. [RoutesSeed](proofs/agda/Wall1/RoutesSeed.agda#L143) gives a three-state counterexample under weaker invariance. [RoutesHigher](proofs/agda/Wall1/RoutesHigher.agda#L56) shows that the comparison witness itself can carry information in a richer external universe. No inspected founding client independently requires that witness. See the [full route analysis](proofs/agda/Wall1/Routes.md).

## 5. What has been repaired at the horizon?

The [repaired contract](proofs/agda/Wall1/Connection.agda) fixes the sealed jet $T$, base, family, loop and input before choosing a payment. The lift and holonomy must come from the same normalized connection. The outstanding problem is extension to **all paths between jet images**.

* [FixedJet](proofs/agda/Wall1/FixedJet.agda) characterizes the all-family package by a normalized retraction from paths of images to base paths. Evaluation supplies it for $TB=(1\to B)$ when the required rules are public. The constant jet satisfies the same eleven fields yet kills a loop whose transport swaps sheets.
* [JetSeparation](proofs/agda/Wall1/JetSeparation.agda) gives opposite outcomes for two families with the jet and base fixed. [PaymentCode](proofs/agda/Wall1/PaymentCode.agda) can represent even an impossible payment question.

The actual $M_9$ export, a witnessed client and a basis-relative non-derivability certificate are still required to establish live $M_{10}$ debt.

## 6. What independent commitments force

**Forward composition alone does not force reversibility.** [ReverseOrder](proofs/agda/Wall1/ReverseOrder.agda) proves that a first-order specialization can be reversed exactly when every argument still read by the expanded template stayed unchanged. A fresh $D$ retains the call in $D(w(b))$. [ReverseClients](proofs/agda/Wall1/ReverseClients.agda) gives a coherent forward client with evidence at $D(b)$ and none at $D(w(b))$, and a version stable under further substitution.

With $Q(y)=D(y)\to D(w(b))$, transporting the identity forward produces a reverse function. [ReverseClient](verification/paper1_two_regimes/companion/ReverseClient.agda) checks both typed composites, their beta steps back to the input and stability under mixed substitution. The [native control](verification/paper1_two_regimes/companion/routes.rs) checks permissions and endpoint bridges. The [report](proofs/agda/Wall1/Reverse.md) separates these results from an assertion of symmetric conversion.

**The multi-site conjecture is conditional.** [OriginHandoff](proofs/agda/Wall1/OriginHandoff.agda) and [OriginOverlap](proofs/agda/Wall1/OriginOverlap.agda) characterize exactly when every invariant policy accepting direct matches must accept a changed producer. In the overlap model, the producer change must agree on shared data with an allowed self-change of the consumer. A fixed-port delivery promise then yields a reverse. Faithful readback and an injective forward action give both inverse laws. [The controls](proofs/agda/Wall1/OriginLock.agda) show that one owner can already be bound and two can coordinate before sealing. If judgmental conversion already acts symmetrically, the same witness serves both slots.

**The handoff does not select Functions.** [OriginCompetition](proofs/agda/Wall1/OriginCompetition.agda) proves an exact disjunction for one pair. Uniform symmetric replay and simple arrows answer the same atomic questions in a one-input calculus. The [bare reverse](verification/paper1_two_regimes/companion/OriginClient.agda) can wait for later data. [New computations](proofs/agda/Wall1/OriginFuture.agda) defeat a finite menu on isolated pairs. [Callbacks](proofs/agda/Wall1/OriginCallback.agda) require function-like representation under a stronger coverage requirement.

**The common observation determines which comparisons remain possible.** [OriginSites](proofs/agda/Wall1/OriginSites.agda) and [OriginBirths](proofs/agda/Wall1/OriginBirths.agda) show how a symmetry preserving the older record can move a later mark. Retaining the actions and testing that mark gives a binary distinction, with distinct paths if realized as transport. Fixing the same faithful readout across all links rules out the split. [The same independent histories](proofs/agda/Wall1/OriginControls.agda) support both outcomes under different permissions. Nothing here installs Bool or a moving loop at the three-act boundary.

## 7. Can open selection expose an older symmetry?

**A fixed archived replay distinguishes information loss from the choice of representation.** The [V22 check](verification/paper1_two_regimes/retain-archive.mjs) gives two identical old readings and opposite answers to the same later swap-read query. [RetainSeal](proofs/agda/Wall1/RetainSeal.agda) shows why a coarse record fails and one bit suffices. [RetainPaths](proofs/agda/Wall1/RetainPaths.agda) also recovers the call by univalent transport. Truncating the witness space to a set still works. Keeping only loops of the set-truncated base fails.

**A bounded interaction theorem holds.** [RetainFour](proofs/agda/Wall1/RetainFour.agda) offers every permutation on the four states at equal cost. All eight winners single out one point in each old fiber. The selected command must be retained to recover which point. [The controls](verification/paper1_two_regimes/retain.mjs) include one unrelated winner that breaks inevitability and a symmetry-preserving restriction that prevents any split. [RetainFrontier](proofs/agda/Wall1/RetainFrontier.agda) gives the finite criterion. Exposure is possible exactly when some sufficient prime exposes. It is forced across ties exactly when every blind sufficient prime has a strictly better prime rival, with a separate existence check.

The [original open example](proofs/agda/Wall1/RetainOpen.agda) leaves the link from services to the old positions unspecified. V22 supplies contract variants and the new experiment supplies a command field. Neither is a recorded consequence of the three acts. When replay and composition already answer the new question, the distinction itself leaves no unpaid delivery debt.

## 8. Covariant integration, founding growth and CL5

**An invariant law can have no invariant concrete winner.** [CovariantSeal](proofs/agda/Wall1/CovariantSeal.agda) proves that an old symmetry $h$ transports the chosen command $g$ to $hgh^{-1}$. It survives as a self-symmetry exactly when $hg=gh$. [CovariantFour](proofs/agda/Wall1/CovariantFour.agda) transports the actual selection law and each chosen mark. [CovariantIntegration](proofs/agda/Wall1/CovariantIntegration.agda) proves that every four-state winner has trivial stabilizer on states. The eight named winners form two orbits of four. Rigid commutation still allows a visible flip while preventing any exposure of the hidden pair. A global section on the old unmarked family really does need the commutation square.

**A second universe code can leave every small fiber thin.** [CovariantProps](proofs/agda/Wall1/CovariantProps.agda) constructs two such models closed under both adjoints. [CovariantFirst](proofs/agda/Wall1/CovariantFirst.agda) applies the frontier proof to the creation of a new observable. In the [twenty founding configurations](proofs/agda/Wall1/Covariant.md#replaying-the-founding-experiment) the unique first payment repairs Unit. None forces a finite table of width at least two on the first open step. Eighteen reach widths two, four and six on every maximal history. An extra scale experiment forces the binary table with dependent totals at observation bounds eight and twelve, and halts at six.

**Essential use of a command leaves the origin of contextual debt open.** [CovariantAudit](proofs/agda/Wall1/CovariantAudit.agda) decides eligibility by finite closure for all word lengths. [CovariantCapacity](proofs/agda/Wall1/CovariantCapacity.agda) proves that deleting the command loses the observed distinction. The existing action bit and new command already pay the replay question. Handing off any balanced reading before its input needs at least six codes. [CovariantCL5](proofs/agda/Wall1/CovariantCL5.agda) checks a conditional hard payment for that stronger request. The same missing interface and repair work under either label. Only a separately supplied contextual classification gives live CL5 debt.

**Combining the two experiments changes the prediction.** The binary table and dependent totals already supply six slots. If both coordinates are public and finite cases compose, the receiver can tabulate all six readings before receiving the new command. [PublicCases.halt](proofs/agda/Wall1/Covariant.md#5-putting-the-two-experiments-together) proves a relative halt in that command cone.

## 9. What does opaque sealing itself require?

**The receiver theorem is exact.** In [OpaqueAccess](proofs/agda/Wall1/OpaqueAccess.agda) a receiver has an abstract carrier, a visible reader and a flip. It even knows their isomorphism class. With no chosen coordinates every uniform Boolean observation factors through the visible bit, and every function of that bit occurs. A uniform global endomap must commute with the flip. A named parameter can transform to a conjugate sibling and expose the second bit while every old reader still works.

**Opacity enforces the chosen signature.** [SealingWitness.Policy](verification/paper1_two_regimes/companion/SealingWitness.agda) varies the algebraic export flag without changing structural clauses or trace export in the pinned raw record. The [access note](proofs/agda/Wall1/Opaque.md) explains the exact scope. This provides a structural analogy with the First Cut in Paper 2. The export policy and its physical interpretation require independent justification.

## 10. Research decision and verification

Pause the finite experiments. The [next research priority](research_priorities.md) is a prospective test of the compression claim in Paper 4. If Wall 1 resumes, begin with one universe-polymorphic exported judgment. Derive its indispensable logical use and the absence of a public interface at the correct level before registering any CL5 obligation.

The latest full run passed **140 Agda modules** (13 production and 127 Wall 1), generated replay, six JavaScript tests, ten optional companion proofs and ten native probes. The finite diagnostics include [one million Unit substitutions](verification/paper1_two_regimes/image.mjs), [17,066 marked inputs plus 256 transport squares](verification/paper1_two_regimes/routes.mjs), [531,441 graph and reverse-grant combinations](verification/paper1_two_regimes/origin.mjs), [all four-state commands](verification/paper1_two_regimes/retain.mjs) and the [orbit and founding replay](verification/paper1_two_regimes/covariant.mjs) across 5,523,888 maximal histories counted over the twenty configurations. These checks establish results in the stated scopes. A general correspondence between the Rust checker and the Agda models remains open.

Run the [verification script](verification/paper1_two_regimes/verify.ps1) from the repository root. The [reproduction guide](verification/paper1_two_regimes/README.md#reproduction-and-trust-boundary) gives dependencies and optional companion inputs.

```powershell
./verification/paper1_two_regimes/verify.ps1
```
