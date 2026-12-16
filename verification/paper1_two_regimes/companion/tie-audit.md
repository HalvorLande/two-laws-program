# Does a later coincidence require the original witness?

**Finding.** The registered Unit computation already protects the supplied method at the constructor. I found no corresponding obligation at a neutral argument merely because substitution made two indices coincide. This is a source audit of the rules below, using the existing [fixed-request replay](link.md). It makes no claim about every possible future client.

Companion paths refer to `C:/DEV/old atomic folders/atomic-m1-integrated` at core commit `2f7145be3ce89fa282378fb5fd59014fc309363a`. I checked the additional experimental sources cited below against the hashes in [link.ps1](link.ps1) and [downstream.ps1](downstream.ps1).

## Hold the question fixed

Take $u=S(\star,\star)$ and $v=S(u,u)$. Before choosing $S$, supply $Q$ and $d:Q(u)$, and ask for **some** term of $Q(v)$. The family $P(t)=Q(S(t,t))$ admits the program $f(t)=\operatorname{elim}(P,d,t)$. It answers by $f(u)$. The registered computation gives $f(\star)=d$. Two substitutions illustrate its scope.

| Later choice of $S$ | Specialized argument $u$ | Both indices | Reason to compare with $d$ |
|---|---|---|---|
| Constant $\star$ | $\star$ | $\star$ | Constructor computation applies. |
| Constant fresh $y$ | $y$ | $y$ | The proposed extra comparison would require $\operatorname{elim}(\Delta Q(y),d,y)=d$. The constructor rule has no such instance. |

[The native test](link.rs#L305) first tries $d$ in the open problem and gets `TypeMismatch`. It then checks the eliminator. Lines 319–354 keep the same late context $(y,Q,d:Q(y))$, target $Q(y)$ and image of $d$. Both terms check at that target and the typed image agrees with the carried program. Lines 355–361 ask the backend explicitly to compare it with $d$ and record refusal. That **additional query by the driver** is where this comparison enters the trace. Freedom to submit this particular typed expression establishes no right to demand a uniform solver for arbitrary pairs. [TiedEvidence](../../../proofs/agda/Wall1/TiedEvidence.agda#L307) handles the quantified failure in its direct fragment.

## Which comparison is already owed?

* **Use and Compute.** `crates/pen-demand/src/gsc/compiler.rs` lines 142–169 and 189–230 bind the equation to the generated Use port, apply the section to the constructor, and recover the corresponding method. `experiments/pen-contextual-rules/src/main.rs` lines 31–41 and 81–101 exhibit the Unit schemas. Lines 187–203 and 233–249 restrict public equations involving Unit elimination to the constructor profile. The rule can have a constant motive. It still checks the scrutinee.
* **Exact transport.** `crates/pen-beta-transport/src/exact.rs` lines 80–101 fix the witness. `experiments/pen-unit-audit/src/proof.rs` lines 265–289 and 367–380 fix the checked instance and its consequence. `experiments/pen-contextual-rules/src/syntax.rs` lines 364–377 prescribe the evidence variable itself from an equation. The corresponding `src/main.rs` lines 251–264 check that literal claim. Here the witness was prescribed **before** any later coincidence. The [transport goal](anchor.md) is also an independent source of information if retained.
* **Replay and sharing.** That same `src/main.rs` lines 469–489 compare executions of the same schemas after reopening. `experiments/pen-replacement-sharing/src/main.rs` lines 173–196 and 216–234 pin identical expected schemas for shared and repeated steps. The complete-evidence comparison in `docs/open_s0/pen_replacement_sharing/contract.md` lines 5–9 concerns these two executions. Neither side selects a new identity program on discovering a tie.
* **LawV2.** [ComparisonWitness](../../../proofs/agda/LawV2/GenericSubstitutionNaturality.agda#L629) takes an equality of telescopes as input. Reindexing carries that equality forward. [The classifier](../../../proofs/agda/LawV2/IndexedInterfaceClassifier.agda#L778) returns `cmp-wit n T T refl` for the comparison payload. Its [naturality squares](../../../proofs/agda/LawV2/IndexedInterfaceClassifier.agda#L828) compare two evaluations of the same constructor. No independent choice of a new evidence term appears there. [Discharge reindexing](../../../proofs/agda/LawV2/GenericSubstitutionNaturality.agda#L804) substitutes into the existing fillers and contracts.

Two stronger experimental contracts merit care. `docs/open_s0/internal_proof/contract.md` lines 21–45 propose uniform one-way transport when consumed. They supply no identity law on newly coincident endpoints. `docs/open_s0/route_descent_v22/candidate.md` lines 9–27 explicitly considers requiring all loops to act as identities for descent to endpoint-only records. Its groupoid and action are extra hypotheses. Applying that reasoning here would require the specialized program to be an admitted loop and the client to demand this descent.

## A sufficient extra premise

For a constant predicate with fibre $A$, fix the indices and let the chosen action be $F_A:A\to A$. If actions commute with every point map $p:1\to A$, then $F_A(p(\star))=p(F_1(\star))=p(\star)$ in sets. This forces identity on constant fibres. The argument needs the point maps and comparison at their values. Arbitrary parameter substitution alone supplies neither requirement on the action.

[The marked-code model](../../../proofs/agda/Wall1/PointSyntax.agda#L198) satisfies constructor computation and reindexing. It respects maps preserving the designated elements (lines 222–229). For the constant `varying` owner, input $\star$ and index $i$, the output is $i$ (lines 241–248 and 284–291). A point map choosing $\star$ need not preserve those marks. This is a counterexample for those premises only. Identity on constant fibres would itself leave general dependent ties to be checked.

For CL5 the missing step is a public consumer that fixes admission before specialization and can compare the surviving result with an independently required identity. The [contextual compiler](../../../proofs/agda/LawV2/ContextualInternalizationAndCensus.agda#L138) additionally needs genericity, reindexing polarity and absence of an existing realization. The [strict-enlargement argument](../../../proofs/agda/LawV2/SelfContainmentGenerativity.agda#L377) assumes the capability bridge and [live debt](../../../proofs/agda/LawV2/SelfContainmentGenerativity.agda#L480). A failed equality check alone discharges none of these premises.
