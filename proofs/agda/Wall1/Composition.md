# When must independently verified judgments compose?

**Once the two premises belong to one public calculus with the relevant application rule, the application is compulsory.** A registered open client also commits its issuer to every admissible specialization. Two executors can each verify a premise without giving their conclusions that joint scope. A refusal there is consistent with local execution and invariance alone. A refusal inside the first scope leaves a verification obligation outstanding.

The [previous experiment](Action.md#3-the-actual-computation-and-its-authority) found a particular gap. The stock checker verifies a client $K$. The Unit audit verifies its exact operand $q$. Neither entry point certifies $K(q)$ at the target. We can now replay the composite, including a genuinely dependent result, using the original authority and an explicit experimental rule. The key issue is what an operand certificate entitles the client to do.

## 1. What the law commits to

The formal axioms fix the calculus and manifest before execution. A verifier can have operations that a particular public state has yet to acquire. For a checked candidate the free completion is the term algebra in the chosen grammar modulo its typed congruence. This has three consequences.

* If $\Gamma\vdash k:\prod_{x:A} B(x)$ and $\Gamma\vdash a:A$ are both judgments in that algebra, and application at these levels is admitted, then $\Gamma\vdash k(a):B(a)$ is already generated. This also holds for an opaque or neutral $k$. Evaluating it to a normal form is a separate matter.
* For a registered open judgment $\Gamma,x:A\vdash b:B$, the total-specialization requirement covers every **kernel-admissible assignment**. When $(\mathrm{id},a)$ is such an assignment, $\Gamma\vdash b[a/x]:B[a/x]$ is owed, even when no object function packaging $b$ is public. A family that works only when a particular substitution happens to simplify its result fails this contract. Reuse the same premise key throughout.
* Neither clause turns a separate service's readout into a kernel assignment. The system must specify whether the returned judgment is importable at this context, origin, domain and level. A failed implementation of a licensed step leaves `Unknown`. An unlicensed import calls for an argument from the public contract before it can count as debt.

These are different cases in the companion experiments. The pre-Functions state in CRP-1 reopens and transports Unit evidence while refusing ordinary function use. RCS-1 accepts the mixed projection and application client at the joint grant, with zero additional primitive families. Its continuation consumes the authenticated **right-hand value**. It does not pass the transport proof as an argument. The later decision on transparent ambient formers at $B_{15}$ explicitly admits application over replayable Internal premises with provenance. Its scope cannot be moved back to $B_3$ without a separate argument.

### A semantic test independent of term spelling

Let $\mathsf{Pub}_\Gamma(B,b)$ mean a licensed section of a displayed family. Call a context map safe if pulling any licensed section back along it yields a licensed section. Safe maps contain the identities and compose. They form the largest such class relative to this judgment. This is an external criterion. It supplies no code for that class and no algorithm for deciding membership.

For a section $a$ of $A$ write $s_a(\gamma)=(\gamma,a(\gamma))$. [Graph](CompositionScope.agda#L26) checks the following implications.

1. If a public function can be exposed as its open body, safety of $s_a$ gives execution of every public dependent function at $a$.
2. If every public open body can be abstracted, execution of all those functions at $a$ gives safety of $s_a$.
3. If the last variable is public, safety of $s_a$ makes $a$ itself public by applying it to that variable.

Each direction names its own premise. In particular, **substitution can be required before abstraction is available**. The converse from a token for $a$ to safety of its graph is exactly where a shared structural rule matters. The quantifiers here live in Agda's metatheory. Their presence does not activate an object universe or a product former.

## 2. One operand is enough

Write $T=P(*)$, $L=r(P,b,*)$, $R=b$ for the registered Unit computation. In $\Gamma=(P,b,F)$ with $F:T\to\mathcal U_0$ set

$$
 Q=\prod_{D:T\to\mathcal U_0} D(L)\to D(R),\qquad
 q=\lambda D.\lambda v.v,\qquad
 G(z)=F(L)\to F(z).
$$

The question is whether we can check

$$
 K(q)=q(G,\mathrm{id}_{F(L)}) : F(L)\to F(R).
$$

The authenticated equation is what justifies $q:Q$. If we only inspect the raw program, $\lambda v.v$ returns an element of the source. Its spelling can stay fixed when $R$ changes. The [raw contract](CompositionSyntax.agda#L278) proves that the output type still recovers $R$.

### The narrow theorem

[CompositionLocal](../../../verification/paper1_two_regimes/companion/CompositionLocal.agda#L20) takes the companion LambdaUnit rules with both directions of small type-family beta conversion. Old clients have only reflexive replacement. Grant a single external judgment $\Delta\vdash q:Q$ exactly as supplied. The target rules permit ordinary constructors and weakening. There is **no rule for a new equation instance**, general conversion, or arbitrary substitution of the supplied judgment. A given premise may be reused.

For every old derivation $\Delta,x:Q\vdash b:B$ the [specialization theorem](../../../verification/paper1_two_regimes/companion/CompositionLocal.agda#L61) constructs

$$
 \Delta\vdash b[q/x]:B[q/x].
$$

Induct on the old derivation carrying typed images for variables. Under a binder, weaken the images and supply the new variable. At application and type-family computation, use the substitution square for the contractum. Reflexive replacement disappears. Taking the last image to be the one external premise proves cut. Applying it to a derivation of $B$ itself proves result formation.

For every typed old map $\sigma:\Psi\to\Delta$, [Along and Stock](../../../verification/paper1_two_regimes/companion/CompositionLocal.agda#L95) give the reindexed conclusion **relative to the exact premise** $\Psi\vdash q[\sigma]:Q[\sigma]$. This includes every typed substitution of the pinned literal LambdaUnit judgment. The certificate for that premise at $\Psi$ remains due. The key equation, also [checked on the production term representation](CompositionSyntax.agda#L48), is

$$
 (b[q/x])[\sigma] = b[\sigma^+][q[\sigma]/x].
$$

It holds for the dependent result type as well. [UnitRule](CompositionSyntax.agda#L212) checks the concrete raw contract under arbitrary private extensions and agreeing images of the original three variables. The head is fixed. These results establish equal terms and types after substitution. They make no assertion that two provenance records are interchangeable.

### What a stronger equation license buys

[CompositionBridge](../../../verification/paper1_two_regimes/companion/CompositionBridge.agda#L23) separately grants replacement for **one fixed equation schema** over $\Omega$, at every well-typed instance in the extended calculus. It demands a typed instance and literal agreement of the type and both endpoints. The judgment embeds the pinned exact LambdaUnit typing rules. It includes ordinary application and the two restricted type-family conversions. [Reindexing](../../../verification/paper1_two_regimes/companion/CompositionBridge.agda#L109) is proved by induction. The replacement case composes the two substitutions and reindexes every image of $\Omega$. The graph of any typed term is now admissible, so [cut follows](../../../verification/paper1_two_regimes/companion/CompositionBridge.agda#L134) for mixed bodies too.

This hypothesis goes beyond rechecking an old substitution at each request. It is useful for iterated mixed derivations. The previous narrow theorem avoids assuming it for the single application.

[CompositionClient](../../../verification/paper1_two_regimes/companion/CompositionClient.agda#L169) derives the operand by replacement on a generic value. It types $K(q)$ and all three beta reducts at the same target, with a separate raw step for each transition. The final term is $\lambda v:F(L).v$. The [one-head example](../../../verification/paper1_two_regimes/companion/CompositionClient.agda#L261) checks the signature, both contexts and the original endpoint judgments. A [deletion control](../../../verification/paper1_two_regimes/companion/CompositionClient.agda#L405) keeps both type-family conversions and restricts the equation to reflexivity. Typing this particular operand, or this final identity at a variable predicate, would imply syntactic coincidence of the endpoints. They are distinct. That excludes these two terms in that calculus. It does not exclude all possible inhabitants or equivalent interfaces.

### Avoiding a universe leak

$Q$ lives in $\mathcal U_1$. It quantifies over a level-one domain with a small result. The $K$ application also uses a product at $(1,0)$. The [three original judgments](README.md#2-a-decisive-test-at-the-supplied-three-acts) were posed with $(0,0)$ and $(0,1)$. Forming $Q$ as an object cannot silently be included in that evidence.

There is a shorter way to get the **same small output** when contextual replacement and small abstraction are already licensed. Apply the contextual rule to the generic $v:F(L)$ to get $v:F(R)$, then abstract over $v$. [Small and Unit.small-result](../../../verification/paper1_two_regimes/companion/CompositionLocal.agda#L121) check this from the one contextual premise. No quantification over predicates occurs in that abstraction. If abstraction itself is unavailable, the open converted judgment is all this route supplies. An obligation to return the small operator gives no independent reason to reify $Q$.

## 3. Replaying the application

The [experimental Rust rule](../../../verification/paper1_two_regimes/companion/composition.rs#L99) takes an explicit stock $\Pi$ judgment, a checked substitution into the Unit equation and the exact UPA-1 operand. It reconstructs the packet, checks the original clause and its instance, matches the context and domain literally, and recomputes the application and dependent result. [Replay](../../../verification/paper1_two_regimes/companion/composition.rs#L166) opens a fresh world and compares the entire reconstructed evidence. Neither profile changes the stock kernel, the UPA-1 checker or a production history.

| Profile | Required formation evidence | Replayed certificates |
|---|---|---|
| `Stock` | The stock checker forms the already substituted result $B[q]$. | $K$, direct $q(F)$ via a client, a dependent result using a constant predicate, a neutral function, a type-valued client, the restricted guarded client |
| `Open` | The stock checker verifies exactly $\Gamma,x:Q\vdash B(x):\mathcal U_n$. Derive $B[q]:\mathcal U_n$ by the displayed specialization. | $K$, the guarded client and its restriction |

These are nine certificates with overlapping conclusions. Both profiles are experimental. The name `Stock` describes **only** the result-formation check.

### Why the first guard was insufficient

Consider the stock-checked function $H$ with body

$$
 H(x)=\lambda f:F(R)\to\mathcal U_0.\ \lambda v:F(L).\
       \lambda y:f(x(F,v)).\,y .
$$

Its codomain $B(x)$ is $\prod_{f:F(R)\to\mathcal U_0}\prod_{v:F(L)}
 (f(x(F,v))\to f(x(F,v)))$. The variable $x:Q$ makes $x(F,v)$ acceptable to $f$. After inserting the concrete $q$, the stock checker sees a value at $F(L)$ and lacks the authenticated conversion to $F(R)$. It reports `TypeMismatch` when asked to form $B(q)$. The experimental stock guard records `Unknown`.

There is a useful independent control. The client $\lambda x:Q.B(x)$ has a constant result type $\mathcal U_1$. Its application to $q$ passes the stock guard. The raw outer beta reduct is **exactly the same** $B(q)$ that failed stock formation. Thus a checker can accept a type-valued application and still fail to check its immediate reduct. The open rule derives that precise formation judgment. [CompositionDependent](../../../verification/paper1_two_regimes/companion/CompositionDependent.agda#L77) also types the term, its outer reduct and, under the equation, the separately computed guard $f(v)$. The [local proof](../../../verification/paper1_two_regimes/companion/CompositionLocal.agda#L145) already suffices through the outer reduct. This gives no general normalization theorem.

With $F$ specialized to constant Unit the two profiles agree on the restricted client. Success there would have missed the open failure. The [native tests](../../../verification/paper1_two_regimes/companion/composition.rs#L591) keep both.

### Adversarial checks and limits

* [Six client/profile combinations](../../../verification/paper1_two_regimes/companion/composition.rs#L357) each pass two seed embeddings, contraction back to byte-identical evidence and specialization to a constant original motive $P$. The embeddings give distinct claims before contraction.
* [Two presentations of the evidence](../../../verification/paper1_two_regimes/companion/composition.rs#L390) agree on substitution by $(P,b,G,\mathrm{id})$ or its weakened counterpart with $F$ retained. The stock checker identifies the two raw routes with identity at the reflexive **source** type. At the requested target it rejects both applications and their outer reducts. UPA-1 accepts only its exact transport conclusion through that entry point.
* [Sixteen controls](../../../verification/paper1_two_regimes/companion/composition.rs#L458) give twelve mismatches and four unresolved checks. They include changed origin, missing publication, incorrect instance evidence, a correct operand in a different context, a stock function with the wrong domain, substituted equation or operand, changed result type, unrequested reduction, unrelated codomain, missing binder, wrong level and altered receipts. The caller cannot substitute a success flag for a derivation.

The Rust probe checks these concrete requests and requires fresh verification on pullback. The Agda results quantify over their stated calculi. There is no adequacy theorem translating every Rust success into the Agda judgment, no general proof of issuance after arbitrary native substitution and no claim that a resource limit refutes a judgment.

## 4. Can local executors consistently refuse a mixed application?

**Yes.** Here is an exact criterion in a model where an answer may use any one of a family of views. This is a countermodel to an inference from local execution, sharing a domain and invariance alone. The model with separated authorities would violate a promise of one jointly closed term algebra.

Let $\Gamma$ be a set of possible inputs, $v_i:\Gamma\to V_i$ the licensed views. An answer $t:\Gamma\to A$ is available if for some $i$ there is a total decoder $d:V_i\to A$ with $d(v_i(\gamma))=t(\gamma)$ for every input. Each authority permits arbitrary deterministic processing of its own view. Decoders pull back along any change of inputs. Recoding inputs or outputs by an equivalence preserves existence of a decoder in both directions by composition with the inverse. No choice of representative is needed.

**Theorem.** For this model with ordinary function and pair results, the union of licenses is closed under every well-typed, nondependent application if and only if every two views have an authorized common refinement. A refinement $v_k$ must supply total decoders for both $v_i$ and $v_j$.

* Given the common refinement, decode both the function and its argument and evaluate.
* Conversely, use $v_i$ as the argument and $\gamma\mapsto(x\mapsto (x,v_j(\gamma)))$ as the client. Both are individually available. An authority for the answer supplies the two decoders by projection.

[Views](CompositionScope.agda#L101) checks both directions. With just two views this says one must determine the other. With more views no single global authority is required. The reverse implication uses an actual pairing client. This is an assumption on the model's outputs, so it cannot be used to force a pair type at the founding boundary.

[Two bits suffice](CompositionScope.agda#L181) for failure even without asking for a pair as the answer. On $(x,y)$ one verifier returns $x$ and the other returns the function $b\mapsto b\operatorname{xor}y$. Both are locally executable with exactly matching types. Their answer $x\operatorname{xor}y$ changes when either hidden bit alone changes. Neither verifier can produce it from its licensed input.

### The least repair and its limit

Allow finite nonempty bundles of the old views. Combine two bundles at each application. Conversely, a closed extension containing the old views can build every such bundle by pairing. Constant functions are already available from any leaf, so the extension can postprocess the bundle by any decoder. Under pointwise congruence [this is the least extension](CompositionScope.agda#L145) in the model.

It can enlarge what a single execution returns. It cannot separate two inputs agreeing on **every** original view, by [induction on the bundle](CompositionScope.agda#L171). This result compares the same deterministic client in both trials. It does not apply if a new primitive supplies a previously unobserved choice, or if the old answer class omits a function's possible action.

### How a test panel can miss the gap

[The census](../../../verification/paper1_two_regimes/composition.mjs) enumerates all nonempty families of partitions of one through four labeled rows. View values are the attained blocks. The program builds decoders independently of its equality-kernel calculation. It checks each pair of views, the simultaneous observation of all the views and every binary-valued test. Complement is always available, so closure under AND tests all Boolean gates.

| Rows | Families | Closed under arbitrary application in this model | Closed under Boolean gates | First missing joint answer uses 2 / 3 / 4 values |
|---|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 0 / 0 / 0 |
| 2 | 3 | 3 | 3 | 0 / 0 / 0 |
| 3 | 31 | 23 | 25 | 6 / 2 / 0 |
| 4 | 32,767 | 16,495 | 25,885 | 6,882 / 9,134 / 256 |

On four rows 9,390 families pass every Boolean gate and still miss a joint answer. The last column counts the smallest image size of a test obtainable from the combined readings but absent from every single view. These are exhaustive counts of the displayed finite model, with no probability interpretation.

For any $k\ge2$ take $k+1$ rows and all partitions with at most $k$ blocks. Every answer with at most $k$ values factors through its own partition. Yet two partitions merging different single pairs jointly recover the row, and no individual partition can do so. Arbitrarily rich panels of bounded answer size can therefore miss the difference between many separate permissions and one joint permission.

## 5. What remains of the comparison question?

The [actual-consumer audit](Action.md#3-the-actual-computation-and-its-authority) and the registered Unit package supply one comparison action. There is a stronger reason than the finite controls for this conclusion. At a fixed instance, `Instance::transport_goal` constructs exactly one term and type. `Instance::transport` requires literal equality with that judgment. The [new verifier](../../../verification/paper1_two_regimes/companion/composition.rs#L113) repeats the equality check. Any two successful requests for the same instance therefore supply the same operand. Substituting equal raw operands into *any fixed old body and its result type* gives equal syntax by congruence. This argument assumes clients receive the typed operand. It does not apply to programs observing private execution traces or reading arbitrary fields of a receipt.

The direct route and the identity test are two different clients. They compute to the same raw function for this operand. Two unconstrained variables of type $Q$ still need not agree. Even the evaluation law relating $q(G,\mathrm{id})(v)$ to $q(F,v)$ for an arbitrary operand needs the [specified naturality square](Action.md#1-the-smallest-change-to-the-question).

I found no independently registered client in the inspected Unit, contextual-rule, replacement-sharing and consumer-scope records that distinguishes two authorized actions on this computation. This is a finding about those records. It leaves open both the existence of other clients elsewhere and the possibility of genuine action differences in a richer history. The [comparison examples](Action.md#5-can-both-comparisons-agree-on-an-arbitrarily-rich-old-menu) assume such alternatives.

**Wall 1 remains open.** Inside a shared calculus the mixed application is a derived use. It earns no independent primitive by that fact. Across authorities one must justify the joint license. A mismatch between two checkers provides neither an essential-use certificate nor a halt. Nothing in these proofs selects Functions, forces a new path, activates fixed-jet debt or regenerates the spine.

### Next priority

Test **whether a public result must survive removal of its producing context**. Start from the actual contextual Unit rule before Functions. Hold fixed the old observations, the allowed substitutions and the client's result type. Compare two implementations of a handoff to a fresh client.

1. Keep the premise key and let the receiver request each verified contextual instance.
2. Require a single reusable result the receiver can use after access to the issuer and its private context has been withdrawn.

The discriminating case is a registered receiver that can supply fresh inputs only after the handoff. Try to derive its right to do that from the seal and total-specialization clauses. A persistent public rule could suffice even then. If the handoff can always be implemented by replaying that rule, exhibit the elimination of the proposed package. If it cannot, prove the failure against every permitted implementation and determine the smallest representation that restores it. This tests the origin of a public function obligation without building one into the question.

**Follow-up.** [What must survive when the issuer disappears?](Handoff.md) tests both fresh calls and an earlier fixed premise after the issuing process exits. It proves a criterion for representing the admissible responses and checks the open Unit comparisons.

### Sources and reproduction

[Run the proofs, census and native replay](../../../verification/paper1_two_regimes/README.md#composition). The following references use the adjacent research checkouts.

* `../book/appendices/app_a_two_laws_formal_axioms.tex`, lines 14–37, 126–148, 180–202, 317–330 and 767–781, gives the manifest, free term algebra, essentiality, total specialization and relative initiality clauses.
* In `../atomic-m1-integrated/docs/open_s0/` see `pen_unit_audit/contract.md`, lines 8–39, `pen_contextual_rules/RESULT.md`, lines 16–41 and 61–93, `pen_replacement_sharing/RESULT.md`, lines 12–37 and 51, and `consumer_scope/RESULT.md`, lines 16–65. For the distinction between composition and a small code see `display_closure_v6/result.md`, lines 18–32.
* In that checkout `docs/ambient_former_closure_adjudication.md`, lines 3–37 and 94–107, scopes the later decision. `crates/pen-kernel/src/checker.rs`, lines 591–605, implements application. `crates/pen-semantic-audit/agda/LawV2/LambdaUnit/ProductionConversionTyping.agda`, lines 77–105 and 173–211, concerns judgments already certified in its conversion system. The new proof imports the exact typing and substitution modules and defines its two extensions separately.
