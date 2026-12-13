# What survives a seal?

**A cumulative seal binds the public rule on its declared domain. Whether that rule guarantees a later delivery depends on what was made public and which extensions can coexist with it.** An old equation survives an unused private variable. A receiver can nevertheless decode the very same result differently. If a delivery itself was promised, a private choice inconsistent with it may have to be excluded.

This is the follow-up to [the occlusion study](Occlusion.md). Its question was whether the two-law program supplies a reason for one binding authorization without assuming that all permissions persist.

## 1. The distinction in the sources

| Source | What is preserved |
|---|---|
| [Paper 0, commitment](../../../papers/foundations_reality.tex#L338) and [integration](../../../papers/foundations_reality.tex#L406) | Past actuality remains in history. An act can reshape the continuation cone. |
| [Paper 1, coherence depth](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L132) | For the specified structural obligations, the higher trace is computable over a fixed lower boundary. |
| [Paper 2, multiple horizons, v1.2.0](https://github.com/HalvorLande/two-laws-program/blob/v1.2.0/papers/paper_2_the_great_occlusion.tex#L103) | The proposed shared arena must avoid globally flat transport. The private frame example in §3 tests whether sealing alone excludes such transport. |
| [Paper 3, the two roles](../../../papers/paper_3_the_two_sides_of_the_turnstile.tex#L56) | The distinction between history $H$ and the available alternatives $A(H)$ matters even for a single reusable request. |
| [Paper 4, four movements](../../../papers/paper_4_the_ladder_and_the_loss.tex#L116) | A compact stable interface, reuse at a higher layer and irreversible dependency have distinct roles. |
| [Paper 5](../../../papers/paper_5_compression_is_not_a_witness.tex#L164) | A system can master interface compression without undergoing the corresponding live commitment. |

The companion texts make the formal scope particularly clear.

* The [coherence-depth calculus](https://github.com/efficient-novelty/coherence-depth/blob/v0.1.2-lmcs-artifact/paper/1_coherence_depth_LMCS.tex#L611-L647) takes states to be monotone and derivability-closed. The export policy selects the public telescope. Under this discipline the same old public derivation remains available. Hiding an implementation has no independent power to make every detail of the implementation permanent.
* The current companion book, chapter 4, lines 189–237 and 328–330, explicitly gives free and cumulative sealing to **Law 2**. It adds accepted generators, equations and forced consequences, forbids their revocation, and permits refusal of an inconsistent common seal. Chapter 3, lines 152–157 and 190–206, allows verified opaque interfaces and ties Law 1 internalization to an actual indispensable public use.
* The book's formal appendix A, lines 765–811, gives relative initiality for exact lawful realizations of the same public interface. It treats an internal physical record, admissible comparison, repeatability and lossless replacement separately. These are additional requirements when modeling stable internal records.

The book references concern the current sibling sources under `book/chapters/ch03_constitutive_law.tex`, `book/chapters/ch04_selective_law.tex` and `book/appendices/app_a_two_laws_formal_axioms.tex`. They are distinguished from the six papers and from the text versions pinned by previous companion audits.

An operative distinction follows. “The request was accepted at history $H$” can remain forever true even if a new request at $H'$ fails. “This command will return this observation in every legal extension with these public inputs” is a different, much stronger claim. A seal can bind either.

## 2. Three meanings of private extension

### A. Add private variables to an old judgment

Let $i$ weaken the old context into a larger one. Two substitutions $\sigma,\tau$ instantiate the enlarged context. Suppose $\sigma\circ i$ and $\tau\circ i$ agree on every old variable. For an old term $t$,

$$
 (t[i])[\sigma]=t[\sigma\circ i]=t[\tau\circ i]=(t[i])[\tau].
$$

[SealedSubstitution.Old](SealedSubstitution.agda#L33) proves this for the repository's twelve-constructor term representation, equation triples, sealed public grammars and entire linked discharges. The latter include both the fillers and their computation contracts. Any fixed evaluator of those identical data returns identical results. This proof uses the production [substitution laws](../LawV2/GenericSubstitutionNaturality.agda#L526). It is a syntactic theorem. A list of contract triples does not certify that the equations hold.

For the first archived new head the computation has the form

$$
  \operatorname{elim}(P,b,\star)=b.
$$

[UnitRule](SealedSubstitution.agda#L64) checks preservation of the shared filler, application, result and type under arbitrary substitution and any finite number of added private binders. [Meaning](SealedSubstitution.agda#L99) then takes a genuine response with a computation witness. Even if two hidden states use different implementations, each output on the *same* $P,b,\star$ equals $b$. Both outputs therefore agree. Taking $b$ from a new private choice can give different answers while satisfying that same rule.

**Evidence from the actual seal.** The optional [receipt check](../../../verification/paper1_two_regimes/sealing.mjs) follows the H3 equation into the H4 free seal and its prospective derivability census. It checks the pinned archive, old boundary prefix flag, generator identity, bodyless declaration, type, exact shared filler, computation evidence and matching digests. Adding $n=0,\ldots,64$ fresh binders to the raw equation gives the same head and point, family variable $n+1$, seed and right side $n$. These are checks on the archived record and its syntax. The Agda result handles arbitrary finite depth. Neither check adds general rewrite authority to the Rust kernel.

The companion's own scope is recorded in `atomic-m1-integrated/docs/open_s0/fresh_head_admission/RESULT.md` and `beta_transport_replay/RESULT.md` in that directory tree. They distinguish an admitted computation rule from reduction of an opaque head alone. The latter replay establishes one particular transport consequence. The [Paper 1 question about the origin of a use](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L323) remains independent.

### B. Vary only the higher structural trace

The [optional Cubical proof](../../../verification/paper1_two_regimes/companion/SealingWitness.agda#L35) imports the archived companion modules directly. Let $N$ be the structural obligation at depth $2+n$ for the same specified horn data, $B$ the depth-two obligation, $\pi:N\to B$ collapse and $s:B\to N$ canonical extension. The companion proves $s\pi\simeq\mathrm{id}$ and $\pi s\simeq\mathrm{id}$ pointwise.

For **any** fixed readout $r:N\to T$, put $\bar r(b)=r(s(b))$. Then

$$
   r(w)=\bar r(\pi w).
$$

The induced readout is pointwise unique. Thus two extensions above equal lower data cannot be distinguished by this readout. Agreement with a *particular* older answer $r_0$ has a short test. It suffices to prove $r(s(b))=r_0(b)$ on the canonical extension of each relevant boundary. The converse follows by evaluating on $s(b)$. This is a way to reduce a preservation obligation without inspecting all fillers.

The [active-site result](../../../verification/paper1_two_regimes/companion/SealingWitness.agda#L65) gives another sufficient condition. At a covered site with deterministic action, the old action type is contractible. Every candidate restricting to that type gives the same answer through a fixed old readout. The restriction and the fixed readout must be identified. A new private bit is generally outside the contractible structural factor.

### C. Change the realization or the history

[FreeObservation](FreeObservation.agda#L19) studies a small interface with a distinguished starting point, commands and observations. An interpretation sends the point to the point, commutes with commands and preserves the specified answers. Two implementations receiving such interpretations from a common realization agree on every terminating old client. A client can choose its next instruction using earlier observations. The proof is by induction on the client. Uniqueness of the interpretation is unnecessary for this conclusion.

Conversely, preserving every client at each inherited state forces preservation of each primitive observation. Ask that question and return the answer. A refusal can be a public answer if the interface represents it. A hidden timing difference, a new method or a private decoder is outside this argument until included in the interface.

The [free pointed object](FreeObservation.agda#L79) illustrates the limit. There is a unique map on values from the one-point generator into any pointed set that preserves the point. The two pointed Booleans can still interpret that generator at opposite coordinates. Initiality determines the interpretation **in each target**. It supplies no common coordinate reading.

In the repository, [history weakening](../LawV2/ContextualInternalizationAndCensus.agda#L329) takes derivation monotonicity as a field. [JG4 weakening](../LawV2/WeakeningMarginalProvenance.agda#L308) assumes preservation of the decoded normal form. [Provenance and Fact](FreeObservation.agda#L95) show what follows for a fixed test of that form and for a derivation equipped with a sound execution rule. A preserved provenance key alone leaves state-dependent evaluators unconstrained.


## 3. What does the recipient actually get?

Fix one public input. Write $h$ for a lawful private completion, $w$ for the certified answer and $d_h$ for the recipient's decoder. Assume $\mathrm{run}_h=w$ for each such completion. [Readout](SealedDelivery.agda#L20) gives the exact criterion

$$
 \mathrm{land}_h=\mathrm{land}_k
 \quad\Longleftrightarrow\quad d_h(w)=d_k(w),
 \qquad \mathrm{land}_h=d_h(\mathrm{run}_h).
$$

Substitute the certified answer on the two sides in either direction. Only agreement at the reached value matters. For a guarantee about one old observable $q$, apply the same argument to $q\circ d_h$. Lossless recoding of that observable is sufficient, even on a changed carrier. The comparison presupposes a common answer type or an agreed identification of the old answers.

Here is a [control using the unit computation](SealedDelivery.agda#L98). In the metatheory instantiate $P$ by a constant two-element set and $b$ by true. Use the same response on every trial. A recipient with private mark $y$ maps true to $y$ and false to its other position.

| Private mark | Public answer | Delivered position | Encoded again |
|---|---|---|---|
| false | true | false | true |
| true | true | true | true |

The maps are invertible. Changing frames and returning restores the original value, and relabeling the positions respects the construction. Yet the two deliveries differ. The [private frame implementation](PrivateFrames.agda) permits only the alignment of source and recipient marks. At fixed marks it has no second inequivalent comparison. Nothing fails in the original computation, even at the same seed. The public answer means “marked” and leaves the location of the mark to the recipient.

The Boolean family is an external test of the response schema. This does not exhibit a two-element code, a comparison service or a target address in the founding boundary. In particular, the sealed unit rule does not say that an independent receiver must deliver its result as an absolute position.

This example has flat transport. Imposing Paper 2's non-collapse condition would exclude it by hypothesis. Deriving that condition from sealing would require an independent reason to rule out the example.

## 4. If the destination really is public

Suppose an old request supplies a position $z$ and binds the destination of a marked input $x$ to $z$. Write $L(y)$ for the existence of a lawful continuation with receiver mark $y$ over this same public history. Assume the call is executable on every such continuation. Assume also that permission for **comparisons** is covariant under the relevant recodings of the receiver, including one carrying an alternative mark $v$ to $z$. The request argument may be recoded with the call. It need not be selected canonically.

[OnOverlap](SealedDelivery.agda#L47) and [Addressed](SealedDelivery.agda#L137) give the following implications for two positions, with $v$ the other position.

$$
\begin{aligned}
 L(z)\ \land\ L(v) &\ \Longrightarrow\ \mathrm{Split}(x,z),\\
 L(z)\ \land\ \neg\mathrm{Split}(x,z) &\ \Longrightarrow\ \neg L(v).
\end{aligned}
$$

**Proof.** At $z$ the promised call gives an allowed $f$ with $f(x)=z$. At $v$ it gives an allowed $g$ with $g(x)=z$. Recode this second comparison by a bijection $a$ carrying $v$ to $z$. At the original mark $z$, the allowed comparison $a\circ g$ takes $x$ to $a(z)\ne z$ by injectivity. One comparison hits the mark and the other misses. The hit test is invariant under equivalence of marked comparisons. Both are now available at the same endpoints. Assuming no split therefore refutes $L(v)$ given $L(z)$. The proof uses no decision procedure for legality.

The general proof only needs a fixed observation separating $z$ from $v$, a hit at $z$ and agreement of the two calls on the observation. If the promised answer singles out $z$, the hit follows. In particular, separating two possible marks can suffice without exposing the rest of a private context.

Two checked controls show why the hypotheses matter.

* [Restricted](SealedDelivery.agda#L161) allows only alignment and admits the extension exactly when $y=z$. Every admitted execution honors the address. The other private choice has no common seal with this promise.
* [Unrestricted](SealedDelivery.agda#L171) permits every bijection and both extensions. The addressed call executes in each, and the two comparisons are obtained.

There are two distinct issues of scope. A permanent named position in the old public state can shrink the symmetry group so that $a$ is unavailable. This is why [BoundaryScope](BoundaryScope.agda) distinguishes a request parameter from a permanent public mark. Also, permission to use two comparisons need not mean that both are actualized as a single joint seal. If all joint seals on a fixed overlap induce equivalent comparisons, [Common](SealedDelivery.agda#L90) proves that a hit and a miss cannot both be their representatives. Uniqueness up to equivalence is compatible with refusing an inconsistent joint extension.

## 5. Which obligations are present in the archived records?

The [companion check](../../../verification/paper1_two_regimes/companion/SealingWitness.agda) constructs two specific inhabitants using the archived Agda definitions.

1. [Sequence](../../../verification/paper1_two_regimes/companion/SealingWitness.agda#L79) keeps the state, payload type, trace type and normalized interface type fixed. The same unit token is interpreted as low at stage zero and high at stage one. The sequence fields give a state and a layer at each stage. They supply no evidence identifying the token as a retained declaration with the same meaning. This example tests those fields alone. It would violate the written monotonicity discipline if the readings were asserted as contradictory facts about one old declaration.
2. [Reindex](../../../verification/paper1_two_regimes/companion/SealingWitness.agda#L108) uses a fully specified box with low sides and low base. Its map on extensions is the identity and preserves the canonical center. The separately supplied map on lids is constant high. Both fit the record. The following projection equation would identify low with high even at the center, so it is unprovable from those fields.

$$
  \mathrm{fst}(\rho_{\mathrm{ext}}(e))
  =\rho_{\mathrm{lid}}(\mathrm{fst}(e)).
$$

The second example cannot implement genuine substitution respecting the lid. The repair is small. Require this equation at the canonical center. Contractibility of the source extension then transports the equation to every $e$. The module proves this repair for the exhibited box. The same argument applies to any contractible source and any well-typed family of such equations. Neither test challenges the fixed-boundary depth theorem used in §2B.

## 6. Consequence for Wall 1

The first computation gives a real inherited obligation. Its public inputs and output have to be respected whenever the rule applies. Free sealing and ordinary weakening alone leave open whether a particular independent private act can still occur after that promise is made. Even irrevocable delivery can constrain the domain of future acts.

The next decisive test is **independent extension after a promise**. Start with an actual old request whose public test distinguishes two possible local outcomes. Show that each private act still has a lawful lift over precisely the same sealed history. Check the needed target recoding against that history's remaining symmetries. A witness should construct the two lifts from the earlier operations without building the two desired comparisons into the permission rule. The restricted control shows exactly why legality before adding the promise is insufficient.

If those lifts exist, the proof in §4 supplies distinct comparisons. The [dependent transport argument](Reconciliation.md#5-does-this-require-paths) then requires a further premise about what dependent substitution must implement. The H3–H4 receipt by itself supplies neither the separating use nor the lifts. This leaves the [activation question](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L323) open, including autonomous generation through $M_{10}$.

The [follow-up on independent extension](Amalgamation.md) constructs the two lifts for certified local programs, tests a lawful veto and gives a route to distinct comparisons without recoding a stored address.

## Reproduction

The [verification guide](../../../verification/paper1_two_regimes/README.md) gives the standard run and the optional receipt and companion checks. The three local modules use safe Agda without K. The additional safe Cubical module imports an extracted copy of the pinned coherence-depth Agda tree. Imported modules issue indexed-pattern warnings about reduction on transported arguments. The claims above use proved equalities and paths. They do not require judgmental reduction on those arguments.
