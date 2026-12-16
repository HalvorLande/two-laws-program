# What must a receiver be able to do after erasure?

**15 December 2026 · [Paper 1, Technical Postscript 3j–3o](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=27) · [Previous investigation](Substitution.md)**

A late operation can stay opaque and still be used successfully after the issuer has gone. The decisive distinction in this fragment is whether an external reader may inspect a response from the **early** receipt. A single expression with one local argument then suffices. If one open expression must work while the early premises are still independent unknowns, even finitely many binary premises of unbounded size are inadequate. Both results allow arbitrarily large sources.

## The test that separates the two cases

Let $p$ range over $\star,z,R(a,t),S(a,b)$. The only computation, with congruence, is $R(a,\star)\simeq a$. The sender knows $p$ before the caller specifies a replacement for the mark $z$ and an implementation of the binary operation $S$. All answer comparisons below are modulo this conversion unless specified. There is no additional input communicating the source, a label, a changing number of fields or an index for the chosen test.

1. **Erase the old mark.** Suppose $z$ becomes $\star$. Read the receipt for the first time after that change. Any fixed indexed family of selector-free Unit values, including an infinite one, now consists entirely of points up to conversion. Any reader respecting fieldwise conversion therefore gives the same answer for $p=\star$ and $p=S(\star,\star)$. For a fixed later operation this is also the complete obstruction. Precisely when $S(\star,\star)\simeq\star$, induction makes every answer the point. Otherwise even those two sources cannot be served. A later operation constantly returning a fresh $y$ witnesses failure. A raw archive, an index carrying the source or a reader who already decoded the values before erasure falls outside the argument.
2. **Keep one local argument.** Store a contextual expression $q_p(x)$ for use at a fresh neutral. Preserve $\star$ and $R$, encode the source $z$ by $w=R(\star,x)$, and encode a selector on already encoded arguments $a,b$ by $R(x,R(x,R(a,R(b,w))))$. The only variable in this code is the local parameter $x$. The Agda representation uses the existing binary body syntax and ignores the second parameter. In particular the parameter is independent of the old mark.
3. **Reopen and read.** Clear the ambient globals by replacing the ambient mark and selectors with points, then apply the body to a fresh neutral. Decode the normal form using [MovingNeutral.Simple](MovingNeutral.agda). This recovers $\operatorname{nf}(p)$ even if the receipt has been reindexed and replaced by a representative agreeing on all open arguments after further substitutions. The reader compiles an optimal opaque plan before being given the late operation. It needs no access to its implementation or returned syntax. Supplying only closed point arguments would destroy the code.
4. **Check stability.** For this reader a body is stable when every further substitution preserves its decoded meaning up to conversion. It suffices to compare the two fixed tests below independently after each change. Every concrete selector-free body qualifies, including those outside the encoding, because clearing the new globals collapses the image of any old ambient mark. Stability is preserved by substitution. On this domain the actual delivered answer commutes with every further change of both receipt and request. An uninstantiated early premise can specialize to distinct codes and fails this test.

[ContextualReceipt](ContextualReceipt.agda) checks `Ground.only`, `Ground.enough`, `ground-fails`, `issued`, `moves`, `recovers`, `correct`, `optimal`, `preserved`, `all-early`, `agrees`, `detect`, `missing` and `natural`. This is an exact zero-versus-one threshold for the local arity of **fields** under the stated access rights. It imposes no finite bound on the field's size. The external normalizer, decoder and plan compiler are real operations whose availability must be justified separately.

## Why two tests determine the cost

| Question | Checked result |
|---|---|
| Which conversion is used? | [OpenNormalization](OpenNormalization.agda) proves soundness, completeness, and agreement of normalization at arbitrary finite cuts with normalization after composition. A new substitution can expose a computation. |
| How many final readings suffice? | [FixedNeutral](FixedNeutral.agda) proves the sharp bound of two if at least one selector is present and $z$ is fixed. A single reading of $S_0(\star,\star)$ coincides with the reading of its literal selector-free copy. [MovingNeutral](MovingNeutral.agda) shows that one reading suffices exactly when the prescribed image of $z$ normalizes to neither $\star$ nor $z$. |
| Why keep the mark? | [MarkedContinuation](MarkedContinuation.agda) distinguishes carrying an equation from rebuilding its right side at the last variable. [MarkedSeparation](MarkedSeparation.agda) proves the one-versus-two minimum when the same tests also owe that check. Requiring raw answers and checking the mark only up to conversion changes the result. |
| What is the exact price? | [SelectorCost](SelectorCost.agda) counts distinct selector-headed subterms of the normal form, including arguments, with free reuse. [SelectorLimit](SelectorLimit.agda) gives arbitrary cost already at selector depth one. Duplicating a single call still costs one. |
| Does a successful plan need a generic output requirement? | [SelectorReceiver](SelectorReceiver.agda) derives the symbolic answer from the two terminal runs of the same opaque plan. [UniformReceiver](UniformReceiver.agda) proves that one $k$-call procedure with $2k+1$ variable templates works for a family exactly when each normal form has cost at most $k$. Padding uses a total operation. |
| Can arbitrary early data evade this? | [FixedExpression](FixedExpression.agda) bounds the live calls of each fixed expression by its distinct late calls before the early binary slots are filled. A single depth-one challenge defeats every filling of that expression. |
| Does the checker itself need a size bound? | [OpenService](OpenService.agda), `Any.impossible`, quantifies over arbitrary acceptance relations. One accepted answer with independent early and late placeholders, its acceptance on the two actual instances for every source, and soundness there are inconsistent in this grammar. |
| Does substitution closure force that open answer? | [ProbeBranch](ProbeBranch.agda) and `OpenService.Restricted` give a counterexample. Store both answers and inspect one returned tag externally. On jointly reindexed instances a vanishing tag makes the two stored answers coincide. The relation is total there, unique up to conversion and closed under every further substitution. The unary construction above goes further by leaving the late operation opaque. |
| Does internal use of functions suffice? | [HigherReceipt](HigherReceipt.agda) represents a fixed simply typed receiver with internal functions and pairs but only first-order binary premises by one old expression. The obstruction survives. Storing $\lambda S.p:(1\to1\to1)\to1$ instead allows a fixed application to recover even the raw substituted syntax, compatibly with composition. One application can entail many calls. |

For the two fixed tests write $N(a,b)=R(a,R(b,z))$, $u_0=z$, $u_{i+1}=N(\star,u_i)$. Replace each $S_i(a,b)$ first by $N(\star,N(a,b))$ and then, independently, by $N(u_i,N(a,b))$. In each run the mark stays fixed. Saving both terminal results **before** erasing their common mark loses both results. Applying newly supplied tests **after** erasing the old source mark can introduce new neutrals.

## The trusted record for checking a proposed receipt

Suppose the old mark is irreversibly set to $\star$ while $S$ can still be chosen later. The verifier gets a trusted export $e(p)$ and a separately offered body $b$. It must accept the honest body for every $p$. Each accepted body must deliver the result owed by the source associated with that export. The question concerns agreement on the remaining uses, without any demand to identify the sender or the original syntax.

The coarsest sufficient distinction is
\[
                         K(p)=\operatorname{nf}(p[z:=\star]).
\]

* **Necessity.** Apply the single moving test of 3k with its own fresh neutral **after** erasure. If $e(p)=e(q)$, honesty for $q$ makes the same body acceptable for $p$. Its answer to this one request must be correct for both. Separation gives $K(p)=K(q)$. [Verification.Lower.necessary](ContextualReceipt.agda) imposes no time bound on the checker.
* **Sufficiency.** Save $K(p)$. Decode the proposed body, erase the source mark in the decoded expression, normalize and compare with the trusted key. `Verification.honest`, `accept` and `exact` prove that every honest body passes, each accepted body works for all remaining substitutions, and this check accepts precisely the bodies correct at that one test. The verifier can compare finite normal forms. It may merge $\star$ with $z$, but must separate $\star$ and $S(\star,\star)$.
* **Meaning of the bound.** This counts observable distinctions in a trusted record. It neither builds a trusted channel nor proves that the public rules demand one. The record itself suffices to regenerate all remaining answers. An untrusted larger payload cannot reduce this information requirement under exact soundness and acceptance of every honest body. Probabilistic guarantees are outside the theorem.

[Paper 1, 3o](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=32) gives the argument and the two finite controls. The single separating test used in the proof has a different body from the three requests of the native experiment.

## Registered checks and independent controls

The [downstream replay](../../../verification/paper1_two_regimes/companion/downstream.md) found that RCS-1 reconstitutes the instance from an authority packet, ordered steps and literal references. It has no input for the individual proof saved in the [previous experiment](../../../verification/paper1_two_regimes/companion/selector.md). All sixteen normalization comparisons agreed. Carrying the continuation and its transport succeeds. Reissuing it at a fresh last variable can change the equation. Even convertible display forms can select different continuations. The registered identity case passes both. A diagnostic constant function separates the verdicts. These are distinct questions.

The [three-process replay](../../../verification/paper1_two_regimes/companion/functional.md) checks ten stored functions and twenty applications. Adding Functions to the four Unit grants sufficed without Sums. Predicate conversion and authenticated constructor transport passed. The public Unit profile refused the direct outer application equation. Stock readback and the additional constructor computation must be distinguished. Neither native probe establishes an adequacy theorem for the full checker.

The [four-grant replay](../../../verification/paper1_two_regimes/companion/unary.md) reopened eleven one-argument expressions after a checked context change. All thirty-three late answers passed the external comparison. Exchanging the valid receipts for $\star$ and $S(\star,\star)$ preserved typing but failed both link checks when the operation returned a fresh neutral. The driver provided storage, the recursive Unit contraction, decoding and the assignments. The backend verified the typed maps and raw images. CRP-1 treats contextual instantiation as supplied infrastructure. Public object functions are absent in this arm even though the backend uses functions to elaborate contextual substitutions.

For scope, see the companion's `docs/open_s0/pen_contextual_rules/contract.md` lines 8–32 and `experiments/pen-contextual-rules/src/main.rs` lines 371–392. Public execution reads its world immutably. The wire retains the profile, identity, publications and grants. At fixed publications it cannot distinguish the two swapped cases. RCS-1 instead sends the ordered program and exact reference schemas. The two public boundaries support different claims about reuse.

The default [runner](../../../verification/paper1_two_regimes/verify.ps1) includes [independent normalization and minimum-cost checks](../../../verification/paper1_two_regimes/open-normalization.mjs) on 590 raw terms with 422 normal forms and [a separate unary receipt implementation](../../../verification/paper1_two_regimes/contextual-receipt.mjs). The latter recovered 3,986 normal forms from 7,882 sources. The residual key and the single fresh request induced identical partitions into 61 classes. It collapsed 550 ground values to one class and checked 2,837,520 replays with ten possible mark images and 36 late bodies. These finite exercises test the implementations. The unbounded results are in Agda.

Run from the repository root with Agda 2.8.0, Cubical 0.9 and Node.js 24. The single-module command needs only Agda. The optional native experiments use a separate pinned checkout as described in the linked reports.

~~~powershell
agda --no-libraries --safe --without-K --ignore-interfaces -i proofs/agda proofs/agda/Wall1/ContextualReceipt.agda
./verification/paper1_two_regimes/verify.ps1
~~~

## The follow-up test

Trace the first obligation that would require checking a later body against a lost original. Start from a fixed world and exchange two well-typed bodies. Determine which independent record, if any, the authorized verifier reads. If the earlier client demands that distinction, test the residual key against its permitted export. Keep the transported equation fixed. In parallel, look for an earlier requirement to commit to one open answer before the early receipt is readable. Stability on actual data cannot supply it. CL5 still needs activation of an obligation and exclusion of equivalent licensed implementations. Neither full dependent products nor a forced route to $M_{10}$ follows here.

[Evidence after substitution](EvidenceHandoff.md) carries out this test, separates the literal and semantic requests, and treats the weaker requirement that the client receive some evidence.
