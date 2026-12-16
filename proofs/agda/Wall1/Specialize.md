# What survives authenticated replay?

[Paper 1, Technical Postscript 3ac.1–3ac.7](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=68) continues the [choice of a program](Branches.md). There are three different questions.

| Question | Sufficient record under the stated assumptions |
|---|---|
| Which normalized outer Unit instances connect the current terms? | Their stock normal start and **designated** target determine the list. Recheck each instance. |
| Which earlier normalized start yielded that list? | A constant family may erase a whole word. At fixed length $n$, the direct grammar can need exactly $3^n$ additional record values. |
| Which later grant checks will the earlier requests pass? | The union of the common baseline and the earlier requirements, if those raw checks are to be charged again. |

The [registered-client audit](../../../verification/paper1_two_regimes/companion/specialize-audit.md) found an actual use of an authenticated instance by two consumers. RCS-1 stores the schema in the step and both expectations, with a common source. The continuation uses the expected right-hand value after verifying its agreement with the authenticated value. Later FSC-1 and THN-1 measurements can drop the Unit step from the observation because the surviving question already gives that value. This evidence supplies no independent right to recover an earlier word after its source has been removed.

## 1. Which substitution laws hold?

[SpecializeDiamond](SpecializeDiamond.agda) proves confluence on the twelve production term constructors of [GenericSubstitutionNaturality](../LawV2/GenericSubstitutionNaturality.agda) with opaque globals, ordinary beta and pair projections. Parallel contraction commutes with simultaneous substitution including the binder case. `triangle` joins all parallel steps at a single development. `from-stock` and `to-stock` compare it with the [existing stock relation](ConsumerSyntax.agda). Unit computation is deliberately excluded from this conversion. The proof requires neither termination of all raw terms nor a new conversion in Rust.

[SpecializeMaps](SpecializeMaps.agda) proves that common reducts are preserved by maps, convertible assignments and arbitrary one-hole continuations. `square` allows an intermediate cached term, normalization of the second map and normalization of the composite map. Whenever normal representatives exist the final terms agree literally. `frame-law` covers a dependent predicate under a binder, both endpoint types and the carried subject. This concerns the requested transport. Substitution alone cannot authenticate it.

[SpecializeFusion](SpecializeFusion.agda) proves the corresponding statements for complete lists of reissued inputs. `Along.all` compares normalized motive and method images step by step. `Along.predicate` handles the full frame. `splice` identifies decoding after a cut with concatenation of the decoded lists. `Use.transport` composes the supplied step actions on evidence, assuming permission to convert and feed a result to the next matching premise. Equality of proofs of transport is not asserted.

## 2. Exact reconstruction in a fixed context

Write $T_Q(b)=E\,Q\,b\,\star$. In a fixed type allow stock conversion bridges and forward applications of this rule at the outside of the term. Every intermediate premise must be checked. Let $d$ count the consecutive outer $T$ nodes in a normal term, descending into the method.

[SpecializeChain](SpecializeChain.agda) proves that stock reduction of $T_Q(b)$ leaves the head, argument positions and point in place. If the start has a normal representative then `read` reconstructs all normalized pairs from that representative and the given length. It also obtains a normal representative of the end. Given normal forms $s,t$ of both endpoints, `length` forces the number of steps to be $d(s)-d(t)$. `recover` and `same-history` identify the entire list of normalized pairs. The type field of each conclusion is rebuilt as the application $Q(\star)$, even when that application will reduce.

[SpecializeReplay](SpecializeReplay.agda) formalizes the least closure containing stock bridges, accepted normalized single instances at a common type and cuts at matching terms. `Policy.fold` gives its universal property. `necessary` and `sufficient` give the exact test. Peel the indicated number of outer calls from $s$, require literal arrival at $t$, and require every recovered pair to pass its individual checks. Truncated subtraction cannot accept a shorter source because arrival at the proposed target would then fail. `SpecializeFusion.New` reduces a specialized run to precisely those new checks.

The parameter `Check` must still supply actual authority, typed inputs, public support and any required predicate transport. The structural replay assumes well-formed endpoints. It checks one fixed profile, with permission to compose independently verified steps. It does not derive a native transitivity certificate. A refusal based on a stale publication, an altered original input, a different cut policy or raw source syntax has a separate test. Inner rewrites and reverse arrows can also defeat uniqueness. See [Routes](Routes.md).

## 3. Exact size of the earlier choice

Fix one free family variable $P$ and a common normal method $m:P(\star)$. Require every outer computation to have type $P(\star)$ up to stock conversion. A lambda motive has Unit domain. Count normalized requests, with fixed length, authority and method. The syntax proof does not replace an object typing derivation or authorize every request.

* [SpecializeInert](SpecializeInert.agda) proves that replacing variables by variables or the point preserves stock normality. The operation cannot introduce a lambda or a pair at the head of a substituted variable, even under further binders.
* [SpecializeMotive](SpecializeMotive.agda) proves that any normal $Q$ with $Q(\star)\simeq P(\star)$ in this profile is exactly $P$, $\lambda u.P(u)$ or $\lambda u.P(\star)$. In the lambda case the substituted normal body is literally $P(\star)$. The argument position alone has two possible preimages.
* [SpecializeCode](SpecializeCode.agda) gives an explicit bijection of length-$n$ words with finite indices of size $3^n$ for direct motives or $2^n$ for lambda motives only. [SpecializeFiber](SpecializeFiber.agda) proves representation of all normalized starts, realizes every word in the structural profile, and proves injectivity and minimum capacity. Distinct normalized starts force distinct codes when the reader must recover the original start, even up to stock conversion. These numbers do not count GF2 candidates.

## 4. An arbitrary later family

Give the family image a stock normal representative $H$, with Unit domain if it is a lambda. The assigned method is common to all words and also has a normal representative. The new observation is the full ordered list of normalized pairs, including the remaining method at each step. Additional records are counted in the worst case over all words at a known length. A single record value means no information is needed.

| Normal $H$ | Direct images | Additional codes for direct starts | Additional codes for wrapped starts |
|---|---:|---:|---:|
| No outer lambda | $3^n$ | $1$ | $1$ |
| Lambda whose normal body uses the input | $2^n$ | $2^n$ | $1$ |
| Constant lambda | $1$ | $3^n$ | $2^n$ |

[SpecializeChange](SpecializeChange.agda) computes the three images. In the middle case bare and expanded images coincide. The frozen image is different exactly when substituting the point and weakening back changes the body. [SpecializeInspect](SpecializeInspect.agda) decides this without assuming equality on the ambient variable set. [SpecializeLoss](SpecializeLoss.agda) lifts the tests to arbitrary words, renders the normal start and recovers the corresponding normalized pairs. Its `later` theorem proves that further fixed substitutions cannot separate a collision by stock term observations. `extra` gives the exact lower bound under a constant family even for readers supplied the reissued list.

[SpecializeMemory](SpecializeMemory.agda) proves the middle-case minimum. With no frozen positions the $2^n$ words of bare and expanded motives all yield one observation. In every case the reader can test which normalized positions ignore their input. One further bit per position suffices to distinguish bare from expanded. The implementation reads the actual normalized motive fields and ignores any extra calls in the assigned method.

## 5. Authority and permission history

The [native two-process probe](../../../verification/paper1_two_regimes/companion/specialize.md) compares sequential and composed maps, their lifts, exact transport requests, reissued packets and the contextual dispatcher. It checks all nine direct two-step starts, the 36 unequal pairs and the four native wrapped matches. Assigning a constant family yields identical normalized receipts at both steps. Assigning a method with a pending call explains the stopping condition. Two further controls give different permission decisions for literally identical backend judgments or for identical checked composite maps. Reissuing a current endpoint cannot attest to a prior decision.

[SpecializeGrants](SpecializeGrants.agda) enumerates the 17 import-closed grant sets. [SpecializeSupport](SpecializeSupport.agda) assigns the least grant set $G(h)$ to a history of raw checks in the contextual grammar. Joining histories takes unions. For all common continuations and states extending a baseline $B$, passing the same grant checks is equivalent to equality of $B\cup G(h)$. The two implications are `future-enough` and `future-forced`. With Unit already available, four possible records and two fixed yes/no probes are sharp. The example uses four expressions that normalize to the point. They may contain a function application, a pair projection, both or neither. If the two histories already passed at the common baseline, `already-paid` proves that no later extension can distinguish their permission needs. This covers grant checks alone. The dispatcher may still reject an out-of-profile equation at full grants.

## 6. Verification and next test

The [default runner](../../../verification/paper1_two_regimes/verify.ps1) checks all fifteen modules and [specialize.mjs](../../../verification/paper1_two_regimes/specialize.mjs). For lengths zero through six, the independent implementation enumerates 1,220 words across both profiles, 1,210,778 ordered pairs, 7,320 assigned chains, 39,942 packets, 47,262 split points and 4,913 comparisons of grant requirements relative to a baseline. Keeping the literal outer packet can retain the entire nested method. The normalized-image bounds require that the old syntax is unavailable.

The [separate native launcher](../../../verification/paper1_two_regimes/companion/specialize.ps1) checks three pinned outputs and also runs under `-OpenSeeds`. The [archive audit](../../../verification/paper1_two_regimes/companion/specialize-audit.md) verifies source and artifact hashes for RCS-1, FSC-1 and THN-1. It distinguishes prior commitments from experiments added here. A general adequacy theorem connecting Agda and the native checker remains open.

**Follow-up.** [One commitment, two clients](Fork.md) gives the exact compatibility and recovery tests. It also separates the ability to recover an answer from the existence of a substitution that computes it.
