# What does the founding computation actually require?

**15 December 2026 · [Paper 1, Technical Postscript 3z.7–3z.12](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=49)**

The [earlier positive equation theorem](Retention.md#6-one-positive-obligation-suffices-under-a-weaker-protocol) gave a test for exact replay. A new audit found a registered equation rejecting the point, with the required value already available to its producer. A different argument now removes the need to fix the producer's program. In the direct Unit fragment **every possible specialization of a generic section reveals its input**. There is also a weaker test with a sharply different cost.

## 1. Locate the actual obligation

Read the [source audit](../../../verification/paper1_two_regimes/companion/positive-audit.md) alongside the [native experiment](../../../verification/paper1_two_regimes/companion/positive.md). At B3, before the fresh eliminator is introduced, the parameter context is $P:U\to\mathcal U_0,m:P(\star)$. The Use port asks for a section $s:\prod_{x:U}P(x)$, and the Compute port names that section with the identity context map. The equation is $s(\star)=m$. Here $U$ is Unit.

* With $P$ constantly Unit and $m=w$, the point is a typed reply at the constructor and fails. The method is an input to Use. Reading its supplied image gives the answer. An incomplete map omitting that image fails. The original probe checks the registered sides without an eliminator authority.
* At $m=\star$, both the identity and the constant-point section pass the specialized constructor comparison but differ at a neutral. Constant $m$ does not type check as a section of arbitrary $P$. These checks establish no second admission in the frozen candidate grammar.
* After generation, filling the cited section produces exactly the admitted constructor equation. The method then occurs on both sides. The checker rejects using a fresh neutral as the constructor. The term $R(\star,w)$ itself requires the extended signature.
* For the two fixed endpoints, $u=S(\star,\star)$, $x=T(\star,\star)$, $y=T(u,u)$, $P(t)=Q(T(t,t))$ and $m=d$. Compute speaks about $s(\star)$, while the call is $s(u)$. Making $T$ constantly the point identifies the indices and leaves $u$ unrestricted. At $Q$ constantly Unit and $d=\star$ the required constructor answer is the point.

Thus the audit supplies the strict equation and its timing. It does not supply compulsory loss of the method or a separate equality at the neutral.

## 2. Read the input without knowing the program

Let $R(a,b)$ denote elimination of $b$ into constant Unit with base $a$, with only $R(a,\star)\simeq a$ and congruence. Let $w$ be the public variable, $L(v)=R(\star,v)$ and call a term live if it is not convertible to the point. Write $a[v]$ for replacing $w$ by $v$. A direct section is a derivation $\star\leadsto w$ using dependent Unit elimination, conversion and composition, with the predicate and the method opaque. Observe at constant Unit and point method.

[UseSection](UseSection.agda) proves that every such derived section computes to the original method at the constructor, including for an arbitrary predicate. Applying a section at $u$ with the above motive recovers exactly the same generic Unit pattern $H$ in the fixed-endpoint problem. Conversely every pattern there can be realized by a section. The two possible-reply relations coincide by [SectionBoundary](SectionBoundary.agda). This reasoning uses elimination once it is available. It does not synthesize the original eliminator in the empty basis.

[ReplyGrammar](ReplyGrammar.agda) gives the exact shape of $H$. In normal form its left branch ends at the point and one of the right children along that branch is the bare variable. The other children are arbitrary live unary terms. At live $v$ the children become $b[v]$, at least one of which is $v$. With $d$ the length obtained by following the right branch,

$$ d(b[v])=d(b)+d(v). $$

**Decoder.** Normalize the supplied reply. Return the point on the point. Otherwise follow the left branch and select a right child of minimum right-branch length. Only the variable has length zero among live unary terms, so all minima are $v$. [BlindRecovery](BlindRecovery.agda) proves this for any program. [ReplyDecision](ReplyDecision.agda) checks the full factorization, rejecting invalid trees, and synthesizes an input and an actual program on success. The input and the normalized generic pattern are unique at a live reply. At the point every pattern collapses. This recovers the erased pattern of calls, without identifying motives or the derivation.

Let $\mathcal R(v)$ be the set of possible replies at $v$ up to conversion. If $r$ belongs to both $\mathcal R(v)$ and $\mathcal R(t)$ then $v\simeq t$. This is stronger than cancellation with a single fixed $H$. For a reader receiving no other history information, $m$ distinct inputs need at least $m$ records even if a different generic derivation may be chosen at each input. `SectionBoundary.lower` proves the finite bound on a realizing family. Saving the input normal form suffices. A reader permitted to issue any locally typed inhabitant at the collapsed endpoints may still choose $d$.

### Independent parameters and the order of closing

[OpenSection](OpenSection.agda) allows extra independent binary operation symbols. Close only the section argument. If the observed point-method reply computes to the point with those symbols open, the observed call tree contains no occurrences of them. Every operation call has a nonpoint head and an $R$ reduces to the point only if both children do. This yields an exact factorization through the section with the extra operations erased. Conversely, independence of their images at a fixed argument implies the open computation by comparison with their all-point images. Setting all operations to one fresh neutral suffices for detection.

Closing everything at once is too weak. A prior constant-index call on $K(\star,\star)$ followed by the required call on $w$ passes that test and fails the open one. The theorem concerns the observed expression. Operations may still occur in intermediate indices and motives.

## 3. Which public fields can force a particular answer?

The verifier sees only $r$, fields $C_i(w)$, the point and $R$. A strict equation for a live $H$ accepts $r=H(w)$ and rejects $r=\star$. [PositiveFields](PositiveFields.agda) proves a necessary and sufficient criterion. Either the verifier can build $H$ from the fields, or it can build a field from the fields and $H$, using $H$ at least once. The forward implication descends matching nodes to the first material discrepancy. Variable counts are additive under $R$ even after contraction. A construction that uses the reply must lose a variable when the reply is changed to the point. For sufficiency, put the indicated construction on one side of the equation.

[PositiveSearch](PositiveSearch.agda) decides both alternatives for any finite menu. It retains both possibilities at a subtree, since a whole-field copy can hide a second construction that uses the reply. [VerifierAccess](VerifierAccess.agda) translates the resulting equations into mixed checks in the original calculus. Any point-rejecting equation must use a live field. A reader with access to that field and an external syntax decoder can already recover the input. [PositiveSolver](PositiveSolver.agda), using the normalization in [MixedQuery](MixedQuery.agda), solves arbitrary mixed equations without a proposed answer. In a solvable strict equation the live answer occurs as a literal subtree of one of the normalized open sides. An incompatible later occurrence can still invalidate a first candidate.

| Available fields | Can verify $H=L(w)$? | Can construct $H$ using only fields and $R$? |
|---|---|---|
| $w$ | Yes | Yes |
| $L(H)$ | Yes, compare $L(r)$ with the field | No |
| $R(H,w)$ | No, even though $H$ occurs in it | No |
| $D=R(w,w)$ and $C=R(H,D)$ | Yes, compare $R(r,D)$ with $C$ | No |

[SingleField](SingleField.agda) proves that one live field works precisely when $H=A[C]$ or $C=A[H]$ for a live unary $A$. The first direction is the criterion for producing the answer. [UniversalTests](UniversalTests.agda) proves that a fixed finite menu capable of stating a strict equation for **each** possible program must include $w$ up to conversion. It may choose a different equation per program. If the fields each have at most $k$ variable leaves, use the pattern obtained by starting at the point and appending the variable $k+1$ times. It cannot be used inside a field with that budget or copied from one. Its final child requires $w$. The test size is sharp when menu length is unrestricted, since storing each smaller target covers a finite suite without storing $w$.

## 4. An observer that must work for every program

The verifier may now have an independent reference. At a live input $v$, both $L(v)$ and $R(L(v),v)$ belong to $\mathcal R(v)$. A mixed equality holding on the entire range therefore holds on every expression by [SectionBoundary](SectionBoundary.agda). Even an arbitrary conjunction of such equalities admits the point, which is outside the range.

[LargeAnswers](LargeAnswers.agda) proves the stronger finite adaptive statement. Given the tree of questions first, there is **one** derived section giving a common equality transcript at all live inputs. A nonuniversal equality has at most one exceptional live solution. Repeating enough constant-index calls makes every observed reply too large to be one of the exceptions. This leaves room for a verifier who knows the program first to choose a different question.

### The exact criterion for directed questions

Allow nodes asking $a\leadsto r$, $r\leadsto a$ or a mixed equality, where $a$ is fixed at that node. Define

$$ v\preceq_E t\quad\Longleftrightarrow\quad\exists b\quad v\leadsto b[t]. $$

[Envelope](Envelope.agda) decides this relation by recursion on the source. A match for a recursor either fits inside the original input or splits into matches of both children. [DirectedQuestions](DirectedQuestions.agda) proves that $L(v)$ is the **least** possible reply at $v$ for direct transfer. A single fixed request $L(v)\leadsto r$ separates $v$ from $t$ for all choices of program iff $v\not\preceq_E t$, with success on $v$ and failure on $t$. For the original pair $w,L(w)$ the request $L(w)\leadsto r$ always works. An occurrence of $w$ in a wrapper around $L(w)$ cannot be reached entirely by left edges.

[FiniteObserver](FiniteObserver.agda) proves the converse for the full finite adaptive interface. For live inputs admitting both embeddings, every such tree has one common section giving identical transcripts. First make the reply large enough to eliminate all fixed destination requests and all nonuniversal equalities. Each possible request from a fixed source can then be made true by appending constant-index calls with templates formed by turning all the leaves of each required right child into variables. Appending preserves earlier successes. The construction covers even branches the observer never takes. Mutual embedding ensures the same possible sources. The pair $w,R(w,w)$ is a concrete example. Its complete replies remain disjoint.

The order of quantifiers is essential. This is a decision about the existence of a finite observer robust to **every** direct implementation. It imposes no limit on a syntax reader or on a client allowed a different test after inspecting the program.

## 5. Only a positive move is owed

Suppose the receiver owes only a value $r$ satisfying $L(v)\leadsto r$ at the verifier's own $v$. The verifier can construct the evidence after receiving $r$. Generic origin implies this property. The converse fails.

[PositiveMove](PositiveMove.agda) proves that any finite set of histories admits **one** common reply. Begin with the point and append each input on the right. Each requested call can be retained by pruning. Yet no finite set of replies covers all histories. In the family $v_i=L^i(w)$, satisfying the request requires a variable at exactly $i+1$ right turns. A finite output vocabulary has a maximum such depth.

One common reply to $v_0,\ldots,v_{n-1}$ costs at least $2n$ nodes counted as $R$ occurrences plus variable occurrences. Distinct depths need $n$ leaves and the largest depth needs $n$ recursors. A point base followed by the right-associated tree of $n$ variables attains it. The proof includes the raw [small evidence](SmallEvidence.agda) statements. Neither a bound on the number of fields nor an accounting of shared syntax is implied.

## 6. Independent checks

[positive.mjs](../../../verification/paper1_two_regimes/positive.mjs) is part of the default [runner](../../../verification/paper1_two_regimes/verify.ps1). Its observations include the following.

* Of 50,625 ordered equations on 225 normalized sides, 2,284 have a unique live solution and reject the point. A further 84 also accept the point. The proposed live answer was located on a normalized side in both cases.
* Among 14,641 live single-field and target pairs, 168 allow only production in the forward direction of the factor test, 168 only the reverse, and 121 both. Among 878,460 choices with two distinct fields, 84 require both fields for verification.
* With at most five recursors there are 109 eligible patterns and 516 inputs. The 56,244 trials give 56,136 distinct replies. Only the 109 point trials merge. All 18,540 ties for minimum depth agree.
* Among 7,260 distinct unordered live input pairs, 1,835 have both embeddings, 4,409 exactly one and 1,016 neither. One template yields identical transcripts for every mutually embeddable pair on all 516 bounded fixed sources.
* All 1,024 subsets of ten small inputs admit one common positive target each. Enumeration of 66,707 normal targets through cost 14 gives minima $0,2,\ldots,14$ for $n=0,\ldots,7$. Each tested minimum is unique. The Agda theorem proves the cost, without a uniqueness assertion for the minimizer.

The sender and verifier roles above are mathematical hypotheses. The pinned [B3/GF2 execution](../../../verification/paper1_two_regimes/companion/positive.md) tests a narrower set of real judgments. Run its PowerShell launcher separately or use the optional `-OpenSeeds` branch. The ordinary runner needs no companion checkout.

## Follow-up

[The downstream comparison](Consumer.md) now tests all three alternatives on a common receiver. The open body reproduces the registered applications. The exact section and the compiler's choice of motive remain observable under stronger checks. The comparison also separates Unit products from general functions.
