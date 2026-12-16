# Evidence after substitution

**15 December 2026 · [Paper 1, 3p–3t](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=33) · [Previous experiment](ReceiverCost.md)**

A laboratory has an offered receipt. Another laboratory will later supply an operation $S$, a predicate $Q$ and evidence $d$ at the original index. Which changes of receipt can the first laboratory allow?

The answer depends on the promise to the second laboratory. The strongest new positive result is a way to build **one open program from separate existence at all terminal operations**. It works after erasure for direct transfers of evidence. It fails if a client may insist on the original witness whenever the endpoints later become equal. The failure has a small example that can also be run against the pinned checker.

## What is fixed and when?

1. Erase the original ambient mark by $z:=\star$. Keep $S$ open. The remaining key is $K(p)=\operatorname{nf}(p[z:=\star])$, using $R(a,\star)\simeq a$. Here $R$ is Unit elimination with constant Unit motive. An occurrence of $S$ has no reduction rule until supplied.
2. Admission sees a trusted view and an untrusted offer. The view includes **all** independent information then available, even a separately supplied request. Every honest offer must pass. A decision may precede the delivery of $d$. If the verifier can already read the type of $d$, include that type in the trusted view.
3. A terminal request supplies a binary body for $S$ built from its arguments, a fresh Unit variable $w$, $\star$ and $R$. The former mark has already gone. The proposed index is the result of the actual plan decoded by [the external reader](ContextualReceipt.agda). In the mathematical statements below $x,y$ are the source and proposed residuals. The predicate is opaque.

| What the client may demand | What follows |
|---|---|
| The very same raw transport request | The whole original equation is recoverable. Its spelling can distinguish equal keys. |
| The right Unit answer up to conversion | $K$ is a minimum trusted record by [3o](ReceiverCost.md). |
| Some direct evidence at the offered index | The minimum remains $K$ even if separate programs are allowed. More individual offers can pass. |
| Some evidence, with a uniform return to the point | Every pair can be served if both endpoints are available at delivery. A wrong answer can pass. |
| The original witness whenever the endpoints become equal | In the direct fragment there is an exact extra test. In a relation-preserving model admitting functions and pairs, a single trusted state suffices at selector depth one. No finite set suffices at depth two. |

The last row deliberately gives the program designer both indices after admission. It charges the advance decision for the information it uses. It does not price storage for later delivery, impose a time bound, or exhibit one expression taking unknown receipts as arguments.

## 1. The fixed-request experiment

[TransportAnchor](TransportAnchor.agda) reconstructs $\Gamma,A,l,r$ from the consequence $\Gamma,Q:[A]\mathcal U_0,d:Q(l)\vdash d:Q(r)$. Rebuilding checks the fields that extraction alone ignores. For the instance $R(p,\star)=p$ after erasure the consequence determines $K(p)$. The converse fails even for $p$ versus $R(p,\star)$. The proof concerns unbounded raw indices and a syntactic schema. It does not decide well-typedness of arbitrary inputs.

The [audit of the registered rules](../../../verification/paper1_two_regimes/companion/anchor.md) found a real constraint at the use port and the origin replay. The step from a rule to its instance still takes the method from the supplied substitution. The later sharing program supplies its own exact references. The saved public grants alone cannot recover the lost method.

In the [native replay](../../../verification/paper1_two_regimes/companion/link.md) the verifier receives the original request independently. With this input, 26 of 40 comparisons pass. When an offer brings its own matching request, 40 of 40 pass. These counts include the literal spelling control and agreement cases. They are not estimates of an error rate. In particular the old pair $\star,S(\star,\star)$ passes both ways at both projections and fails both ways at constant $w$ and the fresh equality test. The second experiment changes the statement to be established.

## 2. A decision procedure and an information bound

[DirectedEvidence](DirectedEvidence.agda) proves

$$
x\leadsto y\quad\Longleftrightarrow\quad\operatorname{nf}(x)\sqsubseteq\operatorname{nf}(y).
$$

The left side allows conversion, composition and steps $A[\star]\leadsto A[t]$ by dependent elimination into $Q(A[-])$. The right side means that one can prune the larger tree by replacing subtrees by points and contracting. At a surviving $R$ one must try both matching children and dropping the right child to continue at its base. At a selector one must match its label and compare both arguments unless cutting the whole subtree. Strict pruning decreases the number of nonpoint nodes. Thus two opposite moves imply conversion. The decision procedure builds a program or refutes every such program.

[TerminalEvidence](TerminalEvidence.agda) proves the equivalence with the earlier direct evidence syntax at a terminal request, including the stricter criterion for computing to $d$ in the open context. [SmallEvidence](SmallEvidence.agda) starts one step earlier with raw expressions, local binders, universes with raising, $w,Q,d$, small Unit elimination and conversion on checked indices. Its typing inversion forces a level-zero motive to be Unit or $Q(A)$. It proves the converse compilation too. The fragment excludes extra globals, large elimination, object functions, pairs, eta and equality reflection. It is not a proof of adequacy for the Rust checker.

[PriorAcceptance](PriorAcceptance.agda) permits several possible trusted views per source. If two sources share a view, admitting each honest offer admits both exchanges. At the single fresh equality test of 3o, even the existence of a direct term in each direction suffices. Antisymmetry gives equality there. Reflection gives equality of keys. Conversely, accepting exactly the matches of a recovered key is safe. For an arbitrary relation of sources to views the sufficiency construction is relational. It needs no assumption that the relation is decidable. From a trusted raw goal the checker can compute the key.

[ReturnCollision](ReturnCollision.agda) isolates the additional power needed to evade this minimum for mere inhabitation. If the point and $S(\star,\star)$ share a trusted view, try the honest point offer at the second source and let $S$ return $w$. One gets a move from $Q(w)$ to $Q(\star)$. Substitution generalizes this return. Together with forward elimination it suffices for all pairs. The native checker accepted the return via the motive $t\mapsto Q(t)\to Q(\star)$ with the Functions grant. The original four grants rejected that particular program. The raw small calculus rules out every return in its own scope.

## 3. When can the order of choices be reversed?

[HandoffTest](HandoffTest.agda) proves a constructive implication. Fix $x,y$ before making the following choices.

$$
(\forall\sigma\;\exists h_\sigma:x\sigma\leadsto y\sigma)
\quad\Longrightarrow\quad
\exists h:x\leadsto y.
$$

Specialization gives the converse. No coherence of the $h_\sigma$ is assumed. The new $h$ may specialize to different programs. In `PriorAcceptance.from-terminal`, this applies directly to a decoded offer with its actual compiled outputs. The pair is fixed throughout. This does not produce one term abstracting over arbitrary receipt placeholders.

Let $L_j(t)$ put $j$ copies of $R(\star,-)$ around $t$. Take a common upper bound $k$ on the heights of the inputs using zero at leaves, $\max(h(a),1+h(b))$ at $R(a,b)$ and $\max(1,h(a),h(b))$ at $S(a,b)$. Use the single test

$$
S(a,b)\mapsto R(w,L_{k+2}(R(w,R(a,R(b,L_k(w)))))).
$$

The proof of `Guard.reflect` shows that a pruning between images can be read back as an open pruning. An image cannot match the long padding at the wrong depth. The final marked tail prevents skipping into one of the arguments. Thus `lift-one` uses a single instance. The procedure `alternative` gives an open move or a specific terminal request with no direct solution.

The dependence on the pair is essential. [FiniteHandoffs](FiniteHandoffs.agda) uses $u=S(\star,\star)$, $A_0=u$ and $A_{i+1}=R(u,A_i)$. For any $d\geq1$ consider

$$
X_d=S(L_d(u),\star),\qquad Y_d=S(S(A_d,A_d),\star).
$$

There is no move from $X_d$ to $Y_d$. Yet a body ignoring its arguments or reaching **either** argument along a path with at most $d$ right edges passes. When following that path a left edge costs nothing, a right edge uses one wrapper, and the stack absorbs the unused wrappers. This defeats every fixed finite family. The body $L_d(R(w,a))$ fails and has right depth $d+1$. This is sharp for total right depth. A test for equality and a test for one direction of transfer solve different problems.

## 4. The price of keeping the original witness

A tie occurs when $x\sigma\simeq y\sigma$. On such requests require the specialized term to compute to $d$. Let $c$ be the constant operation returning $w$. [TiedEvidence](TiedEvidence.agda) proves the following exact equivalence in the direct calculus.

$$
\exists h:x\leadsto y\ \text{keeping }d\text{ on every tie}
\quad\Longleftrightarrow\quad
(x\leadsto y)\ \land\ (xc\simeq yc\Rightarrow x\simeq y).
$$

For necessity, trace the elimination scrutinees. Every one has to compute to the point to get $d$ back. The test $c$ reflects this property. For sufficiency, use identity for convertible endpoints. Otherwise erase the old mark in the whole program. If $S(\star,\star)$ becomes the point, every scrutinee drops out. If it stays nonpoint, count occurrences of $w$ in the terminal normal form. Along a pruning this is monotone and cutting a nonpoint outside a selector strictly reduces the count. Equality of the images of comparable terms therefore implies equality at $c$.

Take $u=S(\star,\star)$ and $v=S(u,u)$. A direct move exists and each terminal request separately admits a choice satisfying the law. The displayed implication fails for $c$. In the native control the specialized eliminator and $d$ both check at $Q(w)$. Stock comparison distinguishes them. This experiment tests one program. The quantified negative follows from the proof in the stated calculus.

### What if dependent functions and pairs are available?

[RelatedEvidence](RelatedEvidence.agda) builds a two-world model. Unit values are trees with a point, a neutral, ordinary $R$ nodes and selector nodes. The graph relating the worlds replaces selector nodes by a neutral. A code carries a set of elements and maps in both directions between that set and trees. No inverse laws are imposed. Relations must respect both maps. At the point Unit induction returns its base. At a nonpoint it emits the base as a tree, forms an $R$ node with the scrutinee and decodes into the requested fibre. The comparison is closed under this induction, dependent functions and pairs, and universes of codes. The proof does not assume that every operation of the native checker respects it.

The left selector constructs a node and the right selector constantly returns the neutral. Use a constant Boolean family on both sides. Encode every bit by the point and decode every tree as false. Permit a right false bit at every index and a right true bit only at the designated original left index. Related inputs must give related outputs. Thus even keeping the one right true bit forces the left target to equal the left source, which is equality of open normal forms. There is also a relation-preserving adapter between any two endpoints via the point. On $u,v$ that adapter changes true to false.

[EvidenceDepth](EvidenceDepth.agda) asks for equality of the original and resulting dependent pairs of index and evidence on ties, for all operations and predicates. This avoids choosing a proof of equality for transport.

* At selector depth at most one, normal residuals use only $\star,R$ and the atom $u$. A nonpoint interpretation of $u$ gives an injective substitution. Every surviving proper wrapper around the substituted tree is larger than the tree itself. If $u$ becomes the point the whole grammar collapses. Use identity for equal trees and the adapter via the point for distinct ones. All pairs can pass admission.
* At selector depth two the terms $p_i=S(L_i(u),\star)$ are distinct open normal forms, all tied at the constant neutral. The bit test forces $i=j$ for any served pair. An honest admission rule restricted to this family must be injective in its trusted records, even if offers have unlimited size. On any finite subfamily saving the identifier and accepting the matching identifier achieves that bound for the honest offers.

The threshold counts selector nesting, with ordinary $R$ nesting unrestricted. The bit is an external semantic test. It is not an extra public constructor in the founding signature.

## Reproduction and checks

Run from the repository root with the [Paper 1 toolchain](../../../verification/paper1_two_regimes/README.md).

~~~powershell
./verification/paper1_two_regimes/verify.ps1
node --input-type=module -e "import {checkDirectedEvidence} from './verification/paper1_two_regimes/directed-evidence.mjs'; console.log(checkDirectedEvidence())"
~~~

The full run checks 184 local Agda modules and the generated replay. The eleven modules linked here also passed individually with `--safe --without-K --ignore-interfaces --no-libraries`. The optional [fixed-request driver](../../../verification/paper1_two_regimes/companion/link.md) has separate pinned sources and six output hashes. It is included in the `-OpenSeeds` branch.

The [independent control](../../../verification/paper1_two_regimes/directed-evidence.mjs) enumerates 7,882 sources, 275 raw erased indices and 61 normalized keys. It compares recursive pruning against generated cuts and replays the moves. These are finite checks of the constructions.

| Check | Outcome |
|---|---|
| 3,721 ordered residual pairs | 258 direct moves including 61 identities |
| One fixed equality test used to test direction | 338 positives, 80 spurious |
| Padded test with $k=5$ | All 3,721 judgments agree |
| 104 fixed tests | All pass $X_9,Y_9$ despite open failure |
| 197 strict moves | 118 fail the witness condition |
| 100 later operations | 11,345 ties between distinct comparable terms |
| 64 distinct depth-two sources | 4,032 ordered exchanges fail the marked-bit condition |

## Follow-up test for Wall 1

Find a registered comparison of two ways to serve **the same fixed request**. One way specializes a program accepted while $S$ was open. The other uses the identity after a later substitution has made the indices coincide. Check whether the client can demand equality of the two witnesses, and whether the earlier program was free to choose its witness. The pair $u,v$ with $S$ constantly fresh is the smallest example used here. Retain the independent request, the permission to read it, and the timing of admission in the trace.

A rule already prescribing $d$ at convertible endpoints gives no such new demand. If comparison is required, check whether the licensed constructs all preserve the displayed relations, including the precise universe and conversion rules. Otherwise look for a licensed implementation outside the model. To infer [contextual internalization](../LawV2/ContextualInternalizationAndCensus.agda) one still needs a public obligation with the appropriate polarity and genericity, plus exclusion of equivalent licensed representations. The experiments alone do not force functions, pairs, the climb to $M_{10}$ or a stopping rule.

[The next investigation](EndpointCapacity.md) tests the two routes with the native checker. It also counts how many replies remain possible when the client retains both endpoint indices.
