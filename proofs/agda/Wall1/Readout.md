# Can reuse of a constructor comparison supply a readout?

[Paper 1, technical postscript 3aj.1–7](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=120) continues the [selector test](Coverage.md). Put $A=P(\star)$ in the context $P:[U]\mathcal U_0$, $v,w:A$ with $n$ additional local inputs of type $A$. Here $U$ denotes Unit. A readout $d:[A]U$ retaining its input would make $E(\lambda t.A,x,d[y])$ a test retaining both inputs.

**Result.** In the first-order system of [ReturnSyntax](ReturnSyntax.agda), reusing constructor comparisons cannot produce that readout. Even in a finite stack of fresh comparison contexts, the old Unit and payload judgments are exactly the original judgments on the same terms. There is one Unit answer and there are exactly $n+2$ payload answers modulo the constructor congruence. The stronger occurrence theorem rules out a selector even before computing at the constructor.

## What a receipt remembers

For the registered instance $L=E(M,m,\star)\to m$ at $T=M(\star)$, write

$$
R=\lambda Q:(T\to\mathcal U_0).\lambda q:Q(L).q,\qquad
B=\prod_{Q:T\to\mathcal U_0} Q(L)\to Q(m).
$$

In the pinned UPA-1 implementation see `experiments/pen-unit-audit/src/proof.rs`, lines 251–290 and 339–438. The [authority audit](../../../verification/paper1_two_regimes/companion/transport-audit.md) separates the registered rule from ordinary conversion. Under stock conversion $E$ stays opaque.

| Observation | Recoverable up to stock conversion |
|---|---|
| Desired type $B$ | Carrier and both endpoints |
| Stored term $R$ | Carrier and left endpoint, hence the motive and method at a registered constructor |
| Partial application $R\,Q$ | Exactly the evidence type $Q(L)$ |
| Full application $R\,Q\,q$ | Exactly the supplied evidence $q$ |

[ReadoutReceipt](ReadoutReceipt.agda) proves the two sharp stock typing criteria given the indicated source judgments. The universal goal checks exactly when $L\equiv_s m$. The application at $Q(m)$ checks exactly when $Q(L)\equiv_s Q(m)$. [ReadoutReceiptObservation](ReadoutReceiptObservation.agda) proves the information claims about terms and types, without recovering any additional archive fields. [ReadoutReceiptPrefix](ReadoutReceiptPrefix.agda) proves insensitivity for a stock-checked predicate or readout whose generic body admits a public presentation in the binary prefix.

[ReadoutReceiptExample](ReadoutReceiptExample.agda) separates direct $P$ and wrapped $\lambda t.P(t)$ motives, then identifies the stored terms under an explicit typed expansion. In the constant-motive example the candidate selector literally contains two payloads, its stock normal form contains only $x$, and constructor comparison gives $x$. [ReadoutReceiptFlow](ReadoutReceiptFlow.agda) propagates fully applied wrappers through substitution, application, abstraction and composition. At a public endpoint `erase` and `complete` identify this raw relation with the entire stock conversion class. This upper bound grants no authority to issue a receipt.

## The derivation theorem

1. [ReadoutTrace](ReadoutTrace.agda) keeps a tree of occurrences and a separate class for interpreting types. The class of a use is the class of its method. [ReadoutSubstitution](ReadoutSubstitution.agda) proves that evaluation commutes with renaming, plugging and substitution of declaration bodies. Type class is invariant under the generated congruence, including an arbitrary surrounding predicate. Raw occurrence count need not be invariant under such a comparison.
2. [ReadoutSound](ReadoutSound.agda) proves soundness for the existing inductive judgment, including cuts through arbitrary intermediate contexts. An interpretation specifies which trees are allowed at each class. The proof works separately for `basic`, `fromSeed`, `toSeed`, `paired` and `direct`. Only the first policy is needed for the positive examples. No rule types general object functions or pairs.
3. [ReadoutLiteral](ReadoutLiteral.agda) interprets the original declarations. A Unit tree reduces to the point. A fibre tree follows the method to a single name, with no payloads in motives or indices. `pick` is defined even on raw intermediate terms and is invariant under the congruence. [ReadoutIndependence](ReadoutIndependence.agda) proves literal independence under simultaneous local and declaration substitutions. A predicate **defined** over this prefix ignores the additional payload parameter. A fresh predicate need not.
4. [ReadoutFresh](ReadoutFresh.agda) lets new predicates and operations returning evidence at new predicates remain free. All such predicates are interpreted in a separate class. At the old result types $U,A$ the term cannot contain a fresh name, even inside a motive. [ReadoutExchange](ReadoutExchange.agda) supplies the concrete change $q:Q(E(\lambda t.A,w,\star))$ to $q:Q(w)$ at syntactically distinct types. For stacks of arbitrary pairs $Q:[T]\mathcal U_0$, $q:Q(l)$, `drop-unit` and `drop-data` substitute constant Unit and the point, and prove that the original expression is fixed. `lift-old` gives the converse. The proof preserves the policy and number of local payloads.
5. [ReadoutCompile](ReadoutCompile.agda) counts literal occurrences on the compiler image with two locals. [ReadoutPanel](ReadoutPanel.agda) uses [one-erases](CoverPrefixPanel.agda) to show that even all these replacements, including arbitrary stock-convertible implementations, cannot separate $S(v,S(H,w))$ from $S(v,S(v,w))$. The hidden leaf $H$ is the checked nonpublic return of [3ai.4](Coverage.md). Only the generic pair needs the stock typing judgment. No stock check of the replacement at its converted type is assumed.
6. [ReadoutTower](ReadoutTower.agda) sets $r_0=\star$, $r_{i+1}=E(\lambda t.U,r_i,\star)$ and $b_i=E(\lambda t.P(t),y,r_i)$. The stock type $P(r_j)$ is available exactly for $j=i$. At $i>0$ the constructor changes of type are useful. They deliver the same expression at $A$ with the same one occurrence. All $b_i$ represent $y$. This gives examples of arbitrary depth without asserting a minimum number of steps.

## Sharp cost for the answer

[ReadoutRank](ReadoutRank.agda) classifies checked terms by `Fin (2 + n)`. Every atom is attainable, and equality of codes is equivalent to constructor congruence across policies. Even a recorder allowed to retain extra distinctions needs $n+2$ records if equal records imply equal answers. For invariant records, factorization through this classifier is unique pointwise. [ReadoutRankCut](ReadoutRankCut.agda) computes local substitution as coordinate lookup, proves identity and composition modulo the comparison, and treats a typed replacement of both constants.

[ReadoutRankTests](ReadoutRankTests.agda) proves that $k$ external trials suffice exactly when $n+2\le 2^k$. Each trial plugs in closed answers relative to $P,v,w$ and reads the output class as one of the labels $v,w$. Even adaptive tests satisfy the lower bound. The fixed construction reserves the two constant words, assigns distinct remaining words to locals and tests by columns. For $n=2$, giving the two inputs words $vw,wv$ separates all four classes in two trials. This experiment assumes an external observer. It supplies no internal binary type or readout.

## Which part depends on the proof term?

[ReadoutModel](ReadoutModel.agda) varies the evidence action at a reflexive endpoint while keeping the section and constructor computation fixed. Two indices are observable. Each admitted motive includes a continuation to the second index. Flipping binary evidence according to the method copies the method into the returned seed and gives a selector computing OR for the specified continuation. This model tests the comparison telescope alone. It changes the evidence action of the actual receipt.

At the constant binary predicate, under commutation with the evidence swap, independence on the first seed is equivalent to privacy for every finite adaptive client of the displayed grammar. Methods may depend on the secret and earlier results. Clients can combine results but cannot directly output the secret. A uniform flip is private and fails reset.

[ReadoutModelFinite](ReadoutModelFinite.agda) assumes commutation with **all endpoint bijections across predicates** at fixed motive and method. Among finite-coded fibres the only freedom is one bit choosing identity or exchange on all two-element fibres. In this class commuting with a single constant reset on the binary predicate, acting identically on every fibre and naturality for all predicate maps are equivalent at that method.

[ReadoutModelUniversal](ReadoutModelUniversal.agda) uses all small predicates on a binary method type. For a fixed seed $u:X$, independence for every possible action is equivalent to $h_X(u)=u$ for every $h:\prod_{Y:\mathrm{Set}}Y\to Y$. The extended separating example assumes an explicit classifier. Allowing every external set family as a motive for Unit elimination would already force each index equal to the point. No unrestricted two-index model is inferred.

## Checks and remaining question

The [default runner](../../../verification/paper1_two_regimes/verify.ps1) checks all 21 safe modules and the independent [finite control](../../../verification/paper1_two_regimes/readout.mjs). The bounded grammar permits up to six eliminators, including those in a motive index. It yields 197 Unit expressions and 63,452 payload expressions. Of the latter, 60,900 use the bound index, 3,764 pass stock inference and 2,500 already have literal type $P(\star)$. All four sources occur equally often. The program also checks 763,788 fully applied transports, all 16 binary actions and 5,705 fibre maps through size five.

The [archived probe](../../../verification/paper1_two_regimes/companion/readout.md) gives reproduction commands, pinned inputs and output hashes. Six constructor receipts, two seeds, reissue after composition and two positive controls distinguish the authenticated records from their applied results. The general proofs concern the reference calculi. Correspondence for all native judgments remains open.

[The next test](FunIndex.md) adds function-valued motives. With $d_z(y)=E(\lambda t.A\to U,\lambda a.\star,z)(y)$, ordinary beta conversion can leave $y$ visible even at $z=\star$. The constructor equation there makes $d_\star(y)$ equal to $\star$ after application. The new theorems separate the function grant from the free index, including arbitrary later arguments to a function defined over the original names.
