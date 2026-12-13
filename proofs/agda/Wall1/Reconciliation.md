# When reconciliation requires distinct comparisons

**The conjecture holds in its existential form.** There are independently committed local contexts for which preserving the available reconciliations requires inequivalent comparisons between exactly the same endpoints. One shared position suffices. A particularly small reversible example has exactly two classes. A rule that reads both private commitments can consistently leave only one.

The new issue relative to [the path study](Paths.md) is where the distinguishing comparisons come from. The hypotheses below supply **one** possible contact and a constraint on admission. The proof produces two inequivalent contacts. It first works entirely with ordinary sets, private records and changes of coordinates.

## 1. The smallest experiment

Each of two sites has two positions and can permanently mark one. A mark, called a *pin* below, records which position its owner selected. The owners can use different local names. Neither site's coordinate system tells it which of the other site's positions corresponds to its own.

[IndependentFork](IndependentFork.agda#L72) implements this as a system of [strict commitments](Commitment.md). Each owner can choose either position once. Both orders are legal for every pair of choices. The two orders are distinct derivations ending at the very same world. Each act adds a retained fact and no nonempty trace can return to its origin, even after a change of presentation. Independent permutations of the two sites' coordinates recode the whole protocol, including refusals.

Fix one completed history and retain it throughout. We now ask which comparisons a separate service can perform at this pair of contexts. Write $x$ for the selected left position, $x'$ for the other, $y$ for the selected right position and $y'$ for the other. These names describe their roles in the proof.

| Comparison | Image of $x$ | Image of $x'$ | Does the delivered left mark coincide with the right mark? |
|---|---|---|---|
| $f$ | $y$ | $y'$ | Yes |
| $g$ | $y'$ | $y$ | No |

The receiver runs one local equality test. The sender supplies the same input in both trials. Nobody revises a commitment. The two markings have separate owners, so they may occupy the same position without becoming the same fact.

The point of the proof is to derive when both rows must be available. Listing two permutations by itself would leave that question open.

## 2. One shared position suffices

### Theorem for partial overlap

A proposal $i$ embeds the two local sets of positions into a joint space

$$
 X \xrightarrow{\ell_i} J_i \xleftarrow{r_i} Y .
$$

Both maps are injective. A contact $s\sim_i t$ means $\ell_i(s)=r_i(t)$. Each proposal has its own joint space. An owner can recover its distinctions. For example, a local predicate $P$ extends to the joint space by asking whether a point is $\ell_i(u)$ for some $u$ satisfying $P$. On left inputs this recovers exactly $P$ by injectivity. The two owners keep distinct predicate names.

Assume the following.

1. A rule on the unmarked interfaces permits some proposal $k$ with at least one contact $s\sim_k t$.
2. The permitted proposals are closed under independent changes of the two local coordinates. Specifically, for each allowed $k$ and each pair $a,b$ of bare permutations, some allowed proposal realizes every renamed contact $a(s)\sim b(t)$ of $k$.
3. Those permissions survive the two particular commitments under consideration. Equivalently for this application, we can start with a class of proposals checked only against the bare interfaces and still available at the marked pair.
4. The available changes of coordinates can take $s$ to the left pin $x$, and $t$ to either the right pin $y$ or a position $z\ne y$. The proof uses only those two instances of closure.

**Then two admissible proposals at the same marked endpoints are inequivalent.**

*Proof.* Rename the contact once to $(x,y)$ and once to $(x,z)$. Retention supplies both proposals $i,j$ at the fixed history. The first has $\ell_i(x)=r_i(y)$. The second has $\ell_j(x)=r_j(z)$. If the second also identified the two pins, injectivity of $r_j$ would give $z=y$. Thus the answers differ.

Any isomorphism of the reconciliations must carry the two local marks and commute with the two embeddings. It therefore takes coincident marks to coincident marks. Its inverse reflects coincidence. This rules out an isomorphism even if each trial is independently rewritten in different coordinates. $\square$

[PartialReconciliation](PartialReconciliation.agda#L58) checks the argument. [OneContact](PartialReconciliation.agda#L107) implements the proper partial case. A proposal supplies one position from each side. The joint space has three points, one shared, one left-only and one right-only. All local distinctions survive and precisely the proposed pair meets. There is no total identification of the two interfaces in this construction. The theorem gives a lower bound of two classes here.

The key step has two parts. Renaming a proposal while moving the marks with it only changes the presentation. Retaining permissions across different choices of marks makes the renamed proposal available **at the original marks**. This second step has independent content.

## 3. Where the admission condition enters

For reversible comparisons, each proposal is a bijection $f:X\to Y$ of the bare interfaces. Fix the source, including its pin $x$. Let $A_y(f)$ mean that $f$ is admitted when the receiver's private pin is $y$. Consider the following two conditions.

* **Covariance.** If $A_y(f)$ holds, then $A_{b(y)}(b\circ f)$ holds under any change $b$ of target coordinates. The Agda version accepts any pointwise equal presentation of the composite.
* **Independence from the receiver's pin.** For a fixed proposal $f$, $A_y(f)$ implies $A_v(f)$ for every possible receiver pin $v$.

**If one proposal at one receiver pin is admitted, all bijections are admitted at every receiver pin.** Given $A_y(f)$ and any proposed $g$, use $b=g\circ f^{-1}$. Covariance gives $A_{b(y)}(g)$. Independence gives $A_v(g)$ for the desired $v$. This is [Policy.full](Reconciliation.agda#L152). The proof needs no constraint on what the source knows.

On two positions the two rows in §1 now follow. More generally, given a way to move any target position to any other and a second position distinct from $y$, [Policy.At.force](Reconciliation.agda#L256) constructs both outcomes. [Policy.persistent](Reconciliation.agda#L170) proves the alternative argument using a nonempty, covariant unmarked policy whose permissions survive every target choice.

This marks a boundary for [Paper 0's localizability and commitment](../../../papers/foundations_reality.tex#L322). Reading the receiver's pin can itself be a local operation. Retaining old facts allows old permissions to change. Neither principle alone implies either of the two sufficient admission conditions. In this model the fork has no further commitment acts once both sites have chosen. The comparison service is a separately specified use of the two records.

## 4. Why the answer is invariant, and exactly what it costs

Consider two reversible comparisons at possibly different presentations. Let $a$ and $b$ carry their endpoint records to the new ones, so $a(x)=u$ and $b(y)=v$. An equivalence of comparisons must satisfy

$$
 b\circ f=g\circ a.
$$

Then $f(x)=y$ if and only if $g(u)=v$. At fixed endpoints the allowable coordinate changes fix the corresponding pins. Writing $H_L,H_R$ for these stabilizers, the equivalence classes are the orbits $H_R\backslash\operatorname{Iso}(X,Y)/H_L$. This formulation allows independent renaming on both sides. It does not compare the spelling of the two functions.

[TwoPins](TwoPins.agda#L75) proves the following for two positions.

* Coincidence is a **complete** invariant at fixed endpoints. Two operations are equivalent exactly when their answers agree. The changes of coordinates used in the argument also act on the prepared histories.
* The two possible codes are sufficient even to execute the operation on **either** input. A bijection on two positions is determined by the image of one. [Result.executes](TwoPins.agda#L177) reconstructs the forward action pointwise from the answer and the fixed endpoints.
* The codes must differ in any implementation preserving and reflecting the single coincidence test. Otherwise an affirmative answer could be transported across the equality of codes and produce a false affirmative. [Split.distinguish](Reconciliation.agda#L183) has no requirements on the representation. Any extra instruction used to choose the answer belongs to the operation's input.

This counts actions up to the specified equivalence. Proofs of permission, timings and histories of invocations are outside that count.

### All covariant rules on the two positions

For a fixed source, [Table](TwoPins.agda#L114) proves mutual implications between $A_y(f)$ and the corresponding entry of a two-entry table indexed by $[f(x)=y]$. To see this, suppose two proposals give the same answer. The target change $g f^{-1}$ sends the first pin to the second. This follows immediately on a hit, and on a miss there is only one other position. Covariance transfers permission in both directions. Conversely any rule on the answer is covariant.

At the level of decidable permission this gives exactly four possibilities.

| Permit coincidence | Permit separation | Consequence |
|---|---|---|
| No | No | No reconciliation |
| Yes | No | One class, forced alignment |
| No | Yes | One class, forced separation |
| Yes | Yes | Two classes |

The middle rows expose a sharp tradeoff. If only one row is allowed, querying admission for a fixed proposed map reveals whether it would align the pins, possibly by negating the answer. A rule that permits only alignment is covariant, nonempty and preserves both local records. It is a counterexample to universal necessity. The same result holds if a single shared mark must be carried from one endpoint to the other. If either side has no private mark at all, every matching is equivalent under changes of the unmarked side.

### A quotient taken too early loses information

There is a further exact result for arbitrary bare sets. Let $f,g:X\to Y$ be bijections. Suppose any pair of private markings can be independently added. Then

$$
\big(\forall x,y,\ f\text{ and }g\text{ are equivalent with }x,y\text{ fixed}\big)
\quad\Longleftrightarrow\quad
\forall x,\ f(x)=g(x).
$$

For the forward implication fix $x$ and take $y=f(x)$. The first comparison hits. Equivalence forces the second to hit. For the converse use identity changes of coordinates. See [Stable](Reconciliation.agda#L84).

Before commitment, $g f^{-1}$ already makes any two proposals isomorphic by changing only the unmarked target. If we replace all such proposals by one code and later require that code to support each independently marked use, we lose the distinction just proved. This is a precise instance of the issue in [Paper 5](../../../papers/paper_5_compression_is_not_a_witness.tex#L146). It is possible to keep a representative together with enough information to recover the specific comparison.

This also locates the source of novelty. Adding private marks can make a distinction observable that an earlier quotient suppressed. It supplies no evidence that the underlying maps or the positions themselves appeared from nothing.

## 5. Does this require paths?

**One fixed identification fails.** Each bijection $f$ separately gives a joint space $Y$ with embeddings $f$ and the identity. [Glue](Reconciliation.agda#L99) checks recovery of all owner-specific predicates and the mapping property for maps agreeing on the chosen matching. If two maps $f,g$ were simultaneously implemented by one pair of embeddings, we would have

$$
r(f(u))=\ell(u)=r(g(u))
$$

for every $u$. Injectivity gives $f(u)=g(u)$. One such identification cannot implement the split. A table of operations indexed by the comparison can implement both. Choosing one comparison for a particular actualization is consistent with retaining both in the menu.

**A stronger contract forces distinct paths.** Suppose each reversible comparison $m$ must act by a natural operation

$$
R_m:\prod_{D:B\to\mathcal U}D(a)\to D(b)
$$

at common endpoints in one base. Naturality here means commuting with every fiberwise map of families. Applying $R_m$ to the family $a={-}$ at reflexivity extracts a path $p_m:a=b$. Naturality with respect to evaluation by transport gives $R_m(D,z)=\operatorname{transport}_D(p_m,z)$. If a single client at one fixed input accepts the first output and rejects the second, equality of the extracted paths is impossible. [Split.paths](Reconciliation.agda#L228) checks this using [DependentReplay](DependentReplay.agda). It assumes no path field for the operations.

For the total matching model, the client sends the left pin through the chosen operation and tests the output against the resident right pin. The pins are local arguments. Requiring both to form one globally compatible section would forbid a miss at the outset. The endpoints in the path claim are **images in a comparison base**. An equality identifying the two entire owner records while preserving a test separating their owners would be inconsistent.

[ComparisonData](ComparisonData.agda) is the common signature. The ordinary proof exports all admitted reversible operations with their inverses and the two answers. [ReconciliationTransport](ReconciliationTransport.agda#L26) separately proves, for any data of that signature, that a free Cubical realization exists, the two edges are unequal in every transport realization and no set base can work. Going out by the first comparison and back by the inverse of the second moves the starting position. If it fixed that position, both forward results would agree. The resulting client supplies the motion part of [the fixed-jet problem](Connection.agda). The extension and underivability questions remain separate.

The proper partial example establishes inequivalent comparisons alone. A partial correspondence may have no inverse on the entire interface. Inferring a moving return from that example would require more data.

## 6. More positions and more marks

For $n$ positions at each site, suppose the left has $k$ individually labelled distinct pins and the right has $l$. Permit every matching. At each site all unmarked positions may be permuted. Record which left pins land on which right pins.

This partial matching of pins is a complete invariant. If two full matchings give the same record, permute unmarked right positions so that the images of all left pins agree. The remaining difference is a permutation of the source fixing its pins. The reverse implication follows from preservation of each named pin.

With exactly $r$ coincidences, the number of classes and size of each class are

$$
N_r=\binom{k}{r}\binom{l}{r}r!,
\qquad
S_r=\frac{(n-k)!(n-l)!}{(n-k-l+r)!},
\qquad
\max(0,k+l-n)\le r\le\min(k,l).
$$

Choose the two subsets of coinciding pins and pair them. For a fixed record, inject the remaining $k-r$ left pins into the $n-l$ unmarked right positions, then biject the remaining $n-k$ positions arbitrarily. This gives the displayed size.

| Positions per side | Private pins per side | Full matchings | Equivalence classes |
|---|---|---|---|
| 2 | 1 | 2 | 2 |
| 7 | 1 | 5,040 | 2 of sizes 720 and 4,320 |
| 7 | 2 | 5,040 | 7 consisting of one of size 2,400, four of size 600 and two of size 120 |

The [independent diagnostic](../../../verification/paper1_two_regimes/reconciliation.mjs) computes orbits by traversing permutations of unmarked slots. It then checks the coincidence records in both directions, every class count and every size. There are 203 private cases for $1\le n\le7$ and all $0\le k,l\le n$, plus seven shared-mark controls. The 210 cases cover 363,752 matching instances. The general counting argument here is by hand. The enumeration checks finite instances, independently of the two-position Agda proof.

## 7. The remaining question for Wall 1

[Paper 2](../../../papers/paper_2_the_great_occlusion.tex#L87) raises the issue of when distinct horizons require nontrivial transport. [The preceding countermodel](Commitment.md) kept reciprocal influence and flat public transport. The present result identifies an additional use capable of requiring motion. One must preserve a choice of reversible identifications whose difference can be detected by a legitimate local record, and that choice must act by transport in the same family.

For [Paper 1](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L164), the next concrete test is to find a comparison already licensed on an unmarked interface and prove that adding a private mark preserves its permission. Try the alignment-only rule on the same derivation. If that rule satisfies every prior requirement, the second comparison is still optional. If an existing use excludes the rule, check whether the client asks for open dependent substitution or only an explicit table. The distinction determines what kind of debt can arise.

The proof assumes the two sites, available positions, a comparison service and the permitted observations. It derives neither the first cut from the founding acts nor the entire spine to $M_{10}$. It does not select a particular higher presentation of the comparison space.

## Reproduction

Run `./verification/paper1_two_regimes/verify.ps1` from the repository root. Use `node verification/paper1_two_regimes/reconciliation.mjs --json` for just the finite census. The [verification guide](../../../verification/paper1_two_regimes/README.md) lists prerequisites and the optional check against the archived source.
