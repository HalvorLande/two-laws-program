# Does local sealing force an open box?

**No.** A checker can read only the present public interface, preserve every previous commitment, and still compare two composites whose values are both prescribed. A face can be new to the checker and already determined by public equations.

The distinction matters for [selection depth](README.md). A demand for one more comparison does not say whether that comparison is free to vary.

## 1. Which premises are available?

| Premise | What it requires | What remains possible |
|---|---|---|
| [Local satisfiability](../../../papers/foundations_reality.tex#L275) | New compatibility burdens can be discharged locally. | A finite test involving three visible exports. |
| [Localizability](../../../papers/foundations_reality.tex#L333) | Rank by the realized present, the candidate and its immediate admissible field. | Joint dependence on several features of that field. |
| [Opaque sealing](../../../papers/1_coherence_depth_LMCS.tex#L742) | Future layers may use public fields while their derivations stay hidden. | Comparing two terms built entirely from those fields. |
| [Cumulative commitment](../../../papers/foundations_reality.tex#L365) | Retain the past through the update. | Rejecting an incompatible new proposal before commitment. |

Paper 0 [explicitly allows](../../../papers/foundations_reality.tex#L119) global constitutive constraints and [places selective locality inside an already specified constitutive regime](../../../papers/foundations_reality.tex#L361). We grant the stronger requirement that no past be disqualified by requiring the next step. We also import opacity from LMCS. Neither strengthening produces a free face.

In [Third.agda](Third.agda#L173), let $p=abc$ be the composite of three public permutations. A new $f$ must satisfy $fp=pf$. The identity passes for every past. The local rule chooses $a$ if legal and the identity otherwise. It never consults a private proof or a future step. Forgetting the chosen extension recovers the old history exactly. Consequently, if an old-history predicate holds for every extendible past, it holds for every past (`Prefix.conservative`). The rule can be iterated. Simultaneous relabeling conjugates both sides and preserves the test and the decision.

This example checks the product. If the same $f$ must already commute with each individual factor, the product equation follows by composition (`from-individual`). It would then be a closed but redundant check. The next example addresses this objection by verifying every pair comparison first.

## 2. One cube, two contracts

[ClosedCube](Third.agda#L253) works with the four arrows $V=\mathbb F_2^2$, composed by bitwise addition. Think of the groupoid with one object and arrow group $V$. Three independently supplied public actions $T_1,T_2,T_3$ each either leave the two coordinates alone or interchange them. Equal values at two sites need not identify the sites.

A proposed layer supplies pair comparisons $v_{ij}:T_iT_j\Rightarrow T_jT_i$ and promises that reversing the order of the three actions gives the same result along both routes. Each $v_{ij}$ is an arrow in $V$. The actions commute and $V$ is abelian. Thus **every pair comparison is natural**, as checked by `natural`.

With the outermost action written first, reversing the three actions gives the following composite arrows. An outer action transforms the comparison it encloses.

| Route | Result |
|---|---|
| $123\to213\to231\to321$ | $v_{12}+T_2v_{13}+v_{23}$ |
| $123\to132\to312\to321$ | $T_1v_{23}+v_{13}+T_3v_{12}$ |

Set all three proposed comparisons to $e=(1,0)$. The results agree exactly when an even number of the old actions swap coordinates. Every pair of old actions can be completed to a passing triple by setting the remaining action appropriately. One swap fails. Thus no conjunction of pair predicates on these same exports and fixed proposal can express the condition (`no-pairs`). Choosing all comparisons zero always works (`zero-works`), so no old history needs correction. The vector $e$ is a test input. The law need not prefer a coordinate.

The difference between asking for an open face and imposing a closed boundary can now be computed on **the same data**. Let only $T_1$ swap. Write $L$ for the first route and $R$ for the first two terms of the second route.

| Contract | Last face | Outcome |
|---|---|---|
| Open | Find $u$ with $L=R+u$. | The unique solution is $u=R+L=(0,1)$. |
| Closed | Reuse $u=T_3v_{12}$. | The prescribed value is $(1,0)$. The check fails. |

[The face calculation](Third.agda#L364) verifies existence, uniqueness and the two values. Replacing the last face would break the promise that both routes use the same exported comparisons. The checker can reject this proposal immediately without altering a single old field.

Agda checks the finite component equations. Their interpretation as a groupoid diagram is the mathematical construction above. Requiring route independence is a possible interface contract outside the fixed LMCS grammar. This example establishes no translation of that contract into a structural horn of the fixed calculus.

## 3. Even preserving every proposal is insufficient

Strengthen the requirement again. Suppose *every* lower proposal $f$ must extend over every history. Replace equality of the prescribed endomaps $fp,pf$ by a public isomorphism between them. Its type is

$$
C(p,f)=\sum_{h\in S_3} h(fp)=(pf)h.
$$

The uniform choice $h=f^{-1}$ works because both sides reduce to $p$. Thus forgetting $h$ has a section over all $(p,f)$. Yet when $p=f=1$, every permutation works. Identity and $(12)$ give different public answers on input $1$. [Comparison.lift and no-contraction](Third.agda#L213) check both facts. Fixing $h=1$ recovers the original three-site test.

This conclusion concerns the exact space when the comparison is retained. Always choosing one canonical witness, or hiding which witness was used, changes the observable interface. A computable witness alone cannot establish equivalence of exact realization spaces.

## 4. What would suffice?

For a fixed candidate and old history let $r:\mathrm{Real}_k\to\mathrm{Real}_2$ forget higher evidence. Distinguish three questions.

1. Does every old history have **some** continuation? This permits rejecting a proposed extension.
2. Does every binary realization have **some** completion? This permits multiple distinguishable completions.
3. Does every binary realization have a **contractible space** of completions? This is exactly the condition for $r$ to be an equivalence.

One way to prove the third condition is to construct a completion for each lower datum and uniformly connect it to every competing completion by a path **over that same datum**. No such path can exist between the two distinguishable witnesses above. [The LMCS grammar](../../../papers/1_coherence_depth_LMCS.tex#L556) generates higher structural obligations by its horn rule. [Its open-box proof](../../../papers/1_coherence_depth_LMCS.tex#L1610) uses the freedom to supply a face together with the filler. A transfer to another calculus also needs the required stability and computational replacement results.

The **semantic** condition is contractibility. Open boxes are one way to secure it. Even a prescribed equation can be derivable with a unique proof. Conversely, a single successful fill says nothing about all the other fills. Exact depth two additionally requires a genuine obstruction at depth one. The outstanding foundational question is what would entitle a seal to *supply* the missing face whenever existing public behavior might already *prescribe* it.
