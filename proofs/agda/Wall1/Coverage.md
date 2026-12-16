# When does a panel of substitutions detect a hidden operation?

[Paper 1, 3ai.1–3ai.7](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=113) · [Public reconstruction](Reflection.md) · [Native experiments](../../../verification/paper1_two_regimes/companion/coverage.md)

**For finitely many binary value selectors, a finite panel reflects public presentation exactly when one row retains both inputs of every selector at once.** This changes for a family that can be partially applied in the motive of $E$. Even a substitution that acts as the identity on every fully supplied public use can hide that difference.

## What the test asks

Let $\mathsf{Pub}(t)$ mean that $t$ is stock-convertible to a complete public expression at the declared arities. Stock conversion uses function beta and pair projections. It leaves $E$ opaque. Checking the original term at the generic type is a separate hypothesis. Given a collection of simultaneous substitutions, ask whether

$$
    \left(\forall i,\ \mathsf{Pub}(t[\theta_i])\right)
          \Longrightarrow \mathsf{Pub}(t)
$$

holds for **every** such checked term. A row $\theta_i$ keeps each selected binary name neutral or replaces it by two lambdas with a complete public body. All other names stay fixed. Within a row the same implementation acts at every occurrence. Names inside a replacement refer to the target context. Retention is literal occurrence of a formal input in the public normal body, including under a binder. The tests of shape permit arbitrary domain annotations. A claim about a typed assignment additionally requires those annotations and its body to check.

| Situation | Exact result | Entry point |
|---|---|---|
| $k$ selectors $S_j:[A,A]A$ for $A=P(\star)$, finite panel in the stated context | One row retains all $2k$ positions | [CoverJoint](CoverJoint.agda), `Data n.Finite` |
| One selector with $P,v,w$ as its only resources | Even all checked public implementations miss a common hidden term | [CoverPrefixPanel](CoverPrefixPanel.agda), `All.fails` |
| One selector with an additional independent readout $d:[A]U$ | A single checked test retaining both inputs suffices | [CoverSelector](CoverSelector.agda), `WithReadout.sufficient` |
| A binary family $F:[U,U]\mathcal U_0$ in the displayed family context, finite panel of typed tests | A row keeps $F$ neutral | [CoverFamilyPanel](CoverFamilyPanel.agda), `Panel.sufficient` and `Finite.necessary` |
| Unit trees, arbitrary panel | First missed height equals the shortest list of positions retained together by no row, when such a minimum exists | [CoverTree](CoverTree.agda), `Unit.Panel` |

The selector theorem concerns **existence** of a public presentation. Testing $S:=\lambda x.\lambda y.D(x,y)$ can merge the different public programs $S(v,w)$ and $D(v,w)$. Both arguments survive. Equality of the delivered programs alone cannot recover the source.

## Pulling back a public result

1. [CoverBody](CoverBody.agda) records paths to either formal input. A complete template using both inputs must be an application. If filling its holes with $a,b$ produces public syntax at any arity, that arity is zero and both $a,b$ are complete public expressions. The proof follows the two paths, undoing weakening under motives. Duplication is allowed.
2. [CoverDevelopment](CoverDevelopment.agda) gives a bounded way to synchronize reductions. If the instance reaches a normal form in $n$ parallel steps, $n$ complete developments reach that form. The proof uses the triangle and diamond laws of [stock reduction](SpecializeDiamond.agda). A development of a public template filled at complete positions develops the inserted arguments uniformly.
3. [CoverRelation](CoverRelation.agda) tracks a replaced name before either argument, after one and after both. It proves stability under renaming and cuts. [CoverSimulation](CoverSimulation.agda) proves that a complete development on each side preserves this relation. The two extra beta contractions occur at the first two stages. The last has an application at its root. The proof starts from the given computation and needs no assumption of normalization of all open terms.
4. [CoverInverse](CoverInverse.agda) reads the open reduct using the public grammar plus one additional form. A marked $F$ may occur as $E(F\,a)$ with two inputs still due. Only the stage after one argument can supply the single lambda required at this position. [CoverImage](CoverImage.agda) proves the converse for marked replacements exposing a public body with second domain $U$ up to conversion. This characterizes the preimage even for raw syntax.
5. [CoverGuard](CoverGuard.agda) removes that extra form by typing. `Blocked` excludes a marked head becoming a Unit family after renaming and one argument. `data-slot` and `point-data` give sufficient type tests, including any two argument types with constant result $P(\star)$. [CoverForward](CoverForward.agda) shows that a complete public term stays presentable under all the stated tests, even ones that erase. [CoverConversion](CoverConversion.agda) transfers the verdict along pointwise stock conversion of the implementations.
6. [CoverAssignment](CoverAssignment.agda) lifts safe tests across arbitrary dependent parameter lists. Each entry may use a different test. `Test.necessary` sends an existing generic presentation to its tests. `Test.Recover` obtains the original typed public substitution, its pointwise uniqueness and directed replay of both the term and its type. This reuses [the earlier reconstruction theorem](ReflectCollapse.agda). A successful observation and the checked generic implementation are both inputs.

## Why separate tests lose a branch

In the selector context keep $P,v,w,z,b$ independent, with $v,w:P(\star)$, $z:U$ and $b:P(z)$. Let

$$
 H=E(\lambda t.P(t)\to P(\star),\mathrm{id},z)(b), \qquad
 W_i(X)=S_i(v,S_i(X,w)).
$$

Starting with $X=v$ and $X=H$, wrap each program by the same $W_i$ for every selector. The second program contains an application outside the grammar. Missing the second input discards the inner call. Missing the first input discards $X$ inside that call. After either loss both sides agree, and every remaining wrapper preserves the agreement.

[CoverErase](CoverErase.agda) proves this for arbitrary erasing public templates and decides the two occurrence questions constructively. Both programs use the same number of calls because an operation ignoring one argument can still transform the other. [CoverSelector](CoverSelector.agda) supplies the positive direction and the single readout test. [CoverJoint](CoverJoint.agda) checks both programs for any finite number of selectors, includes neutral choices and proves necessity and sufficiency even at zero selectors or zero rows. Its failure witness also applies to any indexed family given a missing position for each row.

## How much of the test can be supplied?

[CoverPrefix](CoverPrefix.agda) proves a stronger count in the literal context $P,v,w,x,y$. The last four names have type $P(\star)$. A complete stock-typed public body at $P(\star)$ contains exactly one occurrence among them, counting the whole expression. At a universe or Unit it contains none. The proof extends under arbitrary fresh Unit binders. In a use of $E$ only its method can contain a payload. The motive and index contribute zero.

[CoverPrefixPanel](CoverPrefixPanel.agda) turns this count into an omitted input for each checked public replacement and proves the simultaneous failure over the entire class. With a separate readout $d:[P(\star)]U$, its `Readout.assignment` checks the substitution with body $E(\lambda t.P(\star),x,d[y])$. Both variables occur. A public implementation of $d$ over the original resources would have no payload occurrence. The example shows what one independent operation can supply. It does not force that operation or establish a unique extension.

## The family counterexample

[CoverMotive](CoverMotive.agda) uses $F:[U,U]\mathcal U_0$, $u,z:U$, $b:F(u,\star)$. Both $E(F\,u,b,z)$ and $E(\lambda t.F(u,t),b,z)$ check at $F(u,z)$. Only the latter has a public stock representative. The assignment $F:=\lambda x.\lambda y.F(x,y)$ has both a typed backend implementation and a public map. It fixes every fully supplied public expression, but makes the two answers equal. In this exact context every typed two-lambda public replacement for $F$ makes the direct answer presentable, including erasing replacements. [CoverFamilyPanel](CoverFamilyPanel.agda) shows that the same pair witnesses the failure of every all-changing panel and constructs a neutral test from any reflecting finite panel.

## Minimum depth and the infinite case

[CoverDepth](CoverDepth.agda) treats a hidden leaf as height zero. For arbitrary selector and row types, `Panel.extract` turns a missed tree of height at most $d$ into an uncovered list of at most $d$ selector positions. `Panel.construct` turns the list into a tree with a single hidden leaf. An eliminator retaining both children costs height but adds no position. The sharp worst-case minimum is $2k$ for $k$ selectors. Omit one different position per row. Every shorter path survives in some row.

[CoverTree](CoverTree.agda) realizes this grammar using checked Unit terms, $H=E(\lambda t.U\to U,\mathrm{id},z)(b)$, the constant-motive Unit operation and arbitrary public binary templates. A row gives a public stock representative exactly when no path to a hidden leaf survives. [CoverTreeRows](CoverTreeRows.agda) realizes every decidable pattern of retention with typed assignments using $v$, the two projections or an independent binary operation. `Sharp.tight` gives the checked $2k$ example. `Cutoffs` uses selectors numbered by natural numbers. Row $i$ preserves both inputs exactly for $j<i$. Every finite tree with a hidden leaf is detected by some row, although no row is complete. These cost results concern the displayed grammar and its embedding.

## Reproduction and scope

The [default runner](../../../verification/paper1_two_regimes/verify.ps1) includes all 20 new safe modules and the independent [finite control](../../../verification/paper1_two_regimes/coverage.mjs). It compares 147 bodies with 885 inputs, also beneath a motive and in a later type. The 76 bodies retaining both inputs yield no extra successes. With two selectors, 32,768 of 65,536 panels reflect. Of the failures, 25,088 retain both inputs of each selector somewhere in the panel. Counts of failures by first missed height $0,1,2,3,4$ are $1$, $941$, $14{,}386$, $15{,}392$ and $2{,}048$ respectively.

The [native replay](../../../verification/paper1_two_regimes/companion/coverage.md) supplies the pinned checkout, launcher and hashes. It checks the direct versus wrapped motives at the archived Unit call and at a binary family, as well as six data replacements. The normalized term parser, public grant check, predicate transfers and receipt comparisons are distinct tests. Neither the general reference-calculus proof nor these runs establish a complete correspondence with the native verifier.

The pinned comparison scope in `docs/open_s0/consumer_scope/laws/CS-U.md`, lines 3–14 and 20–29, requires uniform transport over predicates of registered comparisons. The base Unit contract registers its generated computation. See also `experiments/pen-unit-audit/src/proof.rs`, lines 117–132 and 154–182, and `experiments/pen-contextual-rules/src/syntax.rs`, lines 202–213, 240–253 and 361–377. The scope supplies no general eta comparison or demand for a covering selector test. [Transport and readout](Readout.md) determines which distinctions survive when a client reuses an existing receipt.
