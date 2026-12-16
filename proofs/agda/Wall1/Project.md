# Indexed projection and the missing second letter

[Paper 1, §§3al.1–3al.8](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=135) continues [function-valued motives](FunIndex.md). There are three distinct questions. Can an observer read a represented class? Can the observer act on every old term? Can a new operation implement the observation without equating old answers?

Throughout, $\simeq$ means beta, pair projections and $E(M,m,\star)\to m$, closed under all term constructors. The native checker uses a different comparison. Write $U$ for Unit and set

$$
d^A_r(y)=E(\lambda t.A\to U,\lambda a:A.\star,r)(y),\qquad
C^A_r(x,y)=E(\lambda t.A,x,d^A_r(y)).
$$

## Natural observations

[ProjectImage](ProjectImage.agda) defines an input by $A,r,t$ with witnesses $x,y$ and $t\simeq C^A_r(x,y)$. A comparison tests only $A,r,t$ up to conversion. At equivalent carriers and indices, the remaining test is exactly

$$
x\simeq x'\quad\land\quad(r\simeq\star\ \lor\ y\simeq y').
$$

All assignments of raw terms to names are allowed, including assignments that close the index. An observer respects the comparison and commutes with those assignments up to output equivalence. [ProjectImageObservers](ProjectImageObservers.agda) treats any such output type with an equivalence relation and an action of substitutions. Sampling at four generic names gives a representation theorem. Exactly the outputs $g$ satisfying

$$
g[A,\star,x,y]\sim g[A,\star,x,x]
$$

descend to observations. `required` and `extend` prove both directions, `roundtrip` and `unique-observer` give the two inverse laws up to the stated equivalences. The first coordinate passes. The second fails.

[ProjectImageTotal](ProjectImageTotal.agda) proves a second characterization. A total natural extension exists precisely when $g$ factors through the substitution replacing a third name $t$ by the generic code, with $A,r$ unchanged. Forgetting $r$ would force the first reader to be the identity, since every old $t$ represents itself at the point. Even with $r$, any total natural operation with old term outputs would be substitution into a three-name term. [Opacity](FunIndexOpacity.agda) excludes that term for the first reader. The raw quantifier is essential.

## Two ways to handle the second letter

- [ProjectImageRestriction](ProjectImageRestriction.agda) gives the exact pairwise condition. With fixed $A,r,x$, a comparison after $\sigma$ reflects equality of two second letters precisely if $\sigma r\simeq\star$ implies $\sigma y\simeq\sigma y'$. Require this for each allowed pair and assignment. At a fixed raw index the unrestricted right coordinate descends exactly outside the point class.
- [ProjectImageEvidence](ProjectImageEvidence.agda) allows an independent record computed before packaging and carried by substitution. It reflects right-letter equality together with the packet exactly if it distinguishes the second letters at the point for every fixed $A,x$. Its output must admit a natural embedding of all raw term classes. Conversely any such embedding suffices. A record obtained by observing just the packet cannot meet this requirement.

For **static** records of the old [closed answer fragment](FunIndexClosed.agda), `Static.Record` and `Count.minimum` in ProjectImageRestriction show exactly $n+2$ records are needed with $n$ inputs and two named payloads. A save function can even depend on the derivation. Closing the fresh index alone makes every packet identical at fixed first letter. The lower bound concerns equality reflection. The attaining record is the originating name, whose later image is an actual decoder by `Answers.later`.

## A proposed extension of reference computation

[ProjectStep](ProjectStep.agda) reserves global 1 for $R$ and keeps global 0 for $E$. Old terms in the conservativity results omit global 1. All other opaque globals remain available. The only extra root rules are

$$
R_\star(u)\to u,\qquad R_r(C^A_r(x,y))\to x.
$$

The second rule requires literal copies of $r,A$ at all occurrences, with weakening under the motive binders. [ProjectSub](ProjectSub.agda) proves preservation by arbitrary simultaneous substitution and reflection of steps through split renamings. Reflection under arbitrary substitution would fail because substitution can create a literal match.

[ProjectPeak](ProjectPeak.agda) reconciles the read step with every competing step. A change to one index or carrier copy is pulled out of any weakening and replayed at the other positions. The overlap with reset uses the computation of the inner head, a beta step and the outer computation. [ProjectLocal](ProjectLocal.agda) proves local confluence of the entire raw reduction, including beta duplication, and confluence at strongly normalizing sources.

### Exact return criterion

Write $a\downarrow b$ for a common reduct in the extension. For old $r,u,x$,

$$
R_r(u)\downarrow x\quad\Longleftrightarrow\quad
(r\simeq\star\ \land\ u\simeq x)\ \lor\ (\exists A,y)\ u\simeq C^A_r(x,y).
$$

- [ProjectSync](ProjectSync.agda) tracks old reductions of the code. Before computation the three independently changing carrier copies still have a common descendant. If the inner head has already computed, the index reaches the point. Thus even a convertible input admits the indicated answer. All uses of $\simeq$ here treat $R$ as inert.
- [ProjectGraph](ProjectGraph.agda) proves necessity, uniqueness up to old conversion, substitution stability of this relation and confluence of every single call with old arguments. Two such calls join precisely when their arguments agree pairwise under $\simeq$ or they have a common old answer. For a free name $v$, `index-forced` and `index-enough` give $R_r(C^A_s(v,y))\downarrow v$ **iff** $r\simeq s$. The free name prevents a hidden second code in the first position.

### Which paths are conservative?

[ProjectOld](ProjectOld.agda) proves that every forward step from an old term is old and preserves freshness. [ProjectPaths](ProjectPaths.agda) shows that a source $t$ is confluent precisely when any two diagrams $a\downarrow t$ and $t\downarrow b$ splice to $a\downarrow b$. This is the exact uniform condition for that operation. An individual fork may need less.

A finite zigzag certified at its peaks therefore flattens to a single join. For old endpoints this yields exactly old conversion, in both directions. The resulting diagram survives arbitrary substitution, even if substituted peaks lose their certificates. In particular `conservative-after` only requires the substituted endpoints to be old. Two independent certificates extend this beyond old peaks.

1. [ProjectTrees](ProjectTrees.agda) admits arbitrary finite trees $T ::= \text{old term}\mid R_T(T)$, including nonterminating old leaves. Split each branch just before its first root contraction. Join child reductions by induction. An exposed read has an old code, hence also an old index. An exposed reset remains at the point and every branch continues into a reduct of its right child. These two cases let the remaining paths join. This grammar is closed under reduction and old substitutions.
2. [ProjectTyped](ProjectTyped.agda) checks simple shapes on the annotated syntax, including applications, binders, pairs, projections, saturated $E$ and $R$ and expressions nested underneath them. Unit, atomic data and types use a common ground shape. Shape certificates survive reduction and shape-respecting assignments. [ProjectTypedStrong](ProjectTypedStrong.agda) simulates each step by one or more steps of a larger reduction that can always project $E$ to its method and $R$ to its payload. Reading costs two. This larger reduction is used only to prove termination. [ProjectTypedReducible](ProjectTypedReducible.agda) and [ProjectTypedConstructors](ProjectTypedConstructors.agda) establish reducibility for ground, arrows and products. The fundamental lemma and local confluence then apply to every certified source.

`ProjectTrees.Answers` admits leaves with old prefix derivations and nodes with a Unit index child that preserve the right child's type. Every Unit answer reaches the point. Every payload reaches the originating name of the rightmost leaf. Equality is exactly equality of these names, all $n+2$ names occur, and reduction to the chosen name survives every later assignment.

## Two counterexamples with different consequences

[ProjectKlop](ProjectKlop.agda) adapts the nonlinear example in [Barendregt and Klop, *Applications of Infinitary Lambda Calculus*, §5, Definition 5.1 and Proposition 5.2](https://cs.ru.nl/~henk/2009BarKlop.pdf#page=24). Let $e=U$, distinct from $\star$. With Unit annotations, use

$$
D(p,q)=R_p(C^U_q(e,\star)),\quad L(x)=\lambda b.D(x,b\,b),\quad
F(x)=L(x)L(x),\quad T=\lambda a.F(a\,a),\quad X=T\,T.
$$

From $F(X)$ one branch reaches $e$ in three steps. Another reaches $F(e)$ in eight. Every reduct there is a finite tower of $D(e,-)$ around $F(e)$ with exactly one step available. None equals $e$. This disproves raw confluence even on closed terms. It leaves conservativity for **unrestricted raw zigzags** open. The second endpoint contains $R$.

`ProjectTrees.Expansion` gives an independent obstruction to a proposed typing argument. With $\delta=\lambda b:U.b\,b$, the expression $(\lambda a:U.\star)(\delta\,\delta)$ reduces to the point and also steps to itself. The `term` rule of [FunIndexClosedSyntax](FunIndexClosedSyntax.agda) admits it at Unit by conversion. It has no shape certificate. The example concerns the syntactic upper bound. Native typing is separate. A useful next target is to select certified representatives of old conversion classes and show that their comparisons survive substitution into mixed contexts.

## Reproduction

The [default runner](../../../verification/paper1_two_regimes/verify.ps1) checks all 19 modules with `--safe --without-K`. The [independent finite checks](../../../verification/paper1_two_regimes/project.mjs) inspect 28 initial calls, 8,865 states, 41,219 edges, 647 old states, 102 asymmetric steps, 294 substitution tests and two weakened rules. They check 24 unfoldings of the counterexample. The infinite family is proved by induction in Agda.

The [native probe](../../../verification/paper1_two_regimes/companion/project.md) checks declarations and typed assignments, both index orders and twelve separately witnessed transport edges. The final comparison $R_\star(v)=v$ still fails under stock conversion. No projection law was installed. Composition of the native transports, general dependent use and universal CL5 remain open.

[Representatives inside dependent programs](Represent.md) establishes substitution and comparison in a mixed fragment, including a larger class closed under old conversion.
