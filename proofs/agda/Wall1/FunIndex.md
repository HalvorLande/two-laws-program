# Function-valued motives and the free Unit index

[Paper 1, technical postscript 3ak.1–8](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=127) follows [Transport and readout](Readout.md). Keep $P:[U]\mathcal U_0$, $v,w:A$ and $n$ independent payload inputs at $A=P(\star)$. In the old prefix there is no free term variable of type $U$.

**A free Unit index changes what an external comparison can recover.** Over the old names, the small calculus with dependent functions and pairs has exactly $n+2$ payload answers and $n+4$ behaviours of fully supplied binary selectors under constructor comparison. Allowing one free Unit index before defining a selector lets one expression retain an arbitrary finite word. Even the first coordinate of the new selector cannot be decoded into the corresponding free name by a single term of the calculus.

## One construction and two comparisons

For $r:U$ define

$$
k=\lambda a:A.\star,\quad F_r=E(\lambda t.A\to U,k,r),\quad
d_r(y)=F_r(y),\quad C_r(x,y)=E(\lambda t.A,x,d_r(y)).
$$

The [stock comparison](SpecializeDiamond.agda) computes ordinary beta and pair projections. The [stronger reference comparison](TransportJoin.agda) also contracts $E(M,m,\star)$ to $m$ under arbitrary syntax. Both are confluent. A registered native proof is a separate judgment.

| Index | Stock conversion | With constructor computation |
|---|---|---|
| Point | Both inputs recoverable | First projection |
| Any tree of Unit eliminators on the constant Unit motive with only point leaves | Both recoverable | First projection |
| A free $z:U$, or such a tree containing $z$ | Both recoverable | Both recoverable |

[FunIndexBackend](FunIndexBackend.agda) checks the actual backend terms in `Strict` and proves the classification on arbitrary raw terms. For the stronger relation, at fixed $A$ and $r$,

$$
C_r(x,y)\simeq C_r(x',y')\quad\Longleftrightarrow\quad
x\simeq x'\ \land\ (r\simeq\star\ \lor\ y\simeq y').
$$

The corresponding readout criterion drops the first conjunct. The comparison of two readouts recovers their indices even if they differ. In stock conversion the point alternative disappears. `view-d` and `view-C` trace all possible reductions of these expressions. The proof needs no global normalization assumption. [FunIndexBackendTrees](FunIndexBackendTrees.agda) shows that every index tree with a hole reflects the equality of any two terms substituted for that hole. [FunIndexBackendFour](FunIndexBackendFour.agda) proves that neither $d$ nor $C$ has a stock presentation with the original four grants. With constructor computation a four-grant presentation of $d$ exists exactly at an index convertible to the point. The corresponding criterion for $C$ also requires a four-grant presentation of $x$.

## No alternative implementation over the old names

[FunIndexClosedSyntax](FunIndexClosedSyntax.agda) specifies the small dependent calculus on the existing backend terms. It includes arbitrary nesting of dependent products and sums, application, pairs, both projections, Unit elimination, simultaneous substitution and conversion at terms and types. The upper bound even permits changing the type of evidence along any two Unit indices in an arbitrary predicate. A replacement for $P$ must form a small type at a generic Unit argument. This calculus does not have a universe as an object type. It is distinct from the stock backend typing judgment.

1. [FunIndexClosedHead](FunIndexClosedHead.agda) separates the possible type heads and recovers components of convertible dependent types using confluence.
2. [FunIndexClosedRelation](FunIndexClosedRelation.agda) interprets Unit by conversion to the point and a fibre by conversion to an available name. A function must send each admitted argument to the interpretation of its instantiated codomain. This interpretation can depend on both the argument and its membership proof. Pairs retain both witnesses. Interpretations of convertible types give pointwise equivalent predicates.
3. [FunIndexClosedSound](FunIndexClosedSound.agda) proves the fundamental lemma in substitution environments. A use computes because the interpreted index reaches the point. A cut composes environments.
4. [FunIndexClosed](FunIndexClosed.agda) specializes to the identity environment. `Answers.point-steps` and `Answers.steps` give finite reductions. Uniqueness and attainment give the exact count and `Count.minimum` the record lower bound, including recorders that inspect the derivation.
5. [FunIndexClosedCalls](FunIndexClosedCalls.agda) tests a function with fresh labels. Every definable $A\to U$ returns the point on every later operand. Every definable $A\to A\to A$ selects one of the old labels or one of its two arguments. The generic result fixes that choice for all subsequent substitutions and operands, even raw ones. `Tests` proves exactness on saturated calls and realizes every choice. No function eta rule is used. `concealed` shows that $g(v,g(a,w))\simeq g(v,g(b,w))$ for every such later function $g$.
6. [FunIndexClosedExamples](FunIndexClosedExamples.agda) derives the actual selector on a tower of composite indices and verifies examples involving $\Sigma a:U.P(a)$ and a dependent second projection.

## Reflection with Functions

Write `Presented i α t` for reduction to complete public syntax in theory `i` with contextual arities `α`. An expression of this syntax can be given an independent typing test. Shape alone grants no authority.

- [FunIndexPublic](FunIndexPublic.agda) adds $\Pi$, lambda and object application to the four-grant syntax, retaining literal Unit motive wrappers and the declared contextual arities. Closure under reduction also characterizes presentation by a common reduct. [FunIndexBackendSyntax](FunIndexBackendSyntax.agda) proves both directions of the compiler characterization and connects scoped expressions to the earlier syntax under a frame.
- [FunIndexGuard](FunIndexGuard.agda) maintains the condition that the inserted index cannot fire a constructor step after discharging local binders while fixing the permanent names. Under stock conversion the condition is automatic. [FunIndexRelation](FunIndexRelation.agda) relates the original program and its instance, with special cases before, between and after the two applications of $S$. The relation is stable under renaming and substitution.
- [FunIndexPull](FunIndexPull.agda) pulls a step back through weakening. [FunIndexSimulation](FunIndexSimulation.agda) matches any finite reduction on the instance by a finite reduction of the original. The two inserted beta steps and reductions confined to the new index can take zero source steps. The proof follows a given successful path and needs no normalization of arbitrary raw terms.
- [FunIndexReflection](FunIndexReflection.agda) reads the resulting relation backwards. In particular a lambda annotated by $P(\star)$ cannot create a missing wrapper annotated by Unit. For an ordinary function name $S$ of contextual arity zero, `Row.reflect` recovers the public presentation from the test assigning $\lambda x.\lambda y.C_r(x,y)$ to $S$. `Row.forward` needs a public index.
- [FunIndexPanel](FunIndexPanel.agda) checks the substitution at the original selector type and instantiates the single-test theorems. [FunIndexArity](FunIndexArity.agda) handles the original contextual $S:[A,A]A$. `CanSaturate` means that some reduct has at least two arguments at every occurrence of $S$. Confluence lets the saturation and presentation checks use different reducts. Bare $S$ is the smallest counterexample to omitting saturation.
- [FunIndexTrees](FunIndexTrees.agda) proves the exact criterion. With a public index satisfying the guard, the original contextual presentation is equivalent to `CanSaturate` together with presentation of the test result. For finite panels of ordinary trees on $\star,z$, some tree must contain $z$ and this suffices. The statement concerns the stronger conversion and applies to the reified function, or to the contextual selector restricted to terms admitting saturation. `Finite` and `Contextual` give the two proofs. If all indices reach the point, $S(v,H)$ with $H=\mathrm{fst}(E(\lambda t.\Sigma a:A.A,(v,w),z))$ is a checked saturated counterexample. Its hidden pair is outside the five public grants.

## A representation without an internal projection

[FunIndexBackendWords](FunIndexBackendWords.agda) gives the typed encodings

$$
W([])=z,\quad W(y::s)=d_{W(s)}(y),\qquad B(x,s)=E(\lambda t.A,x,W(s)).
$$

For free $z$ the conversion class of $W$ determines the length and each letter class. The class of $B$ also determines $x$. [FunIndexBackendTests](FunIndexBackendTests.agda) realizes injections of every finite binary word, including the empty word, into both result types. Closing the index to any ordinary closed tree identifies all the Unit words, and all the payload words at fixed head. [FunIndexBackendClients](FunIndexBackendClients.agda) transports such collisions through arbitrary later clients. This rules out a decoder for the second coordinate on $v,w$.

[FunIndexOpacity](FunIndexOpacity.agda) proves a stronger result where that closing argument is inconclusive. Suppose $D[C_r(x,y)]$ reduces to a name $a$ and the index satisfies the guard. Then $D[t]$ reduces to $a$ for every $t$. This is a raw statement even for a hole copied under binders. Weaken under a fresh selector, pull the successful reduction back to $D[S(x,y)]$, and then substitute the constant binary function returning $t$. `independent` and `two` exclude the first as well as the second projection. This concerns a term returning a free name. An external comparison of entire expressions can still recover information.

## Reproduction and boundary

The [default runner](../../../verification/paper1_two_regimes/verify.ps1) checks these 24 safe modules and the [finite controls](../../../verification/paper1_two_regimes/fun-index.mjs). The controls cover 550 index trees through four forks, 356,400 comparisons, 515 words and 416 terms used to test public presentation. The [native replay](../../../verification/paper1_two_regimes/companion/fun-index.md) gives the pinned launcher, checksums and scope. Each of three comparison steps accepts fresh source evidence. The first evidence alone gives `Unknown` at the two later steps. No proof of native composition or of general agreement between native checking and the reference calculus follows.

[Indexed projection](Project.md) classifies natural observations on the image, proves the cost of retaining the second letter and examines the conservativity of adding a first reader.
