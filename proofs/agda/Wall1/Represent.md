# Representatives inside dependent programs

[Paper 1, §§3am.1–3am.8](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=143) continues [indexed projection](Project.md). The question is whether a client can replace a mixed computation by its old answer even when it duplicates the argument, works under a binder or changes the type of the result.

Write $\to_o$ for beta, pair projections and $E(M,m,\star)\to m$ everywhere, treating $R$ as inert. Its conversion is $\simeq$. Write $\to$ for the full relation with $R_\star(u)\to u$ and $R_r(C^A_r(x,y))\to x$. Write $t\downarrow u$ for a common full reduct. An **old term** omits global 1, reserved for $R$. An **old step** can occur in arbitrary mixed syntax.

## Representation and exact domain

[RepresentSyntax](RepresentSyntax.agda) defines `Erase t a`, written $t\triangleright a$. An ordinary constructor keeps its shape, with a certificate for each argument, including annotations and open bodies. A complete call is one binary node. After representing $r,u$ by $i,b$, any old $a$ satisfying the [single-call graph](ProjectGraph.agda) is permitted,

$$
(i\simeq\star\ \land\ b\simeq a)
\quad\lor\quad
(\exists B,y)\ b\simeq C^B_i(a,y).
$$

No reduction of the mixed parent is assumed in this definition. `old`, `identity` and `functional` give old outputs, coverage of old inputs and uniqueness up to old conversion.

| Module | Main result |
|---|---|
| [RepresentSub](RepresentSub.agda) | `plug` sends $t\triangleright a$ and pointwise $\sigma\triangleright\tau$ to $t[\sigma]\triangleright a[\tau]$. `lift` handles binders and `compose` handles two successive assignments. |
| [RepresentStep](RepresentStep.agda) | Every full reduct retains a certificate in the same old class. At a literal read, rebuild the code with one choice of carrier and index, then use uniqueness to reconcile the other choices. |
| [RepresentSound](RepresentSound.agda) | `realize` joins $t$ to $a$. Given certificates $t\triangleright a,u\triangleright b$, `agree` and `reflect` prove $t\downarrow u$ iff $a\simeq b$. `peak` gives confluence without a termination premise. |
| [RepresentDomain](RepresentDomain.agda) | `necessary` and `sufficient` identify the exact structural domain. Every complete reader must have some old reduct in its own local context. `witness` extracts the old graph condition by following the first root contraction. |

This is a hereditary condition in the grammar with binary $R$. A bare reader head or a partial application is excluded as a standalone expression. One successful run of the entire program is insufficient. A call discarded by beta can fail the condition, and the [closed divergent peak](ProjectKlop.agda) reaches an old type on only one of its two branches.

## What counts as an observation?

[RepresentClients](RepresentClients.agda) proves a replacement theorem for two substitutions with structurally certified, pairwise joining images. For any raw client, certification of either instance implies certification of the other, and their outputs join. The template itself need not have a certificate. For example $R_z(X)$ with free $z,X$ can receive the code for the first time on substituting for $X$. A variable client gives necessity when the inputs themselves are available for inspection.

[RepresentProbe](RepresentProbe.agda) eliminates the need to inspect output values. Use the expression

$$
T_A(t,u)=\lambda f:A\to U.\ R_{f(t)}(C^U_{f(u)}(\star,\star)).
$$

For **arbitrary raw inputs** and old $A$ the following are equivalent.

1. $t$ and $u$ have a common full reduct.
2. The test reduces to $\lambda f:A\to U.\star$.
3. The test reaches any old expression.

The fresh bound head cannot become the point. Until a literal read the only changes in the body occur inside the arguments. Matching strips to a common reduct of their weakenings, then substitution drops the weakening. Conversely reduce both holes to the same term and read. `natural` shows that external substitution leaves the test in this form. With a structurally certified annotation the test is structurally certified exactly when both arguments are certified and join.

[RepresentObservation](RepresentObservation.agda) establishes a precise contextual criterion. Let $\sigma,\tau$ have structurally certified entries. Allow clients to mention fixed parameters from the target as well as the input slots. Then the following are equivalent.

- Every pair of corresponding entries joins.
- For every client certified on $\sigma$, the instance on $\tau$ has at least one old reduct.

For necessity, test one slot against an old representative of its $\sigma$ image. It can be written with just fixed parameters. Success on $\tau$ suffices. The test observes only a positive event, with no time bound or general negative verdict. `program`, `form` and `assignment` transport dependent judgments across equal inputs.

## Old conversion in arbitrary mixed syntax

The previous conversion rule for terms admits even erased loops. The next result explains how to handle these. It applies to **all** sources, including nonconfluent terms.

$$
t\to_o^*a,\quad t\to^*u
\quad\Longrightarrow\quad
\exists v.\ a\to^*v\ \land\ u\to_o^*v .
$$

[RepresentStock](RepresentStock.agda) and [RepresentUnit](RepresentUnit.agda) prove monotonicity of two deterministic simultaneous developments across every full step. The first contracts the beta and pair sites, the second the Unit sites. Each dominates one old step of its own family. At repeated slots use the same development, commuting with weakening. A Unit step destroying the literal code can only do so at the point, where reset, beta and outer computation suffice.

[RepresentStrip](RepresentStrip.agda) chooses the family of the first old step and develops the entire opposing path uniformly. The final side is still old, so the diagram iterates. Even on arbitrary mixed inputs, old conversion preserves joinability, confluence at a source and the possibility of reaching an old answer in a specified old class. This theorem treats $R$ as inert on the old side.

[RepresentClosure](RepresentClosure.agda) defines the larger domain by $t\simeq s$ and $s\triangleright a$. `prepare` replaces the conversion by forward old steps to some certified presentation, up to the answer class. The domain retains exact comparison, confluence, substitution and preservation along full reductions. It admits arbitrary old term expansions in the dependent judgment. The test of every reader in isolation characterizes the structural domain only.

[RepresentBoundary](RepresentBoundary.agda) separates the claims.

- $R_z(\star)$ is confluent but cannot return an old answer for free $z$. Closing $z$ to the point repairs it.
- A beta step discarding the nonconfluent peak of 3al.7 gives a certified term. The uncontracted program belongs to the larger domain alone. Every branch can still reach the point.
- Testing the peak against either branch succeeds. Testing the two branches against each other fails. Joinability therefore fails transitivity on general raw inputs.
- Applying the fresh-function test to a constant returning $\star$ makes every comparison succeed. The positive observation uses reduction **under** the binder.

## Dependent substitution and sharp counts

[RepresentDependentMaps](RepresentDependentMaps.agda) establishes congruence, composition, weakening, lift and transport across a change of binder domain in the earlier [small-object upper bound](FunIndexClosedSyntax.agda). The generic Unit index in the family check is kept separate from newly inserted binders.

[RepresentDependent](RepresentDependent.agda) checks the old representatives of a term and its dependent type, and the old assignment representing a mixed map. `cut` transports both at once. `body` and `codomain` justify changing the chosen binder witness. `assign` checks old generators of a covered lookup together with the family test. Rules include dependent functions and pairs, eliminators, reset and literal read. A derivation by representatives alone does not validate every subterm erased by projection.

[RepresentDependentAnswers](RepresentDependentAnswers.agda) recovers one Unit answer, $n+2$ payload classes and $n+4$ fully applied binary behaviours over the earlier prefix with $n$ inputs and two named payloads. Two fresh argument names suffice for the binary test. The chosen name gives an actual reduction, hence a reduction to its image after **arbitrary** later substitution. Only the finite path is asserted for an uncertified later instance. Recording the choice realizes the lower bound even against proof-sensitive recorders. [RepresentClasses](RepresentClasses.agda) transports the same payload and selector classification through the larger old-conversion closure. The original witnesses remain available by inclusion.

## Reproduce and extend

The [default runner](../../../verification/paper1_two_regimes/verify.ps1) checks all 17 modules with `--safe --without-K` and runs [represent.mjs](../../../verification/paper1_two_regimes/represent.mjs). The finite experiment compares two searches, one over old presentations and one over mixed reduction graphs. It covered 115 positive comparisons including 10 without normal forms, 7,356 states, 32,812 edges and seven negative controls. Three failures of the structural condition still reached old expressions. Separately, 61 of 289 probes succeeded, including 45 involving mixed inputs. All 289 succeeded with the constant supplied. The asymmetric diagram held in 4,730 finite forks.

The [native replay](../../../verification/paper1_two_regimes/companion/represent.md) checked six cuts and eighteen lifted comparisons. Stock judgments agreed in 12 of 48 client comparisons. The constant returning the intended answer restored all 48, but depended on that answer. No projection equation was installed.

The next case is $\lambda z:U.R_z(v)$. Its open body has no old result, while every argument reducing to $\star$ makes the application return $v$. A theorem about calls in specified environments would reach beyond structural representatives. Intrinsic typing, unrestricted raw equational conservativity, native correspondence and universal CL5 remain open.
