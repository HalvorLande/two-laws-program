# Does the downstream call require a section as a value?

**The checked open call needs a reusable answer. Its exact result can be supplied by substitution into one open body.** The selected verifier separately binds a specific section. A public evaluator which inserts a lambda around the motive checks at the right type, yet can fail exact comparison. The distinction survives arbitrary uses of the restricted syntax. Even the stronger demand for full dependent products over Unit leaves a model without general functions.

[Paper 1, Technical Postscript 3aa.1–3aa.6](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=55) · [Native comparisons](../../../verification/paper1_two_regimes/companion/consumer.md) · [Source and dependency audit](../../../verification/paper1_two_regimes/companion/consumer-audit.md) · [Previous result](PositiveUse.md)

## 1. One receiver and two substitutions

Let $U$ be Unit, $\Gamma=(P:U\to\mathcal U_0,m:P(\star))$, $S=\prod_{u:U}P(u)$, and $s=E\,P\,m$ the selected filler. The five nodes of the connected Use derivation end in $\Gamma$. The search also poses a body goal over a fresh variable. The selected proof stops at $s$. The registered Compute premise refers to that same Use under the identity map. Its equation is $s(\star)=m$.

The Unit audit UPA-1 verifies an open judgment after publication. The separate contextual experiment CRP-1 verifies an open judgment in the process of certifying a module. For the comparison take $\Delta=\Gamma,x:U,d:P(x),y:U$. The maps from $\Delta$ to $\Gamma,u:U$ agree on $\Gamma$ and choose $x$ or $y$ for $u$. The extra $d$ is present for every competitor. Write $\eta f=\lambda u:U.f(u)$.

| Resource tested | Delivers at $x$ | Delivers at $y$ | What is available |
|---|---|---|---|
| Method alone | No | No | At the point, $m$ works |
| One local $d$ | Yes | No | Evidence at one index |
| Open body $E\,P\,m\,u$ | Exact | Exact | A fresh slot and the published head |
| CRP-1 contextual call | Typed | Typed | Compiled motive $\eta P$ |
| Selected $s$ | Exact | Exact | First-class section and application |

“Exact” refers to the UPA-1 application term. The equality $P=\eta P$ fails in the stock checker for neutral $P$. Applying either to $x$ gives the same type by beta. The opaque head can still distinguish those motives in its result. The two constructor receipts are checked at their own images. A checked substitution $P\mapsto\eta P$ aligns the requests when lifted through **all** dependent declarations. Freezing evidence over the earlier index changes the test.

The open body refers to $E$ internally. Its callers need no separately passed section. CRP-1's public four-grant surface also compiles to a backend with functions. A supplied premise $K:[u:U]P(u)$ allows application but lacks a computation witness by itself. Supplying $K$ by $s$ reintroduces the very field to be explained. None of the comparisons installs an alternative GF2 filler.

## 2. An exact syntactic test for evaluator access

[ConsumerSyntax](ConsumerSyntax.agda) works over the twelve open core forms. Reserve global 0 for $E$. A **direct** expression uses $E$ only at arity at least three. A **wrapped** expression additionally requires a lambda first argument. The test examines function bodies, pair annotations and types too. There are no restrictions on the choice of lambda body. Old globals are inert. Exposed definitions and supplied data must themselves respect the restriction after expansion.

Both classes are closed under renaming, simultaneous substitution of permitted terms, beta and both pair projections, including inside binders. The proof also works if a separate contraction $E\,P\,m\,\star\longrightarrow m$ is added. This last test grants more reduction than the stock verifier. A receipt for an equation alone does not change definitional equality.

[ConsumerDecision](ConsumerDecision.agda) decides, for any given **normal** target $t$, whether some permitted term has a common reduct with $t$. Inspect the application spine, then recurse into the arguments. A permitted source can reach only permitted reducts. If the target passes, return it directly. This is a decision about expanded raw syntax. It neither type-checks the witness nor assumes termination or confluence of an untyped calculus. It also gives the exact exception under lambda insertion. $\eta f$ is permitted precisely when $f$ already passes or $f$ is a partial $E\,P\,m$ whose motive and inputs pass the applicable checks. The fresh argument supplies the last missing application.

[ConsumerReplay](ConsumerReplay.agda) proves these consequences for both reduction relations.

* Every simultaneous instance of the open template is the literal application of the corresponding section. For a general lambda body, substituting the fresh variable after weakening cancels the weakening. Thus $\eta(\lambda u.b)$ reduces to $\lambda u.b$, and repeating the motive wrapper adds no further distinction up to beta.
* A wrapped expression cannot match $E\,P\,m\,x$ for fresh variables or the result of applying a fresh reader to it. The direct template can. The typed replay specializes to $P=\lambda u.Q(g(u))$ as a positive control.
* With abstraction, the direct interface supplies $\eta s$, with the original value at every application. Neither interface can match $s$ or $K(s)$ for a fresh observer $K:S\to U$. Stock comparison also rejects $d:D(s)$ at $D(\eta s)$. The observer variable has the relevant domain in each test. The whole-section observer is an additional demand. The original public head, if unrestricted, immediately rebuilds $s$.

## 3. Three models and the assumptions that separate them

These are independent semantic tests of specified rules. A semantic construction need not have a closed program in a particular grammar. A countermodel rules out a derivation from rules sound in that model. It does not discharge the soundness or completeness of a native checker. The underlying inputs $0,1$ are used to test open terms. Only $0=\star$ is designated for $U$, so there is one closed Unit value throughout.

| Model | Family data | Result |
|---|---|---|
| [ConsumerInput](ConsumerInput.agda) | Underlying fibers may be empty, with designation at designated environments. Dependent functions, sums and universes are available. | All closed arguments pass. The generic argument defeats every service for all small families. |
| [ConsumerAction](ConsumerAction.agda) | Each carrier has a split enumeration and one designated value. Families are contextual parameters. | A selected operation works for every such family. No object can encode even two particular programs together. |
| [ConsumerModel](ConsumerModel.agda) | Split enumerations, arbitrary designation predicates, small codes and a second universe. | Full dependent products along $U$, a first-class selected section and linked computation. No general function representation. |

**Closed inputs versus a fresh argument.** A term gives an underlying value everywhere and preserves designation. At a receiver with map $\sigma$ and argument $x$, the existence of answers for all families and methods is equivalent to $x(\delta)=0$ at every underlying environment. Use a family with one value at $0$ and none at $1$ for necessity. For sufficiency pull back the method using that equality. This construction is stable. Even a service that could vary its choice across different receivers fails at the fresh variable. The explicit $(P,m)$ telescope admits the counterfamily.

**One operation versus two.** A split enumeration of a carrier $A$ consists of a total decoder $q:T\to A$ from finite binary trees and names $n:A\to T$ with $q(n(a))=a$. Pair the names to extend contexts and read a leaf for an underlying default. The empty underlying fiber is now excluded. Return $m$ at $0$ and the default in the other fiber at $1$. This preserves designation and commutes with all parameter substitutions. It needs no product object.

Once this particular operation is available, a reader who knows $P$ and loses $m$ can use $P(0)$ itself as the code. Any competing transmission obeying constructor computation satisfies $r(c(m),0)=m$, so $P(0)$ is a retract of its code. This is a sharp bound on the information crossing that cut. At constant $U$ and method $0$, identity and constant zero are both admissible maps. Evaluation at underlying $1$ separates them. Two closed codes for these maps cannot coexist in an object with one designated element. This model uses externally indexed families and does not assume the literal registered product type.

**One domain versus all domains.** Allow arbitrary designation predicates. The pair $P(0)\times P(1)$, marked by the first coordinate alone, represents the full product along $U$. Pack and unpack are inverse pointwise and stable. This includes the same chosen answers. The small codes name $U$, the all-designated tree type $T$, and such pairs recursively. A larger code names the first universe and its $U$-indexed motives. The generic section can be supplied even to a dependent tail. These universes make no claim of closure under arbitrary small dependent sums or products.

For any proposed carrier $C$ and application $v:C\times T\to T$, let $j$ send a leaf to a fork of leaves and a fork to a leaf. The contextual map $t\mapsto j(v(q_C(t),t))$ is admissible because all trees are designated. No $c$ can represent it, by evaluation at $n_C(c)$. This rules out a function object covering **all semantic** tree endomaps. A restricted set of definable programs can escape the diagonal if it lacks the operations to form that map.

## 4. Is the fiber symmetry available?

Substitution of parameters and change of coordinates within a family are different requirements. In the last two models take $P$ constantly $U$. Keep its fiber at $0$ fixed and exchange the two underlying values over $1$. This map of the total context preserves designation, lies over the input, is its own inverse and fixes the method. A reply fixed under that change exists exactly where the input is everywhere $0$. This obstruction requires no empty fiber. The displayed change is a semantic map. Its public availability and any obligation to fix the response remain to be proved.

[ConsumerSymmetry](ConsumerSymmetry.agda) answers the expressibility question for [homogeneous Unit syntax](PointSyntax.agda) with variables, the point, $R(a,x)$ and only the constructor beta equation under congruence.

1. **All invertible substitutions are renamings modulo conversion.** Either half of an inverse pair reflects conversion to the point. If a substituted $R(a,x)$ converts to a variable, the substituted $x$ must convert to the point. Delete that argument already in the original term and continue down the left branch. Each variable image therefore converts to a variable. The inverse equations identify inverse maps of variables.
2. **The swap is unavailable even at the level of its action.** In the two-input model, $R$ at constant Unit implements Boolean disjunction. An expression true at $(0,1)$ stays true at $(1,1)$. The proposed swap reverses this particular truth value.
3. **Exact cost of a change fixing the entire constructor fiber.** Set all base variables $X$ to the point. Keep $Y$ free. If $t(\star,Y)\simeq y$ for $y\in Y$, then for any tuple of terms $a$ substituted for $Y$ while retaining $X$ as variables,

$$ |t(X,a)|=|a_y|+\#_X(t) . $$

Here the counts are variable occurrences. Every weighted count survives beta. Weight $Y$ by the sizes of their proposed answers, initially give $X$ weight zero, then restore weight one on $X$. In particular even one fixed open reply forces $t\simeq y$. The same conclusion follows from a one-sided undoing over the base. The example $R(y,x)$ fixes the point fiber, has no fixed open answer and has no such inverse.

## 5. Following the earlier choice

The [follow-up](Branches.md) checks two programs with the same constructor result, then compares two orders of the same calls. An early selector is possible. The registered Use obligation fixes one filler. A later function equation with a specified body can constrain the reply, but its archived execution leaves the body open. The new representation and minimum theorems apply when exact reuse of a selected answer is required.

## Verification

The default [runner](../../../verification/paper1_two_regimes/verify.ps1) includes all seven safe Agda modules and an [independent finite check](../../../verification/paper1_two_regimes/consumer.mjs). At size at most six, counting a full call as one ternary node, 168,510 expressions fail both access tests, 69,748 pass only direct access and 255,150 pass both. The sweep checks 649,796 substitutions, 17,465 one-step reductions from permitted terms and 2,744 further input triples. A separate sweep over 3,873 homogeneous expressions finds 275 fixing the constructor fiber, including 252 moving it away from the point, and checks the count on 18,150 substitutions. These are raw syntax counts. The [native driver](../../../verification/paper1_two_regimes/companion/consumer.ps1) separately checks the typed cases and hashes all three outputs.
