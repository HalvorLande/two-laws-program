# One commitment, two clients

[Paper 1, Technical Postscript 3ad.1–3ad.8](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=75) builds on [authenticated replay](Specialize.md). The supplier chooses a source $w$ once. The two assignments are known independently. Neither needs to come from applying another substitution to the first answer.

**The main separation holds on all raw terms in a two-variable syntax.** Two maps can preserve exactly the same stock equalities without either factoring through the other. The syntax of a normal answer suffices to retarget it in this example. Demanding that the reader also answer one generic open query compatibly with its special case can make that impossible.

## 1. Which source was promised?

| Claim | Required check |
|---|---|
| Independent answers | Each is in the range of the corresponding assignment. |
| Some common source | Both range checks and agreement at the coarser view in every position. |
| The chosen source | Both equal the expected images of that source. |
| Recovery from the first answer for every possible choice | Every pair of sources with equal first answers has equal second answers. |
| One ordinary substitution | The second assignment factors through the first on both the family and method. |

In the final row the request is uniform on the two original entries. Below, a single unfrozen chain already forces that property. Equality throughout means stock equality of terms or equality of their normal representatives as specified. These checks concern values. They do not establish the authority to issue a computation step, recover a raw permission history or bind a prior source reference.

Take $G=P$, $W=\lambda u.P(u)$ and $K=\lambda u.P(\star)$. Direct words may use all three. Wrapped words omit $G$. Every position wraps the preceding method $b$ in $E\,Q\,b\,\star$, with the outer letter first. Fix the length and common terminal method. In the direct case a constant lambda gives the projection $C:(G,W,K)\mapsto(K,K,K)$, a varying lambda gives $D:(G,W,K)\mapsto(W,W,K)$, and a neutral family gives the identity $O$. In the wrapped case $D$ and $O$ agree. The labels are canonical readings of images, even when these live in different target contexts.

[View](ForkView.agda) proves that taking both projections in either order gives the coarser projection. Two valid images have a common source exactly when they agree there. Take the finer visible letter in each position to obtain the unique joint reading. [Actual starts](ForkViewActual.agda) supplies a total reader by inspecting the motives of the first $n$ outer calls. Its correctness assumes normal representatives for the family and method and a Unit domain for a lambda image. `Pair.required`, `enough` and `unique` include the two individual round trips for arbitrary proposed terms. These are propositional equality criteria. A decision procedure for equality on arbitrary ambient names is unnecessary.

## 2. The exact record cost

One record value means no extra information. The first view is free to the reader. The following counts are worst-case numbers of values, not bit lengths or total running memory.

| First view | Direct requests C, D, O | Wrapped requests C, D, O |
|---|---|---|
| C | 1, 2, 3 | 1, 2, 2 |
| D | 1, 1, 2 | 1, 1, 1 |
| O | 1, 1, 1 | 1, 1, 1 |

Multiply over positions. One substitution of a shared $P$ gives a uniform row, hence an $n$th power. Independent positions model separate reissuances that still compose at a common point type. For a finite menu of licensed later requests, take their positionwise maximum before computing the cost. The record is written before the later request is selected. The maximum need not itself be licensed.

* [Mixed radices](ForkRadix.agda) gives a bijection with `Fin`. [The table and lower bound](ForkCost.agda) exhibit all required alternatives over one fixed first answer, the image of the all-$W$ word. `least` allows arbitrary joint encoders.
* [Menus](ForkMenu.agda) proves that equality of all requested readings is equivalent to equality at their join. The empty menu and empty word each cost one. After $CC$, either $OC$ or $CO$ alone requires three direct labels. Both future possibilities require nine.
* [Recovery](ForkRecovery.agda) transports both bounds to normal starts. `Recovery.respond` takes the first target term and the finite label. `required` and `sufficient` characterize recovery without the label. `Post.applies` carries every chain when the composite is pointwise convertible to the second assignment.

## 3. A complete substitution test

Work with stock beta and pair projections, congruence and opaque globals, without eta or a computation rule for $E$. Put $R(a,b)=E\,(\lambda u.U)\,a\,b$. A tree $t$ is built from $u,\star,R$. Use the target telescope $P:U\to\mathcal U_0,\ m_t:P(t(\star))$. The assignment $\alpha_t$ maps the old $P$ to $\lambda u.P(t(u))$ and the old method to $m_t$. All telescopes use the same two syntactic names. The displayed method type varies with $t$.

[Factorization](ForkFactor.agda) decides whether **any** raw substitution $\rho$ has $\rho\alpha_t\simeq\alpha_s$ at both entries. This holds exactly when $s=c[t]$ for a tree $c$ with any number of holes. The positive substitution sends $P$ to $\lambda x.P(c(x))$ and the method to $m_s$. The method types agree by stock conversion. The Agda proof concerns syntax and conversion. It contains no general dependent typing derivation.

* [Tree inversion](ForkTree.agda) checks for a whole copy, a point or recursively two constructible children. A tree replacement cannot yield a partial $R$ or a variable-headed application.
* [Inert substitution](SpecializeInert.agda) now includes binary trees. [Step lifting](ForkLift.agda) reconstructs every parallel step before such a substitution. It handles beta and projections under binders. Reaching a normal body after replacement gives a literal preimage even if the proposed replacement for $P$ has no supplied normal form.
* [Single use](ForkViewSeparation.agda) proves more than a test on assignments. If a given substitution carries even one specified normalized chain with a nonfrozen letter, that same substitution carries both entries and therefore every chain. Without a factor, precisely the all-frozen words, including the empty word, still admit a substitution.

## 4. A stronger comparison theorem

For trees with a live leaf $u$, [syntax readback](ForkSyntax.agda) tracks one path to that leaf inside each use of the distinguished family variable. When a beta reduction copies a subtree, the copies need not reduce in synchrony. `Along.through` follows only the selected copy. `Along.single` makes the reading at a common reduct unique.

For all raw terms on the two slots, equality after any live assignment implies equality after any other tree assignment. [Kernel classification](ForkKernels.agda) proves there are exactly two equality relations on this family. The one comparison between $P$ and $\lambda u.P(\star)$ decides implication of the whole relations. They agree on this pair exactly for trees without a live leaf. The live one-hole assignment still expands $P$ to $\lambda u.P(u)$.

There is also an algorithm. Given a known live path, a destination tree and a forward reduct of a source image, `recover-reduct` produces a term convertible to the requested image. `recover-normal` handles any normal representative, and `recover-open-reduct` allows a fresh variable. The algorithm recognizes the distinguished $P$ under binders. No claim is made about arbitrary expansions or about reading after its name has disappeared.

[Antichain](ForkAntichain.agda) gives $2^k$ mutually incomparable assignments with one method type and identical comparison relations. On a right spine with $k$ nodes, fix the rightmost leaf at $u$ and vary the other leaves independently between $u$ and $\star$. In a factorization the rightmost leaf must come from a copy of the source spine. Only the entire target is deep enough.

## 5. Two stronger client contracts

Write $q_t=P(t(u))$ for a query at a fresh variable and $[t]$ for substitution at that variable alone.

1. [One extension equation](ForkExtension.agda). An arbitrary reader satisfying $F(q_t)\simeq q_s$ and $[t]F(P(u))\simeq F([t]P(u))$ exists exactly when the factor exists. In fact, any generic answer $g$ with $[t]g\simeq q_s$ is enough. The positive reader commutes with all tree substitutions at the fresh variable. The extra demand concerns a query potentially outside the first image.
2. [A hidden change of family](ForkAlias.agda). Compare ordinary weakening with sending $P$ to the constant $\lambda x.P(t(u))$ in the same enlarged context. A fresh $v:P(t(u))$ supplies the latter method. Both give the same normalized open input $P(t(u))$. The expected outputs are $P(s(u))$ and $P(t(u))$. A common answer exists exactly when $s=t$. This experiment hides the map and supplies the open query alone. Even an ordinary factor, for example from $u$ to $R(\star,u)$, need not meet this stronger demand.

### A counterexample on the entire delivered domain

Fix a live tree $t$. In the open context, take the forward reducts of all terms obtained by lifting $\alpha_t$ over the fresh variable. The input $P(t(u))$ is delivered by applying the assignment to the source $P(u)$ and reducing once. The image is closed under every tree replacement $[a]$, since this replacement commutes with the lifted assignment and respects reduction.

The decoder on that domain returns an $s$ image and commutes up to stock conversion with **every** $[a]$. Both orders compute the $s$ image of the source restricted by $[a]$. These claims hold on the entire domain without handing the decoder the source or the reduction witness. See `closed-domain`, `OnImage.commutes` and `Counterexample` in [ForkExtension](ForkExtension.agda).

For $t=R(\star,u)$ and $s=u$, no reader satisfying the square on the generic query exists. In fact, the **target** $P(u)$ is outside the image, even up to conversion. If it were convertible to an image it would be a forward reduct by normality. Applying the on-image law there with $[t]$ would give the forbidden square. This separates a specialization law on delivered inputs from a demand to handle an independent query. It is a counterexample for this precise syntax and family of context maps. It makes no claim to model the entire genesis calculus.

## 6. Evidence and limit

The [finite sweep](../../../verification/paper1_two_regimes/fork.mjs) checks both alphabets, uniform plans through length six and independent positions through length four. Run it as part of `verification/paper1_two_regimes/verify.ps1`. The separate [native driver and seven artifact hashes](../../../verification/paper1_two_regimes/companion/fork.md) cover nine two-step words, eighteen archived RCS programs, eight UPA assignments and 2,304 changes between sixteen typed spines. At $C,O$ all 81 ordered source choices fit some common source, but only nine fit the chosen first word. The reference policy in this last test belongs to the driver.

The native test of the hidden map uses $t(u)=R(\star,u)$ and $s(u)=R(u,u)$. Both have the same point value. It checks ordinary weakening and the constant map with a fresh method $v:P(t(u))$ in one target telescope. Both open inputs normalize to the same query. The map-specific outputs pass their own tests, both crossed tests fail, and a fresh predicate distinguishes the answers. Substituting the point for $u$ makes both inputs and both outputs normalize to the same term. The maps are available to the native checker. The hypothetical reader sees the normalized query alone.

The [source audit](../../../verification/paper1_two_regimes/companion/fork-audit.md) distinguishes a common section from a private subinstance. Total specialization of one discharge genuinely constrains reuse. The installed premise edges use identity maps. The Unit driver retains its package and case inputs. No obligation to implement a generic extension using a reader of the image alone was found. General dependent functions, a correspondence theorem for the two implementations and universal CL5 remain open.

**Follow-up.** [Generic access](Generic.md) traces both routes through the same section. A client can reuse it with supplied maps. A single additional generic commutation equation forces the stronger factorization even for a reader of two normal types.
