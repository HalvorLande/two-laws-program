# What can an occluded context authorize?

**Restricted access alone does not force a second comparison.** Two sites can use only their own private marks, keep the receiver's mark hidden from the sender, and still align their marks on every transfer. A stronger public guarantee changes the result. In a symmetric two-position interface, even one promise to deliver a specific input to a specific position, binding across the hidden choice, forces two inequivalent comparisons.

This continues [the reconciliation theorem](Reconciliation.md). It investigates why the earlier paper's two sufficient premises, independence of admission from a private mark and persistence of old permissions, might hold. The two are logically distinct. A third route uses a much smaller positive witness.

## 1. Which information does occlusion remove?

[Paper 2](../../../papers/paper_2_the_great_occlusion.tex#L79) describes the exterior as unavailable to immediate inspection. Its [bare horizons](../../../papers/paper_2_the_great_occlusion.tex#L93) execute public commitments. Its [boundary account](../../../papers/paper_2_the_great_occlusion.tex#L290) suggests that neighbors interact through a shared interface. This supports testing whether a public verdict can be issued before contact with a private record. A shared interface can also convey a request to a receiver that consults its own record before acting.

[Paper 0's localizability requirement](../../../papers/foundations_reality.tex#L331) concerns selective evaluation from the present history, candidate and immediate field. It leaves open which participant can see which part of that history. [Commitment](../../../papers/foundations_reality.tex#L365) retains facts while [coherent integration](../../../papers/foundations_reality.tex#L441) can reshape the field of permissions. The following are different questions.

* Can the sender infer the receiver's private choice?
* Can an authorized local service always execute a transfer?
* Can the sender certify the admissibility of **this particular map** without waiting for the receiver?
* Does the certificate guarantee where even one input will arrive?

All proofs below are for a model of access and execution. They do not assume a causal geometry, an entropy law or a particular physical realization of the First Cut.

## 2. A local relay that always aligns the marks

In [IndependentFork](IndependentFork.agda) the two owners separately and irreversibly mark one of two positions. The acts commute on the final state. Write $x$ for the left mark and $y$ for the right. Keep the prepared pair fixed when comparing alternatives.

Give the wire a single convention. Send a one when the input is the marked position and a zero otherwise. The receiver decodes one to its own marked position and zero to its other position. Write $e_x(u)=[u=x]$. The resulting comparison is

$$
T_{xy}=e_y^{-1}e_x,\qquad T_{xy}(x)=y,\qquad
T_{yz}T_{xy}=T_{xz}.
$$

[PrivateFrames](PrivateFrames.agda) proves independent covariance, composition and trivial return. The sole command is always enabled. Its implemented bare maps are precisely those that align the two marks. At a fixed pair these form one equivalence class. The same command has a different action on the bare positions when the receiver changes its private mark.

The sender's full local record of any finite one-way transmission is identical for either receiver pin, even holding all raw sender inputs fixed. The receiver likewise has an indistinguishable alternative with the other sender pin when the sender's inputs are changed to preserve their relative roles. This second qualification matters. Disclosing one raw sender input together with its wire bit recovers the sender's pin in those coordinates. The example makes no claim of cryptographic secrecy.

The relay cannot supply a sender-visible exact verdict about every fixed map. Testing the particular map that aligned the pins in the first world would distinguish the second. Thus a public command and a public verdict on a specific action have different information requirements.

[Withdrawal](BoundaryScope.agda#L64) makes the problem temporal. Permit all matchings until both owners commit, then permit exactly the alignments. This policy is decidable on the whole state and respects independent recodings. A remote commitment can withdraw the identity comparison while the sender's entire inherited record stays fixed. Every previously committed fact survives, and an alignment is always available. A sender acting alone cannot issue a binding authorization for the withdrawn map across this change.

## 3. A sufficient public promise

Let $X,Y$ be the bare position sets, $x\in X$ the source mark, and $A_y(f)$ the permission to use a bijection $f:X\to Y$ at receiver mark $y$. Fix all other circumstances. Assume target covariance

$$
 A_y(f)\ \Longrightarrow\ A_{b(y)}(b\circ f)
$$

for permitted changes $b$ of target coordinates. In the main Agda model all bare bijections are such changes. The two-comparison argument uses only the instance specified below.

Suppose the issuer has the same view for two possible receiver marks $z$ and $v\ne z$. It has issued a promise that the source mark will arrive at $z$. The promise is sound in both worlds. It need say nothing about other inputs, and the receiver can use different implementations.

**Proof.** In the first world obtain an authorized $f$ with $f(x)=z$. In the second obtain an authorized $g$ with $g(x)=z$ although the receiver mark is $v$. Choose a recoding $b$ taking $v$ to $z$. Covariance now authorizes $b\circ g$ at receiver mark $z$. Since $b$ is injective and $v\ne z$,

$$
(b\circ g)(x)=b(z)\ne b(v)=z=f(x).
$$

Both comparisons are now at **the same marked endpoints**. The receiver's fixed equality test distinguishes them. The second comparison may use a transformed request. There is no requirement to give two answers to one deterministic invocation. $\square$

[OccludedReceipt](OccludedReceipt.agda#L19) proves this and a weaker observation test. If one delivery is known to hit, the other need agree with it only under a fixed reading that distinguishes the two possible pins. If every receiver choice remains hidden, the promised position itself supplies the first world. On two positions the result transfers to either endpoint after either order of commitment.

This proof needs no complete table of refusals. It assumes that an issued authorization can be honored in every state compatible with the issuer's view. A tentative request subject to a private veto fails that condition.

### Request or permanent fact?

[BoundaryScope](BoundaryScope.agda#L39) tests what happens when an old authorization is expressed through an unchanged local view. If old permission provides a certificate in that view and current soundness accepts that certificate for the same map after either hidden choice, permission persists. For the split, one such approval suffices.

There is a subtle restriction on covariance. [Address.Input and Address.Ledger](BoundaryScope.agda#L106) distinguish two uses of the destination $z$.

| Role of $z$ | What may change at fixed history? | Consequence |
|---|---|---|
| Argument of a request | A recoded request can name $b(z)$. | The family admits both outcomes. |
| Permanent common mark in the ledger | Every allowed change must fix $z$. | Authorizing only $f(x)=z$ is independent of $y$ and has one class on two positions. |

The second example blocks the step that carries $v$ to $z$ while preserving the ledger. Conversely, a deterministic issuer cannot manufacture a distinguished destination from completely symmetric data. A motion fixing its entire input would have to fix its output. [The address obstruction](OccludedReceipt.agda#L93) rules this out for an invisible exchange of the two positions. The possibility of supplying an address as an argument is real additional structure.

## 4. The connection to both adjoints of reindexing

For a fixed proposed operation, write $p:W\to V$ for observation of a world and $A(w)$ for permission in it. Define

$$
\begin{aligned}
\operatorname{May}(v)&=\sum_{w:W}(p(w)=v)\times A(w),\\
\operatorname{Must}(v)&=\prod_{w:W}(p(w)=v)\to A(w).
\end{aligned}
$$

Here “must” means safe to authorize unconditionally over this view. It does not require that the operation actually be selected.

[PublicAuthorization.Hide](PublicAuthorization.agda#L17) proves the adjunctions in the preorder of predicates under implication. For a public predicate $C$ and $p^*C=C\circ p$,

$$
\operatorname{May}\le C\ \Longleftrightarrow\ A\le p^*C,
\qquad
C\le\operatorname{Must}\ \Longleftrightarrow\ p^*C\le A.
$$

Consequently May is the least complete public description and Must is the greatest sound public authorization. A sound and complete public predicate exists exactly when May implies Must. On a reachable view the reverse implication always holds. This is equivalent to transfer of permission between every two states with that view. Finding a decision procedure or a public code remains a separate obligation, as in [the substitution study](SubstitutionObjects.agda).

The two adjoints answer different questions about the same restriction of access. The fact that a hidden extension admits a matching warrants a report of possibility. An unconditional public promise must survive every compatible extension.

### Three different placements of the quantifiers

With $x$ fixed and $y$ completely hidden, consider these three constructive guarantees. Existence carries witnesses.

| Guarantee | Contract |
|---|---|
| Service at each private state | $\forall y\ \exists f\ A_y(f)$ |
| Public destination for one input | $\exists z\ \forall y\ \exists f\ [A_y(f)\land f(x)=z]$ |
| Public matching for every input | $\exists f\ \forall y\ A_y(f)$ |

Each row implies the one above it. [Scope](PublicAuthorization.agda#L64) proves both implications strict in general.

* The private relay satisfies the first and fails the second.
* For the second without the third, take three positions $a,b,c$, with $x=a$ and an additional distinguished source role $c$. Admit $f$ precisely when $f(c)\ne y$. Promise delivery of $a$ to $a$. Use the identity if $y\ne c$ and exchange $b,c$ otherwise. No single $f$ survives the choice $y=f(c)$. The policy respects every target recoding.
* Under full target covariance the third actually authorizes **all** matchings. For a desired $g$ at pin $v$, use $b=g f^{-1}$ and the old permission at $b^{-1}(v)$.

The middle contract can force two comparisons even when the entire menu remains restricted. The three-position example uses extra source structure. Removing it yields the sharper result in §6.

## 5. Which public tests force which permissions?

Now consider an interface required to return exact permission answers for a specified set of **fixed** proposals. Query $q$ names a particular map $f_q$. Its verdict is computed from the view $p_q(y)$. The views can differ per query. If an evaluator may pool other observations, include them in that query's view. The hypothesis is precisely that equal views for $q$ give the same permission for $f_q$.

Hold the source fixed and require covariance under all target permutations. Every permission then depends only on the source position

$$
u=f^{-1}(y).
$$

Indeed $g f^{-1}$ carries $(f,y)$ to $(g,g(u))$. This observation gives a finite test whenever the positions and queries are finite.

1. Use the source positions as vertices.
2. For each query $q$, join $f_q^{-1}(y)$ and $f_q^{-1}(z)$ whenever $p_q(y)=p_q(z)$.
3. Compute the connected components.

**Exact implication theorem.** Permission for $(f,y)$ forces permission for $(g,z)$ under every compatible rule if and only if their two vertices are connected.

*Proof.* Each edge transfers permission by equality of views, and covariance transfers it between presentations of a vertex. A walk composes these transfers. For the converse, permit precisely the comparisons whose vertices are reachable from $f^{-1}(y)$. This rule is covariant and respects every required verdict. Applying the proposed implication to this very rule supplies a walk to $g^{-1}(z)$. $\square$

[PublicMenu](PublicMenu.agda#L118) checks both directions constructively, including the component rule. Thus $c$ components give $2^c-1$ nonempty Boolean permission policies on a finite interface. Assuming the bare sets are isomorphic, target positions are interchangeable and there are at least two, the following are equivalent.

* The graph is connected.
* Every nonempty compatible rule admits all comparisons.
* Every nonempty compatible rule supplies both coincidence and separation at the given marked pair.

For the last converse, any component excluding the source mark defines a nonempty rule with no hit. An individual rule on a disconnected graph can still admit both outcomes.

One hidden pair of receiver marks suffices if the fixed proposals can send any two different source positions to that pair in order. There need not be a pair that stays hidden under every query. Different queries can contribute different edges.

## 6. If only the source pin is distinguished

Suppose source recodings fixing $x$ also preserve permission and can carry any unmarked position to any other. Assume decidable equality to $x$. Then the possible source roles fall into just two orbits, $x$ and everything else.

**One query suffices if its visible data cannot determine whether the delivered source mark coincides with the receiver's mark.** Concretely, it suffices to find a query $q$ and a pin $v\ne f_q(x)$ such that

$$
 p_q(v)=p_q(f_q(x)).
$$

That equality joins the two orbits. Any permission in either orbit propagates to the other. Every nonempty compatible rule admits all matchings. Conversely, if every tested view distinguishes the hit case from every miss, the alignment-only rule is compatible with all the tests and both symmetries. On three or more positions an observer can still be ignorant of *which* unmarked position is the receiver pin while knowing that it is unmarked.

[MarkedMenu](MarkedMenu.agda) proves both results and supplies a finite decision procedure given coverage and equality decisions. This is a test of access to **one relational fact**, much more specific than the question of whether a private context is generally opaque.

## 7. Checks and limits

[The independent enumeration](../../../verification/paper1_two_regimes/occlusion.mjs) checks two to four positions, one or two ordered queries with repetition, every bijection and every partition of the target for each query. It first finds the orbits of the pairs $(f,y)$ by target permutations. It independently compares direct permissions, graph components, individual implications, the split criterion and the extra one-mark symmetry test.

| Quantity | Count |
|---|---:|
| Query systems | 130,910 |
| Nonempty policy and system pairs checked | 1,955,970 |
| Pairs compatible with the designated views | 303,890 |
| Connected systems | 69,128 |
| Connected systems with no pair hidden under all queries | 19,808 |

For example, on three positions let the first query be identity with hidden pair $\{0,1\}$. Let the second view hide $\{0,2\}$. If the second map exchanges 0 and 1, its pulled-back pair is $\{1,2\}$ and the graph is connected. If the second map exchanges 1 and 2, its pulled-back pair is $\{0,1\}$ and three nonempty rules survive. The available views are exactly the same in the two experiments. The meanings of the questions differ.

Run `./verification/paper1_two_regimes/verify.ps1` from the repository root or `node verification/paper1_two_regimes/occlusion.mjs --json` for the finite check. The six modules in this study use ordinary safe Agda without K. The enumeration is a separate implementation. The [verification guide](../../../verification/paper1_two_regimes/README.md) describes the rest of the suite.

## 8. Consequence for Wall 1

[Paper 1](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L153) describes finite public interfaces for sealed layers. Finiteness alone specifies neither the meaning of an exported command nor the hidden extensions over which its result is guaranteed. The current results leave the alignment-only implementation available under the access restrictions stated in Paper 2. They give a way to exclude it by examining a particular existing use.

The next test is to trace one actual public computation through a change invisible to its issuer. Determine which input and observable output it fixes, whether a private implementation may change the delivery or refuse it, and whether the relevant target coordinate can vary as a request argument at the same history. A useful positive witness would be an already published computation that remains binding after the private update, with an observation distinguishing two possible marks. An implementation by private decoding supplies a concrete control.

For reversible maps, a split feeds the [earlier transport theorem](Reconciliation.md#5-does-this-require-paths). Demanding natural dependent substitution then forces distinct paths. An explicit choice of operation can still be represented by ordinary data. The proof supplies no automatic origin for the two sites, the address, the public verdict, the open substitution requirement or the fixed-jet extension. [Paper 1's debt test](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L351) and blind generation through $M_{10}$ remain open.
