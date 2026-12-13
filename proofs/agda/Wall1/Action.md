# Can a public client need the comparison itself?

**Yes, relative to a specified class of previous answers. The registered Unit computation supplies only one action.** A new client can distinguish two ways of satisfying the same computation while the old operation, its values, and every old test factoring through those values remain fixed. The client starts with an identity function. It needs no chosen element of the family being moved.

The decisive distinction is between letting a comparison **act on a record** and requiring it to **preserve an already fixed result**. The first can expose a difference. Requiring both comparisons to preserve the very result that would expose it rules the difference out.

This follows [the receiver study](Receiver.md#next-priority). Its dependent section already recovered the old answer. Here we hold that whole section fixed. Three scopes matter.

| Scope | Result |
|---|---|
| Old answers include every result on the very dependent families and inputs now being tested | Distinguishing the same executions there is impossible. |
| Old answers concern the endpoints, the section, its ordinary uses and generic inputs to fixed families | A client that holds its source type fixed can expose an action invisible to all of those uses. |
| Current companion checker with its actual authenticated package | The client schema typechecks. The admitted computation determines one transport term. The second operand in the diagnostic is hypothetical. |

## 1. The smallest change to the question

Let $L,R:T$ be the two ends of a computation and $F:T\to\mathcal U_0$ an available dependent family. A replacement operation has the external shape

$$
 q:\prod_{D:T\to\mathcal U_0} D(L)\to D(R).
$$

A usual client takes a value $v:F(L)$ and returns $q(F,v)$. What if nobody has supplied such a value? Hold the source fixed and move the result type.

$$
  G_L(z)=F(L)\to F(z),\qquad
  K(q)=q(G_L,\mathrm{id}) : F(L)\to F(R).
$$

This is ordinary function formation, application and abstraction. The test family and output type are small. The type quantifying over all small predicates lives in $\mathcal U_1$. The construction does not insert that type into $\mathcal U_0$.

For each $v:F(L)$, evaluation at $v$ gives a map $G_L(z)\to F(z)$ at every $z$. If $q$ commutes with these maps then

$$
                       K(q)(v)=q(F,v).
$$

[ActionClient.At](ActionClient.agda#L14) proves that this one class of naturality squares suffices. Any action difference on an input forces different returned functions. Conversely, agreement on supplied inputs is exactly pointwise agreement of these functions under the same law. No function extensionality is needed. Producing a function and publicly deciding equality of functions are separate abilities.

If $q$ is already exposed as a curried operation, $q(F)$ itself is the direct alternative. The useful feature of $K$ is that it exercises a rule requiring an actual input even when no element of $F(L)$ can be selected generically. The test cannot create a second action or make that alternative unavailable.

### Why the original inputs can all agree

Write $L(b)=r(P,b,*)$ with the motive fixed. Consider any two computation proofs $p_b,q_b:L(b)=b$ over the same operation $L:A\to A$. Take a fixed family $F:A\to\mathcal U_0$ and **any** generic input $d:\prod_b F(L(b))$. Then

$$
  \operatorname{tr}_F(p_b,d_b)=\operatorname{tr}_F(q_b,d_b).
$$

[Generic.Input.blind](ActionClient.agda#L70) proves this without a set restriction on $A$. Put $s(z)=\operatorname{tr}_F(p_z,d_z)$. Naturality of the homotopy $p:L\sim\mathrm{id}$ along itself gives $p_{L(b)}=\mathrm{ap}_L(p_b)$ by right cancellation. Hence $s(L(b))=d_b$ by dependent application of $d$. Transporting this section along either proof gives $s(b)$.

The family $G_{L(b)}(z)$ also depends on the source $b$, beyond its moving index $z$. The identity can be given uniformly on the diagonal. Extending it over $z$ while its domain stays fixed is a different requirement. This is the precise hypothesis that changes. An arbitrary local $v$ in an extended context need not be a generic $d$.

## 2. Two lawful computations with literally the same body

[ActionWitness](ActionWitness.agda#L26) uses the small Cubical type $B\mathbb Z_2$, with a nontrivial loop of order two and its two-sheeted family $E$. Specialize the Unit operation to **one constant motive** at that carrier. Its entire body is $r(b,z)=b$. Vary only the proof of the computation at the point.

[The classification](ActionWitness.agda#L101) is exact.

$$
        \left(\prod_{b:B\mathbb Z_2} r(b,*)=b\right)\simeq\mathrm{Bool}.
$$

At each point there is a unique nonidentity loop. These loops give one proof family, and reflexivity gives the other. A single action on the cover at the base determines the entire family. Both commute with **every self-equivalence of this carrier**. No particular spelling of a loop is tested.

| Same client in both trials | Reflexive computation | Nontrivial computation |
|---|---|---|
| Returned section and every ordinary evaluation | $b$ at every argument | $b$ at every argument |
| Any constant family, or any input extending to a section | Unchanged | Unchanged |
| Move both ends of $E(z)\to E(z)$, starting at identity | Identity | Identity |
| Hold the domain fixed in $E(b)\to E(z)$, starting at identity | Identity | Exchanges the two values |

[The last two tests](ActionWitness.agda#L204) use the same input expression. The second output differs at **every** seed and moves every possible flag. A global choice of flag is impossible. For a set-valued family in this particular model, [an input is blind to both computations exactly when it extends to a section](ActionWitness.agda#L165).

This is a genuine obstruction to deletion when **both** answers are owed. Every common reader factoring through the same old data would have to return the same result twice. One retained bit suffices to replay all actions in this external model. Conversely [a fixed obligation to exchange the flags](ActionWitness.agda#L274) already has an implementation by taking the unique other flag. A single specified behavior does not establish dependence on a proof operand.

The example assumes a proof-relevant equation port, a nontrivial carrier and a suitable family. It does not produce any of the three from the founding acts. In particular this is a result for one motive, with no claim that both choices extend to a simultaneous natural computation at every motive.

## 3. The actual computation and its authority

[The new Rust probe](../../../verification/paper1_two_regimes/companion/action.rs) reopens the pinned UPA-1 package. Its registered endpoints are

$$
               T=P(*),\qquad L=r(P,b,*),\qquad R=b.
$$

The experimental verifier constructs the one term $\lambda F.\lambda v.v$, checks its reflexive source type, and uses the authenticated equation to justify the target. The raw term alone lacks the target conversion in the stock checker. No proof selector occurs in this executor.

| Experiment | Observed outcome |
|---|---|
| [Bare B3](../../../verification/paper1_two_regimes/companion/action.rs#L201) with arbitrary $T,L,R,F$ | Forms $G_L$, its identity input, the small output type and $K=\lambda q.q(G_L,\mathrm{id})$ at the higher comparison domain. |
| [Two typed substitutions](../../../verification/paper1_two_regimes/companion/action.rs#L246) varying only a free $q$ | All old images agree exactly. The two resulting operators fail stock conversion. Element tests also separate the open terms even at identical endpoints. Identifying the two variables collapses the difference. |
| Compare $q(G_L,\mathrm{id})(v)$ with $q(F,v)$ for a free variable | Both are well typed. Stock conversion does not identify them. The evaluation law in §1 is substantive. |
| Reuse $q$ once more at a constant predicate | The extra call can change a neutral expression. It disappears for the admitted body. Ordinary path transport would fix a constant predicate's values. |
| [Specialize the authenticated evidence telescope](../../../verification/paper1_two_regimes/companion/action.rs#L315) by $[P,b,G_L,\mathrm{id}]$ | The source and target specialize correctly. The raw body returns identity at the source. The stock checker rejects it at the target. UPA-1 certifies the general transport and requires an exact claim match. |

**There is a concrete composition gap.** In exactly the same context $(P,b,F)$ the stock checker checks the specialized function $K$ and UPA-1 checks its intended operand. [An external application check](../../../verification/paper1_two_regimes/companion/action.rs#L354) matches their contexts and types literally. One outer beta step gives the requested term and type exactly. A reflexive operand of the wrong type and a correct operand in the wrong context both fail the match.

Neither the ordinary checker nor the exact UPA-1 transport entry point certifies this composed conclusion. The external check records the candidate inference. It confers no new authority. The gap concerns how two already available judgments can be used together. It supplies no evidence of a second computation, and a rejected spelling or an unresolved substitution check cannot certify underivability.

In the inspected source the actual continuation clients use the computed right side and ordinary operations. The extra universal-consumer policy asks for replacement in all small predicates. Even that stronger scope can be met by one action on this instance. I found no registered pair of independently authorized actions on the same computation. The two free variables in the experiment are diagnostic premises. Their failed conversion is neither an internal inequality nor a proof that two lawful inhabitants exist there.

## 4. Which invariance would already settle the matter?

Three notions of compatibility need separate evidence.

1. **Reindex the open context.** In [ActionBare](ActionBare.agda#L27) the owner is a singleton and the payloads are arbitrary finite sets. Swap the two values exactly on two-element carriers and act identically elsewhere. This bare response respects arbitrary reindexing of assignments and all bijections of the carriers. Yet a finite predicate inhabited only at the returned value makes transport to the original seed impossible. Conversely, in this model, covariance under all payload maps forces the computation law by maps out of a singleton. Even transport on all finite predicates suffices to derive that covariance. This is a model of the displayed telescope. It gives no negative certificate for the whole kernel.
2. **Change the client's predicate.** The evaluation law in §1 is enough to recover the action pointwise. Naturality under every map of predicates would also yield [representation by a path](DependentReplay.agda#L34) in the metatheory. That argument uses the anchored identity family. The native fact that an open term has the Leibniz type supplies neither the squares nor an object-level identity type.
3. **Change the original motive and compare the proofs.** Write $L_P(b)=r(P,b,*)$. A map $h:P\to Q$ of families can be equipped with a square
   $N_h(b): L_Q(h_*b)=h_*(L_P b)$.
   For a computation proof $p_P(b):L_P b=b$, require
   $N_h(b)\cdot\mathrm{ap}_{h_*}(p_P(b))=p_Q(h_*b)$.
   Composition here runs left to right.

[ActionSquares](ActionSquares.agda#L44) shows why the word **same** matters. Each computation proof supplies its own compatible squares by going to the seed and back. Requiring existence separately adds no discrimination. But fix $P,b$ and take just the map $h_z(\_)=r(P,b,z)$ that discards its argument. Its action on paths is reflexive. Its square must therefore be

$$
                  N_h(b)=p_P(L_P b).
$$

If two coherent implementations agree on this one square, their proofs agree at $L_P b$. Transport that agreement along either computation from $L_P b$ to $b$. They agree at $b$ itself. [Conversely](ActionSquares.agda#L101), equality at $b$ forces agreement of these induced squares by the homotopy calculation of §1. With any already supplied computation witness one can recover the specified proof from the square. Fixing that square is as informative here as fixing the comparison. It would be circular to infer the choice from a square constructed using that choice.

### What if the result becomes a commitment?

[ActionLift](ActionLift.agda#L15) treats a dependent record $(L,v)$ and a prescribed target $(R,w)$. A path $p:L=R$ lifts between these records exactly when $\operatorname{tr}_F(p,v)=w$. With an open destination each comparison admits a lift. Two comparisons admit a common destination exactly when their transported answers agree.

Apply this to the identity input of §1. Insisting on **one committed output function** forces agreement of all its evaluations. Under unrestricted families, a common lift for every such identity input even implies equality of the paths, by testing $F(z)=(L=z)$ at reflexivity. That last test is external. A promise to support a comparison and a promise to preserve one fixed result of it have different consequences for later admissibility.

## 5. Can both comparisons agree on an arbitrarily rich old menu?

Yes, for every prescribed finite bound on the sizes of the set-valued test fibers. Here is a construction in ordinary one-object groupoids. This controls which actions are visible, with no assumption that a comparison can be inspected as data.

Give the one object a group of arrows $G$. A computation from the identity functor to itself picks an arrow $z$ commuting with every arrow, by the naturality square. Invariance under all invertible recodings further requires $\alpha(z)=z$ for each group automorphism. A set-valued test is an action of $G$ on a set. It sees $z$ exactly through its permutation. Equal permutations give the same result on every argument and every deterministic continuation of these readings.

### A sharp threshold

For the cyclic group $C_n$ with even $n$, the two invariant choices are zero and the half-turn $n/2$. Inversion forces $2z=0$ and every automorphism fixes both solutions. Write $n=2^k m$ with $m$ odd. A generator permutation has cycles of lengths dividing $n$. The half-turn moves a value exactly when its cycle length fails to divide $n/2$. The smallest such length is $2^k$, achieved by one cycle of that length.

[ActionSize](ActionSize.agda#L135) proves the power-of-two lower bound from even weaker data. If $T^{2^k}x=x$ and $T^{2^{k-1}}x\ne x$ at a single state, the $k$-bit words applied as binary powers to $x$ give $2^k$ distinct states. No global permutation or equality decision is required.

For $C_8$, all actions on at most seven states together already distinguish four classes of arrows. They still cannot separate zero from four. On eight labeled states 5,040 of 11,264 actions separate these two. The limit concerns the underlying test family. Forming the function-valued output can use a larger type. There is no claim of a lower bound on the size of an auxiliary message once the action has been observed.

### A stress test using independent copies

The cyclic example is fragile. Apply the **same** computation to two copies and allow every recoding mixing them. The invertible shear $(a,b)\mapsto(a+b,b)$ sends $(z,z)$ to $(2z,z)$. Only $z=0$ survives.

A stronger example survives every invertible recoding of any finite number of identical copies. Take $N=2^{m-1}$ with $m\ge3$, $h=N/2$, and define a group of order $2^m$ on $(\mathbb Z/N)\times\{0,1\}$ by

$$
       (a,s)(b,t)=(a+(-1)^s b+h s t,\ s\mathbin{\mathrm{XOR}} t).
$$

This gives the generalized quaternion groups. To check associativity, use $-h=h$ modulo $N$ and expand the carry terms modulo two. The two expansions both give $st+su+tu$. The identity is $(0,0)$ and inverses are $(-a,0)$ and $(a+h,1)$ respectively. The group is nonabelian. Its unique involution $z=(h,0)$ is central, since every element with second coordinate one squares to $z$ and the rotations have just one element of order two.

* **Detection.** Every nontrivial subgroup contains $z$. If $z$ moves a point, the stabilizer of that point is trivial, so its orbit contains $2^m$ different values. Left multiplication on the group attains the bound. In particular the two invariant choices agree on every smaller set-valued client.
* **Joint recodings.** Every noninjective endomorphism kills $z$ by the kernel argument. It therefore sends both generators $(0,1)$ and $(1,1)$, whose squares equal $z$, into the central pair $\{1,z\}$. Now project an automorphism of a finite power onto one output coordinate. The restrictions from the separate factors have commuting images. At least one restriction must be an automorphism, since otherwise the whole image would be central. At most one can be an automorphism, since two surjective commuting images would make the group abelian. Exactly that factor sends $z$ to $z$. Thus the simultaneous choice $(z,\ldots,z)$ survives in every coordinate.

This calculation concerns repeated copies with the same choice. A mixed assignment would change under an exchange of copies. Requiring the fixed comparison to commute also with the constant endomorphism would kill the nontrivial choice. The construction supplies the group and the tests. It does not derive them from the founding history.

[The independent diagnostic](../../../verification/paper1_two_regimes/action.mjs) enumerates 46,233 permutations on one through eight labels, checking 108,340 cyclic actions for orders one through sixteen. It cross-checks the counts by a cycle recurrence. It also checks the quaternion multiplication tables, all endomorphisms and all surjective homomorphisms from the square to one factor at orders 8, 16, 32 and 64. The general quaternion argument above is a mathematical proof with finite controls. The six Agda modules cover the results specified in [the module index](README.md#14-comparison-as-a-public-input).

## 6. Consequence for Wall 1

A local question consuming an action can be posed without naming a path constructor or choosing a value from a moving family. It becomes indispensable only when the public contract preserves enough alternatives for erasing their difference to fail. In the checked founding slice, the old rule already fixes one answer. The positive examples supply structure that the [set barrier](SetBarrier.agda) prevents us from assuming has arisen merely by closing set-valued inputs under the indicated constructors.

**Next priority.** Test closure of public use under one verified application. If an actual public rule supplies $q$ and an old client $K$ is well typed, determine whether their composition follows from the admitted public rules and remains valid under every permitted substitution. Build a replayable certificate using the original authority, with negative controls on the domain, context and provenance. Then check whether any independently registered use still distinguishes two allowed actions once all such ordinary compositions are available. This tests the difference between an implementation gap and a genuine new obligation. It leaves [blind activation](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L497), fixed-jet debt and the full spine open.

**Follow-up.** [When must independently verified judgments compose?](Composition.md) checks the application and its dependent specialization, exhibits a client that defeats a separate stock check of the result type, and locates the additional permission needed between authorities.

### Reproduction and source scope

[Run the checks](../../../verification/paper1_two_regimes/README.md#comparison-action). The following paths refer to the companion checkout `../atomic-m1-integrated`.

* `experiments/pen-unit-audit/src/proof.rs`, lines 299–449, and `crates/pen-beta-transport/src/exact.rs`, lines 58–93, fix the transport claims. `docs/open_s0/pen_unit_audit/contract.md`, lines 13–36, limits the experimental authority.
* `experiments/pen-contextual-rules/src/syntax.rs`, lines 364–376, builds the evidence context. `experiments/pen-replacement-sharing/src/main.rs`, lines 64–108 and 180–214, uses the authenticated right side. `docs/open_s0/consumer_scope/RESULT.md`, lines 16–51, scopes the actual consumer result. `docs/open_s0/consumer_scope/laws/CS-U.md` explicitly adds the all-small-predicates policy.
* `../book/appendices/app_a_two_laws_formal_axioms.tex`, lines 180–202, 317–344 and 459–466, records the essential-use, specialization and public replay requirements. These do not by themselves specify the proof-relevant squares of §4.
