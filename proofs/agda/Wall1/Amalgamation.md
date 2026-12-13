# Can a private act survive someone else's promise?

**Yes for a certified local program whose own inputs and execution rights are preserved. Free sealing alone leaves a way to veto the act.** The distinction has an observable consequence. In a two-position service with binding delivery, if matching requests can run and the issuer cannot tell the private marks apart, two inequivalent comparisons can be executed from one fixed history.

This continues [What survives a seal?](Sealing.md#6-consequence-for-wall-1). The earlier result allowed a second comparison or a blocked private choice. Here we construct extensions and locate a specific obstruction to blocking them.

## 1. Three different extension problems

Fix the complete common history $H$. Write $P_z$ for a public commitment concerning address $z$ and $B_y$ for a private choice of mark $y$. Both are possible separately. Which conclusions follow?

| Question | What the proof needs |
|---|---|
| Can the two assignments inhabit one extended context? | Agreement on the overlap and independent new entries. |
| Can an owner actually perform its earlier program after the other commitment? | Its local instructions remain executable and their visible effects remain correct. Equality of its starting views then suffices. |
| If each proposal could win public selection at $H$, must the second still win after the first? | The debt or open selection test must be checked at the new basis. There are concrete failures even for completely additive gains. |

Here “$P_z$ and $B_y$ can coexist” means that *some one continuation* realizes both facts. Requiring this for $y=0$ and for $y=1$ asks for two possible continuations. It never asks one history to seal two incompatible marks. The proofs also distinguish a common realization of facts from an equality of complete histories or a universal mapping property.

[Paper 0](../../../papers/foundations_reality.tex#L331) allows evaluation from current history and the immediate field. [Integration](../../../papers/foundations_reality.tex#L441) may change that field. Which portion of it is available to a particular owner is a further question. The companion book's formal appendix A, lines 84–113, 126–148 and 765–811, subjects new equations to joint checking, distinguishes free completion from acceptance, and allows incompatible records to have no common seal. Relative initiality tells us how to interpret a seal in each lawful target. It does not produce a target realizing two independently proposed commitments.

## 2. A constructive amalgamation theorem for contexts

First take an old variable set $V$, a substitution $i:V\to W$ into an extended context and an independent block of $n$ fresh variables. Arrows here send variables to terms. For substitutions $\sigma:W\to Z$ and $\tau:V+n\to Z$ the condition

$$
 \sigma\circ i=\tau\circ\mathrm{wk}_n
$$

is necessary and sufficient for a common substitution $\rho:W+n\to Z$ restricting to both along weakening and the lifted $i$. Send the old $W$ variables according to $\sigma$ and the fresh block according to $\tau$. Induction on the block proves the restriction equations and pointwise uniqueness. Pasting commutes with every subsequent output substitution.

[SeparatedContexts](SeparatedContexts.agda#L44) proves this using the repository's actual term and substitution operations. [Together](SeparatedContexts.agda#L129) transports validation witnesses on each separately instantiated sealed grammar and linked discharge into the same joint substitution. Taking $i$ itself to be weakening gives two independent fresh blocks. [The control](SeparatedContexts.agda#L167) keeps the old unit computation intact but adds a test requiring two distinct fresh variables to have identical images. Each chosen image alone can be copied to the other slot. The prescribed pair cannot pass. This concerns equality of raw terms.

### A typed check against the companion calculus

[SchemaAmalgamation](../../../verification/paper1_two_regimes/companion/SchemaAmalgamation.agda#L74) imports the archived E-1 model directly. Given two payloads $A,B$ formed over the same $\Gamma$, the carrier of the context with both entries is equivalent to

$$
 \sum_{u:\Gamma.A}\sum_{v:\Gamma.B}
       (\pi_A(u)=\pi_B(v)).
$$

The agreement path is retained. The two projections and the map induced by any such pair of test substitutions are legal substitutions in that model. The mediator is pointwise unique for the *full* cone, commutes with further substitution and round-trips under exchange. This works for all 25 ordered pairs of the five entry kinds. The direction is dual to the raw description because substitutions act on assignments by evaluation.

[The typed control](../../../verification/paper1_two_regimes/companion/SchemaAmalgamation.agda#L163) adds an interval entry and a constant true face. Both choices of the Boolean dimension are possible. Letting the face depend on the new dimension itself rules out false. This is a specific mixed condition which the theorem's independent-payload premise excludes.

### Apply the test to the first sealed operation

[OwnerExtension](OwnerExtension.agda#L23) uses the [first-step semantics](FirstStep.agda#L40). Let $p:(E,e)\to(A,a)$ be a pointed projection. The old operation extends to inherited motives $P\circ p$ by computing at $p(x)$. It satisfies the old computation equation. In fact, a response to all these inherited questions exists exactly when $\prod_{x:E}(a=p(x))$ is inhabited. Apply it to the identity family based at $a$ for necessity, and use transport for sufficiency.

Extending that response coherently to **all** small motives on $E$ is equivalent to contraction of $E$ to $e$. Necessity uses the family $x\mapsto(e=x)$. Conversely a contraction gives an eliminator. Apply the eliminator once more to the family asserting agreement with the old response. Its computation rule supplies agreement also at the specified base equation.

For the original owner with a response, an external Boolean context index leaves both branches available. Even the product owner $A\times B$ still answers all inherited requests through projection. Requiring full elimination from a single point $(a,b)$ on that product succeeds exactly when $B$ contracts to $b$. For a bit, the motive inhabited on false and empty on true witnesses failure. Hiding a bit from all old requests and demanding a new eliminator that ranges over the bit are different operations.

This uses small motives in the external Agda semantics. Neither the bit nor the identity family has thereby acquired a code at the founding boundary.

## 3. From private programs to actual extensions

[LocalExtension](LocalExtension.agda#L18) works over the earlier [cumulative transition system](Commitment.agda#L20). Choose a fragment of instructions belonging to one owner. Let $v(h)$ be its view. For a local instruction $c$ require two things.

1. A positive authorization at $v(h)$ implements a legal act at $h$.
2. Its resulting view equals a function of $v(h)$ and $c$.

There is no completeness assumption, global commutation axiom or comparison map here. The first premise rules out a second, hidden veto for a certified instruction. This is stronger than decidability from the entire history. The view can be a projection onto the fields actually used by the local fragment. An owner may learn about a promise elsewhere while those fields remain unchanged. Ignoring a field requires proving that the two premises hold without it.

**Replay theorem.** Given a successful finite local run $h\xrightarrow{w}k$ and $v(j)=v(h)$, one can construct $j\xrightarrow{w}l$ with $v(l)=v(k)$. Every retained fact at $j$ survives at $l$.

Read the old run as a list of local instructions with their authorizations. Induct over that list. At equal views the same authorization is valid. The implementation produces the next legal act, and the visible update equation restores the induction hypothesis. The original retention law carries old facts through every step. The two hidden final states may differ.

[Program.after](PromiseMenu.agda#L40) applies this with $j$ the history **after** the promise. If the private mark established by the program is readable from the owner's final view, both the promise and that mark now hold at $l$. Each of two private programs can be replayed independently. This proves the requested lifts whenever the promise is invisible to that owner's validated operation. If the promise changed that view, this argument by itself says nothing.

The [two-cell example](LocalExtension.agda#L71) implements the local instructions directly. Each owner sees only its own cell. In this example both orders even reach the identical state. That stronger equality is unnecessary for replay.

## 4. Reverse the order to get comparisons at one history

A private act surviving an already issued promise and an issuer being unable to see the private act are logically separate. The second direction avoids an important symmetry problem. Once a fixed address has been sealed into history, a permutation moving it may no longer preserve that history.

Let $j_y$ already contain the receiver's mark $y$. At this history the issuer can run a local program whose retained postcondition is an order to address $z$. For any realized pair of facts assume the binding service produces a certified reversible comparison $f:X\simeq Y$ satisfying $f(x)=z$ for the fixed source mark $x$. This delivery law concerns only realized pairs. It gives no prior license to issue an order. The [module](PromiseMenu.agda#L56) builds the allowed comparisons from successful programs and the certified implementations they obtain.

Assume a matching order succeeds at each $j_y$. For two distinct marks $y,v$, suppose the issuer has the same view at $j_y$ and $j_v$. Replay the matching order for $v$ from $j_y$. It is successful there, while $y$ remains fixed. Thus at the **same starting history** $j_y$ there are two executable continuations inducing comparisons

$$
 f(x)=y,\qquad g(x)=v,\qquad v\ne y.
$$

The [marked comparison invariant](Reconciliation.agda#L42) distinguishes them. No recoding moves an address already fixed in a ledger. The two executions may produce different final histories. This establishes alternatives available from the common prefix, with no claim of simultaneous contradictory facts or two passive operations inside a single final seal.

**Information consequence.** If every matching order can run and there is no split, the issuer's view must distinguish the marks. On two positions [Alternative.verdict](PromiseMenu.agda#L114) gives a constructive alternative. Given a test of equality to the issuer's view at true, either exhibit a split at the false-mark history or construct a decoder of the mark on both views. If the views agree, replay. If they differ, the test itself decodes the bit. The decoder uses that reference view. An externally supplied equality test need not be available inside the system. [OneQuestion](PromiseMenu.agda#L151) gives an operational version when the actual validator can test the true order.

The alternative is inclusive. Seeing the mark need not prevent a split. For an equivalence-invariant application the views must be the actual inputs to validation, identified under the permitted changes of presentation. A difference in file layout or an irrelevant identifier would give no licensed operational test. The proof uses equality of the chosen views and imposes no decision procedure on arbitrary higher types. It constructs executable alternatives. Choosing an order autonomously, or deriving the first usable address, remains a separate problem.

### A counterexample with actual legal transitions

[GuardedFork](GuardedFork.agda) adds one predicate to the two-cell system. The two cells can both be filled only if their values agree.

| Order $z$ and mark $y$ | $y=0$ | $y=1$ |
|---|---|---|
| $z=0$ | Both orders succeed | No common state |
| $z=1$ | No common state | Both orders succeed |

Either value at either site can be committed first. Every first choice has a completion. Every act adds a retained fact. The test is decidable from current information and invariant under simultaneous recoding of the shared address convention. Each accepted pair admits the promised comparison. No crossed pair has a common state, even after arbitrarily many further steps. The remaining comparisons align the two marks, and one approval test reveals the private bit.

This refutes inference from separate legality, cumulative retention, nonblocking first choices and evaluation on the visible pair to independence. It also shows precisely what is forfeited. The validator can consult the other mark, and the rule uses a shared address convention. Under genuinely independent recodings with no shared convention the equality guard would need additional justification. This is a model of these operational properties, with no claim that it implements the full founding verifier.

## 5. A second selection is a different problem

### Live debt

[ResidualDebt.Payment](ResidualDebt.agda#L71) uses the production S0 acceptance record. A selected response discharges every certified live old root. Suppose its chosen witnesses are actually published and replay to derivations of every matching successor question. Then no such old root can remain underivable. Including the formerly derivable questions needs a complete old census and weakening.

Consequently every next S0 step has a live question outside the inherited set. Each paid clause must serve such a question through its actual dependency witness. This statement depends on matching the entire public judgment, including aliases, inputs and computation conditions. An incomplete match cannot certify novelty. The [production example](ResidualDebt.agda#L128) illustrates the distinction between exhausted inherited debt and the availability of open selection.

### Open selection

The [experimental open rule](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L364) checks positive gains, a cost threshold, absence of sufficient proper parts, and competition by other prime offers. Write $G_x,G_y$ for gains at the same base and $K$ for extra tests arising only from their union. For disjoint available declaration packages with cumulative tests the residual gain satisfies

$$
 G_{H+x}(y)=(G_y\setminus G_x)\cup K .
$$

When gains are disjoint, sufficiency at fixed cost survives. Primeness and the comparison with other offers can still change.

[OpenExtension](OpenExtension.agda#L18) proves a useful positive criterion directly for the open selector. Consider a still lawful atomic proposal with a complete clear census, a gain-monotone threshold and a service $q$ missing at the new basis. If $q$ alone pays its cost, and every offer supplying $q$ at no greater cost is the atom or contains it as a proper part, the atom is eligible. A dominating prime would have to supply $q$. The atom cannot strictly dominate itself, and a larger package containing a sufficient member cannot be prime. This certificate can be applied at either residual basis.

### Results on the existing 20 bounded runs

[The audit](../../../verification/paper1_two_regimes/amalgamation.mjs) reuses the fixed grammar and executable tests, reconstructs the status of offers at each reached basis and checks agreement with the recorded search. It examines unordered pairs of eligible offers at the same basis separately in each run. A basis reached by many histories counts once per run. These are experimental possibilities, without any claim that both branches became actual. Of 38,834 pairs, 32 share a declaration and were excluded from the disjoint comparison.

| Outcome for the 38,802 disjoint pairs | Count |
|---|---:|
| Each package can immediately follow the other unchanged | 34,797 |
| Both can reach the exact union by other eligible steps | 2 |
| Both can reach a common larger basis only | 14 |
| They can share a terminal test profile, with no common installed basis | 3,921 |
| They have no common terminal test profile | 68 |

Of 33,543 pairs with disjoint gains and no extra joint tests, **1,565 still lose at least one order**. The single-service certificate verifies both orders of 33,256 of the 34,797 immediate squares across the full set of disjoint pairs. The check only uses individual services already counted by the experiment.

Two failures with completely additive observations are especially informative.

* In the ordinary run, after the first repair, the section operation D1 and a four-element table F4 are both eligible. Installing D1 leaves the gain of F4 unchanged. The cheaper two-element table F2 now produces F2, F4 and F8 by sections. Its cost is three against five. It defeats F4.
* At budget eight and scale three, F2 and the package F3 plus G(1) are both eligible. Their gains are disjoint and the package gains the same services after F2. But G(1) alone can now exhibit motion using F2 in this experiment, so a sufficient proper part defeats the bundle. Motion here uses the run's supplied univalence.

The first example depends on a third option. The second depends on what a proper part can now do. Looking only at the two original offers misses both effects.

A failure can also persist all the way to the final observations. In the direct univalent run at scale three, after E and F2, each of G(1) and G(0,1) can supply its graph and the first motion test. Once the latter wins, only the graph remains new for G(1), worth three at a cost of four. The two branches have disjoint sets of terminal test profiles in this run.

## 6. What remains for Wall 1

The actual three-act archive is a separate evidential question. The companion EGR-1 audit in the sibling repository, file **atomic-m1-integrated/docs/open_s0/activation_260913/EGR-1/RESULT.md**, lines 3–28, checks four cumulative snapshots and ten earlier/later overlaps including the self-pairs. On complete shared origin every span has an identity leg. The later snapshot already realizes it. Shrinking that overlap would count old acts twice. The [first admitted equation](Sealing.md#2-three-meanings-of-private-extension) gives a real rule on supplied inputs. It does not yet supply independent owners, two callable addresses or an end-to-end delivery certificate.

The next useful witness is an **existing pair of matching successful requests in indistinguishable issuer views**. Search for one after a pair of legal private markings. Record the exact authorizations, the full view needed by their validator, the two retained postconditions and the publicly certified effect on one marked input. Equality of those views would construct the crossed request. A successful distinguishing test would locate the information responsible for the veto. Neither search requires postulating a second comparison in advance.

[Dependent substitution](Reconciliation.md#5-does-this-require-paths) still needs a separate argument before such a menu forces internal paths. The construction here supplies no autonomous activation rule through $M_{10}$.

The [delivery study](Delivery.md) examines the origin of the binding operation itself. It tests when two input positions suffice and where an independent third commitment prevents the proposed transfer.

## Reproduction

The [verification guide](../../../verification/paper1_two_regimes/README.md#independent-extension) covers the seven new local safe Agda modules, the optional typed proof against the archived E-1 tree and the finite search audit. The new typed check imports only the three specified companion sources. The separate Cubical sealing check has upstream indexed-pattern warnings and uses propositional equalities. No new Rust admission or end-to-end kernel replay is asserted.
