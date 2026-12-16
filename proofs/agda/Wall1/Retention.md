# What must survive a change of context?

**15 December 2026 · [Paper 1, Technical Postscript 3z.1–3z.6](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=43)**

**Main result.** [One positive equation](#6-one-positive-obligation-suffices-under-a-weaker-protocol) on a chosen Unit reply can force arbitrarily many distinguishable records. If the equation holds on the generic reply, test it once on the point. Either the point works throughout or every live history requires its exact reply. This conclusion requires the receiver to deliver a value from the record before seeing the verifier's separate reference. A separate comparison that succeeds on the first history and fails on the second forces arbitrarily many distinctions if the same client can repeatedly change its reference alone. With arbitrary live reference changes it separates all hidden values. When the whole comparison moves together, one bit suffices. This resolves the mathematical question about the two histories in [EndpointCapacity](EndpointCapacity.md). The [audit of the registered rules](../../../verification/paper1_two_regimes/companion/retention-audit.md) found no requirement that the distinction be lost at a boundary where the same answer is still owed.

## 1. Fix the order of choices

Take $u=S(\star,\star)$, $x=T(\star,\star)$ and $y=T(u,u)$. Choose a direct program $h:x\leadsto y$ while the operations are open. A direct move transports $d:Q(x)$ to $Q(y)$ using conversion, composition and dependent Unit elimination. Set the old mark to the point, $T$ constantly to the point, $S$ constantly to $v$, $Q$ constantly to Unit and $d=\star$. Both endpoint indices are now literally $\star$. [FixedIndices](FixedIndices.agda) proves that the **actual reply** is $H(v)$, with $H(w)$ nonpoint for every choice of $h$. In particular the single call with motive $Q(T(-,-))$ on the diagonal gives $L(v)=R(\star,v)$.

Terms use the public variable $w$, the point and $R(a,t)$ with only $R(a,\star)\simeq a$ and congruence. Call a term live if it does not convert to the point. Write $a[t]$ for replacing $w$ in $a$ by $t$. Distinguish three contracts.

1. A fresh inhabitant at the final indices may simply use $d$. The choice is later.
2. A reader of an earlier answer may owe just the outcomes of certain tests. We count states of a record when it is the only input carrying information about the history to this reader.
3. A client may owe the actual Unit reply of $h$ up to conversion. We also study which records allow a client to construct that expression inside this grammar. This does not require equality of derivation objects.

## 2. The two substitution actions

[UnitFactors](UnitFactors.agda) represents live normal forms by $w$, $R(\star,b)$ and $R(a,b)$ with live $a,b$. Grafting creates no redex when the input is live. It adds right-branch lengths, admits cancellation on both sides, and gives a common live instance exactly when one outer term is a substitution instance of the other. The proof descends a common right branch and cancels the shorter shared suffix.

For equality and for direct transfer, written here as a relation $P$, the following hold.

| Which parameter varies? | Equivalence | Key argument |
|---|---|---|
| The old name | $P(a[t],b[t])\iff P(a,b)$ for live $t$ | [LinkedTransfer](LinkedTransfer.agda) lifts paths through pruning. If the variable is inaccessible by following left edges, substitution incurs an extra right turn before reaching any copy of $t$. |
| The shared expression | $P(H(a),H(b))\iff P(a,b)$ for live $H$ | [AnswerChannel](AnswerChannel.agda) restricts a skip into the base to the matching source base. A retained root can use its right child. |

The first equivalence covers reindexing a whole old question. If the only varying parameter is that reindexing, all live substitutions give the original answers. A point substitution collapses both terms. The second equivalence lets us test the information in a previously returned expression. These are statements about equality and the existence of a move.

### One test with a separate reference

Let $A(r,w)=B(r,w)$ be any comparison in this grammar, with arbitrarily many occurrences of each parameter. [MixedQuery](MixedQuery.agda) proves that two inequivalent live solutions in $r$ force the equation at every $r$, including the point. An equation with one live solution may hold at the point as well.

Suppose a comparison accepts $H(w)$ and rejects $H(L(w))$. Keep the input slot $r$ free and rebind only its reference $w$ to $t$. Simultaneously moving both arguments proves a hit on $H(t)$ and preserves the miss on $H(L(t))$ for live $t$. By the preceding dichotomy and cancellation, for live $t,v$,

$$
 A(H(v),t)\simeq B(H(v),t)\quad\Longleftrightarrow\quad v\simeq t.
$$

[ReboundCheck](ReboundCheck.agda) proves this for all earlier programs in `Program.Client`. The point has a constant row over live references, which also separates it from any live input. The concrete test $R(r,\star)\simeq H(w)$ is `Program.Example`. The general `Witness` theorem applies to any live accepted $p$ and any rejected $q$ on the family $p[v]$.

For the simplest comparison the first three rows are as follows. The diagonal follows from ordinary substitution. The **right to ask about the off-diagonal entries** is additional.

| Supplied value | Reference $w$ | Reference $L(w)$ | Reference $L^2(w)$ |
|---|---|---|---|
| $H(w)$ | Yes | No | No |
| $H(L(w))$ | No | Yes | No |
| $H(L^2(w))$ | No | No | Yes |

It suffices for an unbounded lower bound to iterate the one reference change $w\mapsto L(w)$. No arbitrary menu is needed. One must still justify the right to take the two arguments from different instances.

## 3. Exact records for calibrated questions

A later question supplies $(s,t)$ and asks whether $R(H(v[s]),\star)\simeq H(q[t])$ at fixed live $q$. [RetentionView](RetentionView.agda) proves the reduction to $v[s]\simeq q[t]$, and the more general record theorem for any collection of changes $s$ and targets. A history is visible when some question with live $s$ accepts it. Every such question identifies at most one history. All invisible histories agree because questions with $s\simeq\star$ are constant. Any sound and complete implementation must separate the visible singletons. For decidable visibility, `Policy.Decide` constructs a minimal record and proves both directions of correctness.

Write $a\preceq b$ when $a[k]\simeq b$ for some live $k$. The table gives the exact classes on all histories. Give each indicated history its own record and group any remaining ones together.

| Permitted pair | Visible live inputs | Point visible | Number of states |
|---|---|---|---|
| $(t,t)$ | $q$ | No | 2 |
| $(s,w)$ | $v\preceq q$ | No | Number of prefixes plus 1 |
| $(w,t)$ | $q\preceq v$ | Yes | Infinite |
| $(s,t)$ independently | Comparable with $q$ | Yes | Infinite |

[PrefixRecord](PrefixRecord.agda) decides all four cases. To save a prefix, descend $d(v)$ right edges in $q$ and verify that grafting the remaining suffix into $v$ gives $q$. The position determines the only successful substitution. Counting one failure state gives at most $d(q)+2$ states. `lower` and `attained` prove sharpness for $q=L^n(w)$. The bound counts states, without bounding the amount of computation used by the sender or reader.

## 4. Equality queries and direct evidence queries

[AdaptiveChecks](AdaptiveChecks.agda) proves that $k$ adaptive equality questions distinguish at most $k+1$ live replies. At a nonuniversal question at most one live reply takes the positive branch. Including the point, the sharp bound is $k+1$ for $k=0,1$ and $k+2$ thereafter. Fixed questions $R(L(r),r_i)\simeq R(L(r_i),r)$ attain it on distinct live $r_i$ and the point. The point passes every comparison. Each tested live reply passes exactly one.

[BitRequests](BitRequests.agda) gives a different exact answer for direct evidence. Encode a bit string $b$ as a right branch ending in $w$, with successive left children $w$ for one and $\star$ for zero. Call this $B(b)$. Pruning realizes precisely coordinatewise order. Hence the $k$ moves from $B(e_i)$ to $B(b)$ read all $k$ bits. [AnswerChannel](AnswerChannel.agda) transports the construction through every chosen $H$. Its `Chosen.Menu.lower` permits even an encoder inspecting the entire original vector and requires correctness only at those realized histories. Exactly $2^k$ states suffice and are necessary in the worst case. This bound concerns deciding existence of direct evidence, without assuming a right to obtain a particular proof or a public decision procedure.

## 5. Exact replay by a Unit expression

Allow a list of available fields $C_i(v)$ where each $C_i$ is a unary Unit expression. The client can use those fields repeatedly, fixed terms in $w$, and $R$. It chooses a finite expression before $v$ arrives. It has no operation for inspecting syntax. The following three quantifier orders give distinct tests.

* **A specified program.** [RetainedField](RetainedField.agda) proves a proposed recipe can be checked just at $\star$ and $w$. At the point every fixed term it uses must reduce to $\star$. At $w$ the recipe must generate $H(w)$ from the normalized fields and the point by $R$. Substitution gives sufficiency for all $v$. [FieldDecision](FieldDecision.agda) decides existence for a finite record by searching for an exact field or recursively building the children of the requested normal form. With one field $C$, the criterion is right divisibility $H(w)\simeq A[C(w)]$. For $L(w)$ the only choices are $w$ and $L(w)$ up to conversion.
* **Some program chosen with the record format known.** [FixedCall](FixedCall.agda) locates an actual elimination with scrutinee convertible to $u$. [ReplyGrammar](ReplyGrammar.agda) then characterizes the generic replies. Follow the left branch to its end. It must reach the point and pass a node with right child exactly $w$. For the converse, use the essential elimination at that node, adding all other calls with constant motives before or after it. `Record.extract` and `Record.choose` show that a usable record must already have one field equal to the raw input or to a possible reply, and this suffices. Even an arbitrary family of copies of $R(v,v)$ cannot deliver any chosen program by these recipes, despite supporting all the comparisons above.
* **Every program, with the recipe allowed to depend on it.** [UniversalFields](UniversalFields.agda) proves that a fixed finite list works exactly when some field already equals the input up to conversion. For $n$ fields consider $n+1$ replies $R(L^{i+1}(w),w)$, $0\le i\le n$. If no field equals $w$, each distinct tree must be copied whole from a field. The contradiction uses only these $n+1$ programs.

The last conclusion would fail for an infinite catalogue containing every reply, or with a decoder allowed to read the syntax of the record. The field holding $v$ has no uniform bound on term size.

## 6. One positive obligation suffices under a weaker protocol

[PositiveReplay](PositiveReplay.agda) removes two assumptions from the lower bound. There is no promise to return a negative decision, and the verifier checks an output only with its own history. Let $E(r,w)$ be a comparison in the reply $r$ and public reference $w$. Assume $E(H(w),w)$. This is a positive open equation. Write $E(r,t)$ for moving the reference to $t$ while leaving the input slot available.

* If $E(\star,w)$ holds, substitution gives $E(\star,t)$ for all $t$. The point passes without a record.
* Otherwise at every live $t$ the only possible output up to conversion is $H(t)$. The point still fails by reflection. A second inequivalent live solution would force the equation at the point. `Law.Strict.exact` proves the result for arbitrary returned expressions. The failed point comparison is a fact used in the proof. It need never be submitted as a public request.
* `Bundle.classify` extends this dichotomy to every finite bundle of such equations on the same reply. If a single point strategy cannot serve the whole bundle, one equation already enforces exactness on live inputs.

For $m$ histories $t=L^i(w)$, if the receiver chooses its **value before seeing the verifier's reference** from only the saved state, $m$ successful positive checks require at least $m$ states in the second case. `Law.Strict.finite` allows arbitrary encoders and decoders and needs no demands at other inputs. For a uniform expression, `generic-only` proves that satisfying the open equation at $w$ forces the same reply by substitution even at the point.

The timing and the available data are essential. The verifier may know $t$ beforehand, provided the receiver has no access to it beyond the record. If the receiver also knows $t$, `Law.echo` computes $H(t)$ without the record. If the equation has no reference and uses only the reply, the point and $R$, then `blind` shows that returning the point always succeeds. The example $R(r,\star)\simeq H(w)$ rejects the point, but puts the answer directly into the goal. It would be circular to infer a public right to this particular goal from the chosen implementation alone.

### First test for an actual family

1. Locate an equation fixed by the original manifest on a common Unit reply. Check the open equation and substitute the point for the reply alone. If all the equations admit the point, this test imposes no retention cost.
2. If one rejects it, trace the receiver's actual inputs, including any expected type, maps and caller arguments. Can it compute the reply before the verifier supplies its independent data? Try the field decision procedure on accessible unary Unit fields. Other licensed operations still need their own checks.
3. Only then test whether an independently mandated loss identifies two covered histories. If it does, show why reissuing a fresh inhabitant or supplying an alternative contextual return cannot discharge the obligation. A separate right to ask questions across histories is unnecessary for this route.

## 7. Independent controls and public scope

[The finite implementation](../../../verification/paper1_two_regimes/retention.mjs) uses 122 normal forms with at most four $R$ nodes. The record counts below restrict both the histories and the allowed changes to this set. Composite outputs may be larger.

| Reference | Together | Hidden only | Reference only | Independently |
|---|---:|---:|---:|---:|
| $w$ | 2 | 2 | 122 | 122 |
| $L(w)$ | 2 | 3 | 33 | 34 |
| $L^2(w)$ | 2 | 4 | 11 | 13 |
| $L^3(w)$ | 2 | 5 | 5 | 8 |
| $L^4(w)$ | 2 | 6 | 3 | 7 |

* Both orders of substitution preserve and reflect pruning in 1,800,964 trials each. Of 14,641 ordered live pairs, 457 admit a common live instance.
* For 225 normalized expressions in two variables of at most three $R$ nodes, 50,625 ordered equations give 225 universal, 44,496 empty, 3,536 point only, 2,284 singleton live only and 84 singleton live plus point.
* Of those equations, 345 hold at $r=L(w)$. Of these, 231 admit the point and 114 force the chosen reply on live inputs. The control rebinds the reference for each of 121 live values, checks the known reply and tests the resulting classification in 41,745 cases.
* The 121 live outputs have 289 unary factorizations. Replaying each at every input gives 35,258 matches. Six fixed direct queries give all 64 rows.

The [pinned native experiment](../../../verification/paper1_two_regimes/companion/retention.md) issued three instances and ran 27 fresh receivers. The world and endpoint files coincide across all histories. The single comparison bit permits replay of the original pair and fails on the third. A typed map, hidden term, returned term, typing proof, constructor instance or exact transport goal each suffices in this family. The [rule audit](../../../verification/paper1_two_regimes/companion/retention-audit.md) distinguishes a rule for a shared section under specified maps from a later promise to answer using only the endpoint record. The experiment tests the former kind of substitution on a supplied term. It creates no new registered debt.

Run `./verification/paper1_two_regimes/verify.ps1` from the repository root. The fifteen linked modules added for this comparison also passed individual `--no-libraries --safe --without-K --ignore-interfaces` checks. For the separate Rust run, see the [pinned instructions](../../../verification/paper1_two_regimes/companion/retention.md#reproduce).

The [founding computation audit](PositiveUse.md) performs the positive test. The method remains available at the constructor, and the two earlier histories concern calls away from the constructor. The follow-up also recovers the input while allowing the generic program to vary.

## Alternative if only comparison rights survive

Find an actual registered premise with two ports, one for an earlier section and one for an independently changeable reference. Identify the rule that demands an off-diagonal pairing, then inspect every retained field, including information supplied with the goal. A single repeatable reference change would suffice for the unbounded result. If every permitted question factors through the retained record, exhibit that factorization. If a genuine merge remains, test a contextual return at the same boundary. A failure of these Unit recipes alone does not establish generic public use, rule out other licensed implementations or force universal CL5.
