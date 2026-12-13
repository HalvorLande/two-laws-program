# When does preservation force delivery?

**A receiver with two available positions can be forced to carry a record into its unshared position. A receiver with an independent commitment already there can veto the same delivery.** The difference is whether the previous record must be readable from those two positions alone.

This follows [independent extension after a promise](Amalgamation.md). That investigation assumed a delivery operation satisfying $f(x)=z$. Here we derive an operation from a smaller readback requirement, determine where the value $z$ comes from and test how much of the construction is present at the founding boundary.

## 1. The two-position theorem

Consider two overlapping local descriptions $(i,j)$ and $(j,k)$. An old use has independent inputs $x,y$ of the same type $A$. A receiver will present some $(u,v)$ in its own two positions. What would it take for a client to continue working there?

* The shared occurrence keeps its value, so $u=y$.
* The old client must still be able to obtain $x$. It gets the receiving pair alone. Write $d_A(u,v)$ for its answer.
* This readback works at an open value type and commutes with substitution. For the model below this means
  $d_B(h(u),h(v))=h(d_A(u,v))$ for all maps $h:A\to B$.

There is no target address argument, forward operation, assumption of reversibility or request for a particular permutation. Readback is the only new interface obligation. Whether any actual client has this obligation is a separate source question.

**Theorem.** If the two equations have a solution on the generic pair of different variables, the readback has to be the second projection. For every $A,x,y$ there is then exactly one answer,

$$
               F_A(x,y)=(y,x).
$$

**Proof.** Evaluate $d$ on the two formal variables $i,j$. It returns one of the two. Substitute arbitrary values for them. If it returns $i$, it always selects the first receiving coordinate. The shared-occurrence and recovery equations at the generic input would then give $i=j$. Consequently it returns $j$ and always selects the second coordinate. The required equations force $u=y$ and $v=x$. The two projections implement this solution and applying the operation twice gives the identity. In particular the forward action commutes with substitution even though this was imposed only on readback.

[SlotDelivery.Request](SlotDelivery.agda#L85) checks existence, uniqueness, independent variation and reversibility. Varying $x$ with $y$ fixed changes precisely the second output. The destination is determined by the still available position. The value is supplied by the old use. The two generic variables live in the metatheory. No closed Boolean code has been introduced in the founding universe.

[Slots](SlotDelivery.agda#L15) gives the general calculation. A substitution-uniform operation $A^I\to A^J$ is precomposition with a function $s:J\to I$. Evaluate the operation on the identity tuple in $I^I$ and substitute. If uniform readback recovers the generic input, the chosen positions satisfy $s\circ t=\mathrm{id}_I$ for some $t:I\to J$. Each old position therefore needs a recoverable representative.

### Is substitution uniformity justified?

[SeedReadback](SeedReadback.agda#L26) proves it by induction for a specific language of old clients. They may project either seed, form a constant return, apply the authorized unit computation at the point with a constant small motive, and substitute two client results into another client. The computation equation suffices, including for an opaque implementation. Both the inherited constant return and the published rule give the same forced action on this fragment. This does not classify all possible kernel terms or every admissible future observation.

There is a sharp failure under mere permutation invariance. [ThirdChoice](ThirdChoice.agda#L214) proves that on **three** values there are exactly two everywhere injective updates keeping the shared value first and commuting with all permutations.

| Rule | Answer when $x\ne y$ | Three consecutive transfers |
|---|---|---|
| Exchange | $(y,x)$ | $(y,x)$ |
| Take the unused value | $(y,z)$ for the unique remaining $z$ | $(x,y)$ |

Both fix repeated values. The second has an inverse and drops no information. A substitution fixing $x,y$ and merging the unused value into $x$ contradicts its forward and inverse readback equations. Thus a restriction to equivalences would lose an essential premise. The proof of the two-position theorem only needs substitutions out of the generic pair.

## 2. What if all local commitments are already fixed?

Take the incoming pair $(x,y)$ and a previously committed receiving pair $(y,z)$. [OccupiedSlots.Existing](OccupiedSlots.agda#L79) shows that the two-position contract holds **if and only if $z=x$**. In particular one fixed pair $(y,z)$ cannot recover two independently varying values of $x$. This last obstruction requires no naturality.

For independent realized commitments the faithful joint record is $(x,y,z)$. [Joint](OccupiedSlots.agda#L15) proves the pullback property for the two views. Every storage system that can retain all compatible pairs contains a recoverable copy of this triple. When the two views jointly distinguish all stored states the storage system is isomorphic to the triple. There is no general reason for a free seal to erase one of the three entries.

Even at a vacant destination, the readback condition is substantive. [Extra](SlotDelivery.agda#L146) stores $x$ in an additional field and exposes $(y,y)$. It is substitution-uniform and lossless in its full state. No independent visible second input is forced. [Descend](OccupiedSlots.agda#L95) gives a test for when extra state can be eliminated. If each visible pair has an executable preparation, an old read factors through that pair exactly when it is constant across states with that same visible pair.

There is a parallel obstruction for **identifying** positions. With genuine shared origins $C$ and private complements $L,R$, form the free union

$$
   (C+L)\ \longrightarrow\ C+(L+R)\ \longleftarrow\ (C+R).
$$

[FreeOverlap](FreeOverlap.agda#L49) proves the universal property, preservation of owner-specific observations and [executable local clients](FreeOverlap.agda#L178). A contact forced in every faithful realization is exactly an old shared origin. In the free union a private point has no recipient at all. Even allowing its proposed recipient to depend on the realization does not help. [One provenance predicate](FreeOverlap.agda#L288) can already exclude all new identifications. The existence of such evidence gives no decision procedure or automatic right to publish it.

These results put the two-position theorem in context. It concerns re-expression of an old open use at a receiver with a free output. A request to amalgamate two independently populated contexts has a different universal solution.

## 3. When two paths of execution disagree

Take the three local descriptions

$$
            A=(i,j),\qquad B=(j,k),\qquad C=(k,i).
$$

Equip each directed edge around the triangle with the readback requirement of §1. Each edge may use its own implementation. Allow composition and inverse traversal of these reversible uses. The old pair is an ordered, reusable input. Within each edge its one shared coordinate remains unchanged.

| Route | Starting pair at $A$ | Result |
|---|---|---|
| $A\to B$ | $(x,y)$ | $(y,x)$ at $B$ |
| $A\to C\to B$ | $(x,y)$ | $(x,y)$ at $B$ |
| $A\to B\to C\to A$ | $(x,y)$ | $(y,x)$ at $A$ |

For $x\ne y$, testing just the first position at $B$ distinguishes the two routes. [SlotRoutes](SlotRoutes.agda#L33) proves this for every solution of the three contracts. The route data suffice to recover the entire old input. A single decoder of the old first value that forgets the route can work on all inputs only when every two values of the carrier are equal.

**The indirect route fails the direct edge's shared-coordinate equation on a distinct pair.** These are two programs between the same endpoints. They cannot both realize one fixed identification of $j$. If every route must preserve the named endpoint overlap, the indirect one is excluded. Requiring all three agreements simultaneously in one history forces $x=y$. The moving return concerns a space of available uses.

[SnapshotExchange](SnapshotExchange.agda#L40) derives two distinct retained facts from two successive nonempty strict traces. The first new fact holds at the intermediate state and the second does not. Both hold at the final state. This supplies distinguishable evidence without assuming a bit, access to a saved snapshot or an inverse history step. The selected witnesses need not be canonical. [FromHistory](SlotRoutes.agda#L118) requires a common public export preserving that distinction before applying the route result to them.

A simpler way to obtain two composite programs uses one reversible copy operation and active exchange of two reusable arguments. [Programs](SnapshotExchange.agda#L115) proves the split and checks when admission actually permits it. Relabeling the two ports together with the endpoint test need not create any new operation. Symmetric observations cannot detect active exchange either.

## 4. Deriving a recipient directly from public observations

A second calculation avoids assuming that the record is a tuple of two variables. Let $a:X\to K$ and $b:Y\to K$ be joint outcomes of tests already shared on an overlap. A receiver is required to realize the source reading through an actual local row $y$, so $b(y)=a(x)$. There is no supplied row map.

[PublicProfiles](PublicProfiles.agda#L28) proves an exact finite criterion. Suppose the receiver's rows have a covered finite catalog, and equality of the compared readings is decidable. Then a delivery on every input exists exactly when every forbidden joint outcome of the receiver is absent on the source.

$$
 \forall k,\quad (\forall y,\ b(y)\ne k)
                  \ \Longrightarrow\ (\forall x,\ a(x)\ne k).
$$

Search the receiver's rows for the source reading. A failed search exhibits a violated constraint. The converse follows by applying the old prohibition to the delivered row. If extra answers are determined by the receiver's key, preserving its conditional claims “key $k$ implies answer $v$” makes that same row work for every such answer. This does not require enumerating the possible answer types.

If each side separates rows and the constraints transfer both ways, the two independently found maps are inverse. The action is pointwise unique and commutes with recodings respecting the readings. With the **same** separating key on every edge, direct and indirect delivery always agree. To obtain motion one must change which observations are common along the route, or weaken separation.

The direction of the constraint matters. The recipient's negative claims must bind the source values brought onto this particular interface. A past failure to find a row is insufficient. Even a certified denial on an old domain needs evidence that it applies to the incoming data. [Joint.inherited](PublicProfiles.agda#L107) gives one sufficient condition. The claim remains valid on a joint domain that contains those inputs.

### An exact test on three partial contexts

[OverlapCycle](OverlapCycle.agda#L40) lets each edge use a different shared reading. For injective readings and matching ranges it derives the three reversible comparisons. At a chosen starting row, the following are equivalent.

1. A triple of local rows with that starting value agrees on every shared reading.
2. The direct and indirect routes agree there.
3. The elementary return fixes that value.
4. Every finite walk of matching readings returning to the starting site fixes it.

If a triple exists, injectivity forces each step to go to its specified coordinate. Conversely follow the three edges once. A fixed return closes the triple. A [single faithful common chart](OverlapCycle.agda#L194) identifying every matched pair exists exactly when *every* starting row extends this way.

[RecordTriangle](RecordTriangle.agda#L24) supplies a sharp example. Each site offers the two ways of assigning two distinct retained records to its two slots, using each record once. No inter-site map is supplied. Matching by equality of the common slot uniquely determines the next row. Three slots cannot simultaneously take only those two values with unequal values on every pair. Every active input moves. Allowing both records to be copied freely into either position makes the overlap ambiguous. Adding a separate idle row gives a globally consistent record alongside the two moving uses. That idle row is a control on the model, with no claim that it is part of the founding signature.

This finite example and §3 reach the same active behavior by different premises. Here the allowed rows are restricted in advance. In §3 the full pair domain includes repeated inputs and the readback rule forces the action. Preserving available operations and actualizing incompatible joint facts must be distinguished, as in the companion book's formal appendix A, lines 784–811.

## 5. What the founding implementation actually does

[Paper 1](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L183) supplies one owner and its point. The actual source archive has one frame with a section request and a linked computation request. The native probe uses the ambient kernel and the separate experimental UPA-1 checker. It restores the authenticated package, replays its origin and reopens the published interface. It never registers a new rule.

In $\Gamma=(A:\mathcal U_0,b:A,c:A)$ make two constant-motive calls with seeds $b,c$. The ordinary B3 return uses $\lambda u.\,b$ or $\lambda u.\,c$. The UPA-1 call uses the admitted head and its authenticated computation equation. The [probe](../../../verification/paper1_two_regimes/companion/open-seeds.rs#L34) checks each substituted judgment with its original authority.

| Substitution family | Maps | Calls per checker | Wrong-position claims accepted |
|---|---:|---:|---:|
| Identity and exchange in $\Gamma$ | 2 | 4 | 0 |
| Duplicate one seed or close both at Unit | 3 | 6 | 6 |
| Ordered pairs from $\Delta=(A:\mathcal U_0,b:A,c:A,d:A)$ | 6 | 12 | 0 |
| **Total** | **11** | **22** | **6** |

In the three collapse cases the opposite occurrence gives the same value. The experimental checker also verified all 22 predicate transports. Across the twelve three-variable calls the 18 pairs with the same coordinate have identical complete receipts. The 48 pairs at different coordinates have different native, computation and transport conclusions. The native kernel rejects conversion of distinct variables. It does not derive their internal disequality.

The six embeddings live in **one common open context**. They are compatible restrictions of that context. They do not impose the two-position readback condition, force an actual triangle of independent owners, or exhaust the input domain with two distinct records. Duplicating a variable is legal. The probe therefore confirms both usable argument positions and the collapse control.

There is also a direct limitation. In the external semantics of the full small-motive response, the original pointed owner contracts. [SeedReadback.Owner](SeedReadback.agda#L86) proves equality of the two routes on that owner. A different supplied carrier can support distinguishable values. Reification of historical evidence as such a carrier would require its own authorized use. No universe code for the space of all records, tests or substitutions is inferred here.

## 6. Independent checks and the remaining question

[The finite diagnostic](../../../verification/paper1_two_regimes/delivery.mjs) enumerates triangles and squares with one to four rows per site. Each column of the local table is bijective onto its edge's keys. Row names are normalized by the incoming key. The program derives transfers by matching, separately enumerates 85,930,522 assignments and checks the fixed-return criterion in all 347,138 systems. Independent relabelings of each shared edge preserve the resulting cycle type.

Of those systems, 332,472 have a moving return. In 202,356 there is also at least one globally consistent assignment. In the named-idle subset with three rows on a triangle, four of the eight systems move the other two rows. Two rows with one fixed anchor cannot exhibit motion. These are counts in a stipulated finite class. The local tables contain correlations, and the counts are neither probabilities nor evidence of autonomous selection.

A separate enumeration tests 331,997 lossless two-position updates on carriers of sizes one through four. At size three, two updates survive the permutation test and one survives all endomorphisms. The [verification guide](../../../verification/paper1_two_regimes/README.md#delivery-and-shared-observations) gives reproduction instructions.

### Consequence for Wall 1

The construction gives a source of binding delivery without a named target, provided a generic old input must be recoverable from the recipient's own two visible positions. Once different inputs and executable route composition are present, this can force different comparisons. The [existing path argument](Reconciliation.md#5-does-this-require-paths) still requires the comparisons to act by natural dependent substitution. The [fixed jet and debt certificate](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L351) remain further obligations.

**The next decisive test is whether a real old use requires receiver-only readback.** Trace a client that must replay a previously committed answer after the original context is unavailable. Identify the exact surviving public fields. Give two consistent implementations with the same receiver view and different old answers, or prove such a pair impossible and construct readback. Test whether the use really needs a new route once existing projections, ordinary substitution and an extra retained field are allowed. A requirement for the old answer to survive somewhere in history is too weak.

The native constant-return control makes the question more precise. Even if the operation is needed, its effect on these inputs is already realizable. A new Law 1 debt needs a further indispensable use going beyond this available implementation.

[The receiver investigation](Receiver.md) carries out this test. It checks a smaller executable context for the dependent application, finds two typed substitutions with identical remaining fields after a further deletion, and proves when such a pair forces a designated position to carry the old value.
