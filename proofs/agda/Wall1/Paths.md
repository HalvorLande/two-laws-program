# When does actualization owe a path?

Research note on [Paper 0, equivalence-invariance](../../../papers/foundations_reality.tex#L251), [commitment](../../../papers/foundations_reality.tex#L338) and [Paper 1, the activation problem](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L174).

**Equivalence-invariance and local executability alone do not force new paths.** A stronger contractual requirement can force a path. We can even detect, before adding paths, when a proposed common realization must have *distinct* paths between the same two endpoints. The result depends on what the new context must let its users do.

There are three materially different requests an actualizer might receive.

| What has to be delivered | Consequence |
|---|---|
| Select and integrate an extension without depending on its spelling | A growing discrete system suffices for some nontrivial selection laws. |
| Return a determinate member of a symmetric old orbit, with no symmetry-breaking input | The images of the alternatives must agree on that orbit. A quotient can suffice. Faithful recovery of the old choice can make the request inconsistent. |
| Execute every required change of coordinates as substitution in one public context | A path must implement each change. Two routes that act differently on one retained value force **different paths**. |

The last two demands can pull in opposite directions. A transposition prevents invariant choice of a bit. The very same transposition can require a moving loop to transmit a bit. **A mechanism that transports every input need not supply an invariant input.**

## 1. What was previously distinct?

Let $V$ contain records of realized acts and let $j:V\to B$ give their images in a public context. Distinguish three cases.

* Different spellings can already decode to the same object. The naming layer can remain discrete.
* Two endpoints can lack a known comparison. A new proof may fill that gap.
* If a retained test separates the endpoints, a proof that they coincide would contradict that test. For example, take $P:V\to\mathcal U_0$ with $u:P(a)$ and $P(b)\to\bot$. Any $Q:B\to\mathcal U_0$ admitting $P(a)\to Q(ja)$ and $Q(jb)\to P(b)$ rules out $ja=jb$. Transport $u$ through the purported path to get a contradiction.

This last obstruction only uses the two endpoint maps. In particular, a retraction of $j$ reflects equality. [DependentReplay.Old](DependentReplay.agda) proves both forms. A consistent construction can preserve both provenance records in $V$ while relating their images in $B$. The separating test then has to stay at the provenance level. If it concerns a constitutive difference which must be readable from $B$, reject the proposed identification.

A further distinction matters for a family $D:B\to\mathcal U_0$. A path $(b,0)=(b,1)$ in the total space $\sum_x D(x)$ can project to a nontrivial loop at $b$. It gives no vertical equality $0=1$ in $D(b)$. [SymmetricChoice.crossing and no-vertical](SymmetricChoice.agda) verify this example with a two-sheeted family.

## 2. A growing countermodel

[DiscreteGrowth](DiscreteGrowth.agda) instantiates [TwoRegimes](TwoRegimes.agda). Present the current carrier $A$ by any bijection to a finite table of size $n$. Observe whether $k$ distinct points can be supplied. The local offers are to do nothing, adjoin one point, or adjoin two. Costs are 0, 1 and 2, with scale 2 in open selection. A second mode has a live request for a point outside the inherited image.

The one-point extension $A\mapsto A+1$ gains the test $n+1$ and meets the live request when present. The two-point extension contains a sufficient proper part. Idling fails both tests. Thus there is a unique eligible semantic action in either mode. The inclusion and fresh point commute with every carrier bijection. Split surjective renamings of offers and probes, including duplicate spellings, preserve eligibility after decoding. No ordering of old points is needed to integrate the extension.

This works at every finite horizon, reflects all old distinctions and gives only trivial loop transport on the carriers. The model retains external isomorphisms, including permutations. It therefore handles structural variation even though the carriers are sets. It stipulates a finite-set host, the cone, tests and optional demand. It refutes the bare implication for these operational requirements. It makes no claim to model every ambition of Paper 0 or the whole founding calculus.

## 3. A positive source of identifications from selection

Suppose an input has a symmetry exchanging its two admissible answers. Write $q:2\to Y$ for the reported answers and $\sigma:Y\simeq Y$ for the induced symmetry. Require $q(\neg i)=\sigma(q(i))$. No path between $q(0)$ and $q(1)$ has been assumed.

An invariant response $y$ must satisfy $\sigma(y)=y$. Require in addition a witness that $y=q(i)$ for one old answer at the chosen chart. Then

$$
q(\neg i)=\sigma(q(i))=\sigma(y)=y=q(i).
$$

Conversely, $q(0)=q(1)$ makes $q(0)$ a supported fixed answer. On the free one-generator diagram this is necessary and sufficient for a coherent supported section. For set-valued outputs, the same conclusion holds given mere support. In higher outputs mere support yields only a truncated path in general. Additional relations can demand coherence beyond the generator.

[SymmetricChoice](SymmetricChoice.agda) proves the general comparison for prescribed local representatives on a free graph and the transitive-orbit version. For an arbitrary covered base and set fibers, `Covered.descent` says that the local values extend precisely when they agree after transport along **all** overlaps. Mere coverage suffices. The proof glues by uniqueness, with no chosen lift for each base point.

The scope of the mandate is decisive.

* If a readable old bit must survive, no such supported selection exists. Adding paths in the input alone cannot help.
* If only invariant set-valued observations must survive, mapping the two answers to a singleton is universal. No higher loop is forced.
* If an invariant offer of both, a fresh fixed answer, or a transported tag is permitted, the old alternatives can remain separate.

Equivalence of *presentations of a candidate* does not automatically make every automorphism of an input a license to identify its *different candidate answers*. Paper 0's commitment to a particular realized act makes that distinction important.

## 4. A positive source of paths from substitution

Fix two indices $x,y:B$ of a **small** public context. Suppose an accepted recoding can be used in an open dependent calculation. After receiving a family $P$ and a value at $x$, the implementation must produce a value at $y$. The caller supplies no extra method for interpreting this recoding.

$$
\mathsf{Run}(x,y)=\prod_{P:B\to\mathcal U_0} P(x)\to P(y).
$$

[DependentReplay](DependentReplay.agda) proves the following in ordinary safe intensional Agda without univalence, function extensionality or uniqueness of identity proofs.

1. A run $r$ gives a path $p=r(\lambda z.\ x=z,\mathsf{refl})$. Conversely any path gives a run by transport.
2. If $r$ commutes with family maps, $r(P,v)=\mathsf{transport}_P(p,v)$ for every client and input. Apply naturality to the map $q\mapsto\mathsf{transport}_P(q,v)$ out of the anchored family $z\mapsto(x=z)$. Evaluating any competing representation on reflexivity proves uniqueness of its path. These are pointwise equations.
3. Suppose $R(x,y)$ records legal comparisons, with unit $e_x$. Decode a path by $d(p)=\mathsf{transport}_{R(x,-)}(p,e_x)$. Give each comparison $c$ a natural run. Require two computations. Running $c$ on $R(x,-)$ from $e_x$ returns $c$. Running $e_x$ on the anchored test from reflexivity returns reflexivity. The extracted path operation $w$ then satisfies $d(w(c))=c$ by (2) and $w(d(p))=p$ by path induction. Conversely an inverse with these two laws supplies the runs. If executions compose on all clients, the extracted paths respect that product.

This yields an exact representation criterion for a reflexive relation. Taking $R$ to be structure-preserving equivalences of decoded objects gives a *local* univalence criterion for those codes. It does not generate a universe or a closed computation rule for a particular kernel. Restricting to comparisons between images of old vertices gives paths there. The inverse argument by path induction requires the comparison data throughout the relevant base.

**Where the strength enters.** The family $z\mapsto(x=z)$ is admitted. Its availability alone suffices for extraction. The universal quantifier cannot be inferred from the observation that each currently registered program comes with its own recoding method. `Equipped` has two distinct indices, a unique external comparison between any pair and coherent execution for every equipped client, including the comparison clients themselves. Unannotated replay from false to true is impossible. Thus the theorem identifies a precise cost of hiding the representation from future dependent code.

The relevant background is the [identity systems theorem](https://hott.github.io/Coq-HoTT/coqdoc-html/HoTT.Homotopy.IdentitySystems.html). A related categorical precedent is [Ahrens, Kapulkin and Shulman's universal completion into a univalent category](https://arxiv.org/abs/1303.0584). The completion problem begins after the observations to preserve and the target notion of identity have been chosen.

## 5. A finite test before adding paths

A practical question can be posed entirely on old data. Let vertices $v$ carry types $P_v$ and directed comparisons $e:s\to t$ carry equivalences $a_e:P_s\simeq P_t$. Ask for a common public base $B$, points $jv$, paths $p_e:js=jt$, one family $D$ and fixed coordinates $D(jv)\simeq P_v$ at each vertex, so that transport along $p_e$ executes $a_e$.

Choose a root $r$ and finite walks from it to all vertices, allowing edges backwards. Let $c_v:P_r\simeq P_v$ be their composite actions. Check

$$
\mathsf{Flat} \quad\Longleftrightarrow\quad
\forall e,\ \forall u:P_r,\qquad a_e(c_s u)=c_t u.
$$

[FreeComparison](FreeComparison.agda) proves the following.

* A set base forces this equation because both walks give paths with the same endpoints, and paths in a set agree. Conversely, if it holds, use a singleton base, fiber $P_r$ and coordinates $c_v$. Thus the test is exact for a common realization on a set base with flexible vertex images. It also characterizes whether **every** root value extends compatibly.
* A failed instance exhibits two specific walks and one value which distinguish their actions. In every solution their paths differ. Closing one walk by the inverse of the other produces a loop with nontrivial action. This forces a non-set base even if the endpoints have already been identified.
* `Rooted.test` terminates with a proof or counterexample given covered finite lists of edges and root values, decidable equality in target fibers and the chosen routes. Route changes preserve the answer. For disconnected finite graphs the same argument applies component by component. Gathering these data from an arbitrary presentation remains a separate problem.

For two old vertices and two links, take the labels to be identity and transposition of a bit. Starting at 0 gives 0 and 1. No set base works. With both labels identity a singleton works. Both tests compute in Agda.

There is a free solution which keeps each link as independent path data. It is universal for specified vertex and edge data, including dependent targets. In this example its base is the suspension of two points, equivalent to the circle (`Parallel.circle`). That result has an essential qualification. Two identity links and a single vertex with no links can simulate each other for the plain client. Their free bases are respectively a circle and a contractible type (`Parallel.different`). **Free completion of the presentation fails invariance under this notion of client equivalence.** Mutual simulations by finite walks with intertwining coordinates preserve existence of a set solution instead. Any stronger notion of presentation equivalence must specify which relations on walks survive.

## 6. Which space does a repeatable event require?

A swap executed twice acts trivially on a bit. Two mathematical readings of the return are possible.

* As a permutation, the swap $s$ satisfies $s^2=1$. If representation respects composition and the unit, its path $p$ must satisfy $p\cdot p=\mathsf{refl}$.
* As an occurrence with an observable effect, a second traversal can restore the bit while recording two traversals. The equation need only hold in the bit client.

[Involution](Involution.agda) proves that every loop at every point of $S^1$ satisfying the first equation is trivial. The proof uses winding number, since $2n=0$ in $\mathbb Z$ implies $n=0$. A moving flip that realizes the permutation law therefore **cannot** have the circle as its base. The small classifying space $BC_2$ of the order-two group works. Its based loop space is equivalent to the two-element type, with path composition represented by exclusive-or.

The map $S^1\to BC_2$ sending the generator to the swap pulls the two-sheeted family back to the original circle cover. Both examples pass the same motion experiment with the reader jet. These are two separately fixed [Connection.Problem](Connection.agda) instances. No substitution of bases within a payment is licensed. The outcome of the bit experiment alone does not distinguish the spaces.

### Deleting paths from an actual use

The companion project’s `atomic-m1-integrated/docs/open_s0/action_capture_v25/result.md` reports that pure Boolean actions can be captured by a pair of bits. Its `pen_common_b3/target_spec.md` treats the circle as an evaluator target with dependent elimination and computation. That target cannot serve as its own activation witness.

I tested the intervening possibility that composition and repeated adaptive use of moving bits already require paths. [Involution.Pure.Compare.adaptive](Involution.agda) takes independently supplied truth tables for the elementary actions. A program can query any finite word of actions on either bit, branch on the answer, and return a result, including a word to use later. Compare two interpreters. One transports around the composite path and reads the bit in a fixed coordinate system. The other folds the old tables. Induction on words and on clients proves identical answers for **every** such program. In particular `BitTest.same-observations` makes the circle and order-two implementations indistinguishable to this entire language.

This is a scoped deletion witness. It needs the tables, Boolean cases and ordinary finite control. It neither assumes these are present at the three acts nor verifies the companion implementation. The replacement has no path argument. Inspecting paths, reading an occurrence count, mutating shared state or passing an arbitrary dependent motive would change the contract.

### Classification by the continuations that can run

Here is a conditional reconstruction using only set-valued clients as tests. Take a small 1-type $B$ (every path space is a set), a point $b$ and a return $p:b=b$. The following premise expresses sufficiency of **one** local compatibility check.

$$
\mathsf{Local}(b,p)=
\prod_{P:B\to\mathcal U_0}
\left(\prod_y \mathsf{isSet}(P(y))\right)\to
\prod_{v:P(b)}
\left(\mathsf{transport}_P(p,v)=v\right)\to
\sum_{f:\prod_y P(y)} f(b)=v.
$$

Every supplied value passing that check must extend, with its value preserved. This is much stronger than discharge of the presently incurred burdens in Paper 0. It assumes neither connectedness of $B$ nor a presentation of its loop group.

A client recording a transition $t:X\to X$ is a set family $D$ with an injection $i:X\to D(b)$ such that transporting $i(x)$ around $p$ yields $i(t(x))$. The fiber may have other states. [LocalClassification](LocalClassification.agda) and [FiniteClocks](FiniteClocks.agda) prove these implications.

| In addition to `Local` and the 1-type bound | Forced marked carrier |
|---|---|
| $p^2=\mathsf{refl}$ and a client recording bit flip | $BC_2$ |
| A client recording integer successor | $S^1$ |
| For every $k\ge 2$, a client recording rotation by one on $k$ states | $S^1$ |
| One client recording each successive occurrence $0,1,2,\ldots$ injectively | $S^1$ |

The constructed equivalences carry the specified point and generator to $b,p$. The canonical spaces themselves admit `Local` and the relevant actions. The theorem classifies the marked space. It leaves the choice of recording data open.

**Proof.** Let $A$ be the proposed source, with canonical generator $g$ at $a$. Form $F:A\to B$ with $F(a)=b$ and $F(g)=p$, using the equation in the order-two case. The recording client makes the induced map on based loops injective. A bit separates the two loops of $BC_2$. For the circle, any nonzero winding can be reversed if needed to give $n>0$. A clock with $n+1$ states distinguishes $n$ traversals from zero. A faithful record of positive traversals suffices by the same argument.

Connectedness of the **source** spreads this injectivity to all its path spaces. Hence each fiber $P(y)=\sum_{x:A}(Fx=y)$ is a set. Indeed, equality between two lifts asks for a path in $A$ with a given image, which is unique if it exists. The element $(a,\mathsf{refl})$ passes the one local check via the path of canonical lifts along $g$. Apply `Local` to this single family. A section supplies a right inverse to $F$. Its restriction to $A$ agrees with the canonical lifts at $a$ and therefore everywhere by connectedness and sethood of the fibers. This supplies the left inverse.

The proof uses an external test family formed from $F$. It does not show that a founding grammar can already pose this test. The classification works in the metatheory. All bases and fibers above stay small. Quantification over all small families lives one universe higher. The positive Cubical constructions use the installed library's higher inductive types and univalence. The classification neither generates those rules from syntax nor bills the metatheoretic quantifier as an object-level service. For background see [Champin, Mimram and Oleon on deloopings of presented groups](https://arxiv.org/abs/2405.03264) and [Mimram and Oleon on covering types](https://arxiv.org/abs/2512.10064).

### Two limits on finite evidence

The following are mathematical controls in ordinary groupoids, separate from the Agda results.

1. **No fixed finite menu of finite permutation clients detects infinite order.** Take the least common multiple $m$ of their permutation orders. Every one factors through the cyclic group of order $m$, with the same action on every word and the same fixed values. A larger multiple works too. This comparison concerns those clients and their maps. A direct test of equality of paths would change the language.
2. **Even all finite clients do not suffice for the gluing premise.** Take the one-object groupoid of $G\times\mathbb Q$ for $G=\mathbb Z$ or $C_2$, with the marked generator in the $G$ factor. Every action on $n$ elements kills the additive rational factor. Each rational is $n!$ times another rational, and every permutation of $n$ elements raised to $n!$ acts trivially. Thus every finite client fixed at the generator has a section. The infinite client $\mathbb Q$, with the second factor acting by translation, has every value fixed at the generator and no section. The extra factor is invisible to all finite clients. The unbounded family of finite clocks in the theorem detects powers of the generator. It does not rule out hidden loops by itself.

### Commitment and the direction of history

Suppose integration carries an old return forward by a map $j$. Then any equality $p^2=\mathsf{refl}$ is preserved by $j$. A later three-state clock on the image of this same return is impossible, even if the new context has arbitrary further structure. [FiniteClocks.no-later-three](FiniteClocks.agda) proves this. A later act may introduce a different return. It cannot revoke the old equation while respecting that map.

Conversely, a cumulative record of occurrences of one **reversible** return gives the fourth row of the classification. Its initial record has a predecessor under inverse transport. That predecessor cannot be any of the forward records, since applying the return would identify $0$ with some $n+1$ (`Record.outside`). A bare extension of a natural-number history by one is therefore insufficient as the transport itself.

This is the tension with Paper 0's [account of individuation](../../../papers/foundations_reality.tex#L217). The history can remember that two acts occurred even though the current state looks unchanged. Commitment motivates retaining this information. A further argument would have to show that the same reversible comparison acts on those records. Waiting to see which observations will later become useful would violate the stated locality of selection. A present, open contract for clients is one way to settle the issue now.

## 7. Consequences for Wall 1

At the supplied three acts the registered owner has a single point. Its structural self-equivalence in the singleton interpretation cannot move any value of that owner. The [one-code model](SubstitutionObjects.agda) also closes both substitution operations. These facts remove one possible source of compulsory higher structure. They do not classify the symmetries of an independently enlarged context.

The [post-selection diagnostic](../../../verification/paper1_two_regimes/comparisons.mjs) records the first public table with at least two entries and the first graph with a positive cycle rank, allowing simultaneous publication. With unmarked tables a transposition witnesses two different actions on an entry. With every entry fixed pointwise this witness disappears. The diagnostic leaves eligibility unchanged.

| Existing run | Table first, then cycle | Cycle first, then table | Simultaneous | Table only | Neither |
|---|---:|---:|---:|---:|---:|
| `prefixes-only` | 0 | 0 | 0 | 0 | 2 |
| `ordinary` | 0 | 0 | 0 | 39,312 | 0 |
| `full-budget-5` | 1,097,208 | 742,464 | 0 | 0 | 0 |
| `cost-8-scale-3` | 196 | 0 | 39 | 0 | 0 |

There are no cycle-only histories in these four unmarked runs. These are counts of maximal histories, with no probability measure. In `ordinary` there are no graph offers. In `full-budget-5` a graph can precede this particular symmetry. The tests establish neither an autonomous path trigger nor a chronology. A marked table can still admit other kinds of comparisons between different presentations.

### A candidate activation clause and its failure conditions

**When a present public use requires a recoding to act as substitution on an open dependent client, retain the original endpoints, the comparison, the computation on the same client and the equations on comparison traces. Activate debt only with a certificate that no equivalent old implementation supplies that contract.**

An executable partial audit would proceed as follows.

1. Determine whether the required output is an invariant observation, a supported choice, or transmission of a supplied value. Check any old distinctions that must still be readable. A contradictory demand is not payable debt.
2. Identify which changes of coordinates are admissible for the marked structure. Verify their equations and that the client really requires internal substitution. If carrying an explicit action or retaining provenance separately is permitted, test those implementations too.
3. For a finite connected diagram with the stated data, run `Rooted.test`. Success constructs a set solution to that particular representation problem. Failure forces distinct paths in any solution. It supplies an old-basis obstruction **only** with a proof that the old admissible bases are sets, or a stronger obstruction appropriate to the actual basis. A failure of coverage or a missing implementation certificate leaves the status pending.
4. Check that the proposed extension realizes the same endpoints, actions and relations. Test its cost, proper parts and alternatives independently. A positive motion computation is also compatible with an already available payment.

In the current [production compiler](../LawV2/KanAndUnivalenceInternalizationV3.agda#L110), the essential use and non-internalization flags for equivalence invariance are inputs. The criterion above separates two proofs those flags would need. It does not infer a global univalence operation from one pair of paths.

**The unresolved test concerns the first open dependent consumer.** The deletion experiment succeeds for the adaptive Boolean language above. To go further, keep the published computations fixed and exhibit a client for which every externally equipped implementation fails. If that use requires an internal comparison, check whether two successive uses must equal idle on the comparison itself. A bit flip, a three-state rotation and an occurrence record separate increasingly strong possibilities. Only a requirement licensed before the extension counts. No clause proved here regenerates the blind founding-to-$M_{10}$ sequence.

## Reproduction

From the repository root run `./verification/paper1_two_regimes/verify.ps1`. The runner checks the production modules, the [Wall 1 modules](README.md), the generated replay, the independent census and the comparison diagnostic. Run `node verification/paper1_two_regimes/comparisons.mjs --json` for the joint histograms. See [the verification guide](../../../verification/paper1_two_regimes/README.md) for tool versions and the optional pinned-source check.
