# What survives a public substitution?

**15 December 2026 · [Paper 1, Technical Postscript 3g–3i](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=24) · [Previous investigation](Continuation.md)**

The strongest result uses a single open Unit variable. A verifier required to check a particular later family of constructor equations must distinguish every original selector expression. This holds even when the verifier only judges proposed answers. The conclusion is conditional on **splitting delivery**. Publishing an elimination rule, checking an instance and promising to answer questions about that instance after the issuer disappears are three different acts.

## 1. What can already vary?

[FoundingSubstitution](FoundingSubstitution.agda) works in the posed context of [EssentialUse.B3](EssentialUse.agda). Inversion at the original declarations fixes the family and the proposed section. There are two possible images for the datum, $b$ and $f(\star)$. Both substitutions are idempotent there. With $n$ fresh variables of the same fiber, `all-maps` classifies all substitutions back into the original context by $n+1$ independent syntactic choices, counting the image of $b$ itself. The classification is on declared indices. `Reading.erase` and `necessary` make collapse of the two answers equivalent to the linked computation law. `unique-use` extends agreement of linked responses at fixed data to every owner argument. Changing the datum between calls can transmit externally supplied bits.

[IndependentSlots](IndependentSlots.agda) gives a sufficient set of local rules for the [command example](OrbitVariables.agda). A single slot can be weakened at either end, sequenced, then filled from the front by $g$ or $g^2$. Filling acts on a sequence componentwise, cancels a fresh front position and commutes with a fresh last position. The unused last position on a closed term is vacuous. Equations need only hold on execution. These rules give arbitrary independent assignments and all the earlier programs with a late reference. Appending $gqgg$ complements an answer. A separate delivery contract is needed in `Generate.transfer`.

The synchronized control admits every variable renaming, both values for each individual variable and no mixed input. With fixed reference and start its exact minimum for the single reading is four records at every positive arity. Independent choices yield $2^{2^n}$. Renaming and one-slot variability alone therefore cannot justify independence. The four-state score by itself asks for neither protocol.

## 2. A representation and minimality theorem at Unit

Fix a neutral $z:1$. The source seeds are $\star,z,S_i(u,v)$ for $n$ contextual premises $S_i:[1,1]1$. The response is the open result of the constructor equation for the seed. We ask when two seeds may share a record before the substitutions arrive. Require that a collision remain safe under each permitted continuation and that terminal records distinguish the two open labels. Nothing here introduces a Boolean object into the founding grammar.

| Later observations | Exact information required | $n=0$ | $n=1$ | $n=2$ | $n=3$ |
|---|---|---:|---:|---:|---:|
| First or second argument at each slot | Boolean table | 2 | 4 | 16 | 256 |
| Also constants, arbitrary compositions in this fragment and replacement of $z$ | Reduced tree | 2 | 6 | 74 | 16,430 |
| A tagged eliminator substitution and exact open endpoint challenges | Original seed up to syntax | 2 | Infinite | Infinite | Infinite |
| Only results after closing $z$ to the constructor | One endpoint | 1 | 1 | 1 | 1 |

The table counts distinguishable responses for the unrestricted finite-term grammar. Its third row requires arbitrarily large individual expressions. The native checker uses bounded resources.

* [ContextualSeeds](ContextualSeeds.agda). `Cut.largest` only assumes a relation that reflects endpoints with all selectors filled and survives one projection at a time. Following choices to a leaf forces equality of truth tables. `issue` realizes every table and `packed-step` implements the residual by choosing a subtree. `Constant` shows why this quotient loses information when a selector may return $z$ regardless of both arguments. `Natural.factors` gives a separate external characterization for readers natural under all algebra homomorphisms, including on unused codes.
* [StructuralSeeds](StructuralSeeds.agda). Every binary body without remaining calls is a projection or a constant in this restricted grammar. The $4^n$ tests are necessary by closing the selectors. They also suffice for substitutions by open bodies and simultaneous replacement of $z$. Reverse just the constants in an assignment. A result from a selector constant reverses, while one from an original leaf stays fixed. This detects exactly the observations affected by replacing the original $z$. See `stable`, `composes` and `Cut.largest`.
* [SelectorNormal](SelectorNormal.agda). At the first call to $S_i$, a constant ends evaluation. A projection fixes every further occurrence of $i$ on that branch. Delete $i$ in both residuals. Opposite constants distinguish different root labels and either projection can expose an arbitrary smaller tree. Thus the reduced tree is unique, including when the two children agree. The datatype and its retraction give $D_0=2$ and $D_{n+1}=2+(n+1)D_n^2$. The arithmetic is the count of the disjoint constructors. `minimum` injects the normal forms into every adequate carrier. `law` proves that the normal forms support subsequent substitution.
* [NeutralReplay](NeutralReplay.agda). Add constant-target Unit elimination $R(a,t)$ to the allowed bodies. Put $N(a,b)=R(a,R(b,z))$, $t_0=\star$ and $t_{i+1}=N(\star,t_i)$. Substitute $N(t_i,N(a,b))$ for each selector. Both scrutinees in $N$ remain neutral. The image is normal and decodes to the original seed. `sound` and `complete` cover conversion generated by constructor computation and congruence in this fragment.

For the last open test, let the receiver decide whether a proposed endpoint $r$ is acceptable for the stored seed $p$. Assume acceptance of its canonical image and soundness of every accepted proposal. If $p,q$ collide, the true proposal for $q$ must work for $p$. Decoding their common normal form yields $p=q$. `Challenge.separates` needs no negative evidence and `One.too-small` excludes all finite carriers with just one selector. If an actual representative is returned, `Cut.Exact.retract` recovers the original syntax and `all` gives every external algebra interpretation at any target level. Keeping the original seed always suffices in this model. None of these results identifies open conversion with propositional inequality in Unit.

## 3. What the registered checker verifies

The [companion exercise](../../../verification/paper1_two_regimes/companion/selector.md) uses Universe, Unit formation, introduction and elimination. The source, hashes, commands and receipt boundaries are recorded there.

* All 22 projection tables through two selectors pass on 74 assignments. For the 64 two-selector cases the backend checks both the equation and transported predicate, first by two successive substitutions and then directly. All 128 comparisons agree.
* The point and $S(\star,\star)$ agree on projections and separate for the constant $z$. The expressions $u=S(\star,z)$ and $S(u,u)$ agree under all four simple bodies. Each of two tagged bodies separates them in a common predicate context. The public checker accepts the four matched equations and rejects all four crossed proposals. Closing $z$ identifies the original endpoints.
* The two successful endpoint calls leave identical saved worlds. That wire contains publications, identity and grants. At fixed publications the checker methods take the world immutably. No deterministic function of just that wire and an identical later input can recover the earlier choice.
* With one private equation instance and the same saved world, the [receiver](../../../verification/paper1_two_regimes/companion/selector.rs#L398) can decode the original seed, authenticate the reconstructed instance and answer a later projection. In 74 fresh processes the term, predicate target and both map digests matched direct delivery byte for byte. This is an external implementation for the tested inputs. It uses a private receipt and the original checker. The issuer has exited and the receiver has no answer table.

The driver supplies the instantiations. The backend verifies typed substitutions. Reifying the selector as an object function is refused at this boundary. The finite replay supplies evidence about the implementation, with no general Rust-to-Agda adequacy theorem.

## 4. Which stronger requirement excludes an evaluator?

[ArchiveScope](ArchiveScope.agda) changes the order of the quantifiers in the [tree model](OrbitArchive.agda). With the original decoder and a fixed probe, one tree works at all lengths exactly when a bounded prefix, padded with false, determines the answer. Each separate length admits every table. Parity needs depth exactly $n$ at length $n$ and escapes every fixed tree. One running bit and a scan suffice. The earlier reconstructed word is also prepared for a specified arity. The parity proof concerns the stated tree decoder.

[ArchiveNames](ArchiveNames.agda) gives every tree a finite binary name with a total parser. [PublicEvaluation](PublicEvaluation.agda) tests whether a single old binary expression can evaluate every old unary expression using names of the same type as the inputs. If one can use an input twice and flip the answer, each candidate $V$ misses $x\mapsto\neg V(x,x)$ on its own proposed name. `Test.named` permits arbitrary storage, aliases and encoding choices. It needs the old expression to be able to use a name for each issued record. It assumes total Boolean observations and a common input type. The earlier [OriginCallback](OriginCallback.agda) diagonal uses all external predicates. The new argument needs just copying and output reversal in the specified language.

The quantifiers are important. Each individual client has a binary implementation that ignores the name in `Calls.single`. The obstruction concerns **one** evaluator for the entire class. Removing either copying or flipping admits the controls in `Controls`. With a new evaluator for the preceding stage, a language of signed calls on literals and variables suffices. Encoding those calls gives strictly increasing unary response classes at every finite stage on the same type of strings. Adding the parity scanner before starting leaves the proof intact. These are first-order interpreters. There is no forced universe jump, dependent product or privileged tenth stage.

## 5. Decisive next test

Trace one actual downstream verification whose input is an earlier proof and whose output must survive a change of context. Fix what the public boundary transmits, including private receipts if licensed, and what the caller can ask after reopening. Check whether reconstructing and rechecking the earlier judgment commutes with that substitution on every admitted representative. A positive result gives an implementation for that client. A failure matters for CL5 only after excluding all other licensed representations at that level and deriving the obligation from the earlier use. Demanding universal self-evaluation at every stage would independently rule out a finite halt.

## Reproduction

From the repository root with Agda 2.8.0, Node.js 24 and the registered Cubical 0.9 library for the full replay, run

~~~powershell
$modules = 'FoundingSubstitution', 'IndependentSlots', 'ContextualSeeds',
           'StructuralSeeds', 'SelectorNormal', 'NeutralReplay',
           'ArchiveScope', 'ArchiveNames', 'PublicEvaluation'
foreach ($module in $modules) {
    agda --no-libraries --safe --without-K --ignore-interfaces -i proofs/agda "proofs/agda/Wall1/$module.agda"
    if ($LASTEXITCODE -ne 0) { throw "Agda failed on $module" }
}
./verification/paper1_two_regimes/verify.ps1
~~~

The [independent selector closure](../../../verification/paper1_two_regimes/substitution.mjs) starts at the leaves and closes under unrestricted calls. It recovers both finite rows of the table through three selectors. The [evaluation controls](../../../verification/paper1_two_regimes/evaluation.mjs) cover 202 open seeds, all strings through length nine for the parity test and five successive evaluator extensions from each starting decoder. The run at this stage checked 159 local modules and the generated replay. The original census remains 5,523,888 histories. The optional native probe needs the separate pinned companion checkout.

[The downstream investigation](ReceiverCost.md) checks an actual shared verification, repeated substitution, exact costs of opaque use and which receipts survive erasure.
