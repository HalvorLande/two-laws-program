# Wall 1 progress

**16 December 2026 · [Can flat growth continue forever?](proofs/agda/Wall1/Independence.md)**

[The supplement](output/pdf/wall_1_independence.pdf) gives a negative answer to universal activation over Paper 0's permitted interpretations. [Every stream](proofs/agda/Wall1/FlatIndependence.agda) yields a coherent path. Every write is prime and unbeaten, creates a comparison beyond all old answers and [binds later seals arbitrarily far out](proofs/agda/Wall1/FlatRecurrence.agda). A bounded rule signature and [bounded head motion](proofs/agda/Wall1/FlatMachine.agda) suffice. Total exact memory must grow by [at least one bit per step](proofs/agda/Wall1/FlatCapacity.agda) in this history space.

Even hiding all three fields, [a single lamp](proofs/agda/Wall1/FlatIndependence.agda) showing the conjunction of the old audit and the new mark suffices. At arbitrarily late times common to all paths, the possibility of light recovers a chosen old bit.

With one gain per independent coordinate and a fixed positive efficiency threshold, [full replay eventually fails even with batches](proofs/agda/Wall1/FlatStress.agda). Local verification succeeds forever. Full replay succeeds under a separate policy that credits distinct joint queries. [The audit](verification/wall1_independence.py) separated all 11,180,715 equal-length pairs through depth 12.

[Self-application](proofs/agda/Wall1/FlatReplay.agda) distinguishes using two separate responses from demanding one small code. The next question is what justifies this extra demand and how far it extends. The projection investigation below is frozen.

**16 December 2026 · [What can a caller infer after supplying the arguments?](proofs/agda/Wall1/Behave.md)**

[Paper 1, 3an.1–3an.8](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=151) gives an [exact condition for the delayed reader](proofs/agda/Wall1/BehavePoint.agda) and [comparison at the Unit point in dependent families](proofs/agda/Wall1/BehaveSection.agda). Every admitted first-order program selects one of its $n$ payload names or $k$ payload arguments. [Exactly $n+k$ labels are necessary and sufficient](proofs/agda/Wall1/BehaveSpineCount.agda). Recovery means the answer remains reachable from every finite reduct.

[One generic test](proofs/agda/Wall1/BehaveTogether.agda) classifies admitted programs. [Identifying two names](proofs/agda/Wall1/BehaveAlias.agda) can break recovery even after the generic test succeeds. For old-convertible inputs with decidable name equality, [testing all assignments to at most $n+k$ names](proofs/agda/Wall1/BehavePanel.agda) is exact. The extension to all ready inputs is open.

[Finite checks](verification/paper1_two_regimes/behave.mjs) visited 8,003 states and 28,984 edges. The [native replay](verification/paper1_two_regimes/companion/behave.md) checked 24 dependent lifts. All eight opaque calls remained distinct from their proposed constants.

**16 December 2026 · [Can a dependent client replace a reader by its old answer?](proofs/agda/Wall1/Represent.md)**

[Paper 1, 3am.1–3am.8](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=143) proves [exact comparison and confluence](proofs/agda/Wall1/RepresentSound.agda) for mixed programs admitting old representatives. A structural certificate exists exactly when [every complete reader has an old reduct in its own scope](proofs/agda/Wall1/RepresentDomain.agda), counting the reader as binary. [Old conversion can also discard an uncertified argument](proofs/agda/Wall1/RepresentClosure.agda). Representative choice is immaterial for [dependent substitutions, types and lifted assignments](proofs/agda/Wall1/RepresentDependent.agda). The closed answer and binary behaviour counts remain $n+2$ and $n+4$.

A [fresh bound function](proofs/agda/Wall1/RepresentProbe.agda) allows a positive test for a common reduct on all raw expressions. On certified assignments, [success of parameterized clients](proofs/agda/Wall1/RepresentObservation.agda) recovers slotwise agreement. This comparison requires reducing under the binder. The [finite tests](verification/paper1_two_regimes/represent.mjs) confirm the guard on 289 pairs. The [native replay](verification/paper1_two_regimes/companion/represent.md) checks six cuts and eighteen lifted comparisons with a supplied implementation. Stock results agree in only 12 of 48 client trials.

**16 December 2026 · [What does an indexed projection buy?](proofs/agda/Wall1/Project.md)**

[Paper 1, 3al.1–3al.8](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=135) gives a [single equation](proofs/agda/Wall1/ProjectImageObservers.agda) for natural observations of a represented input. The first coordinate satisfies it. A [total old-term operation](proofs/agda/Wall1/ProjectImageTotal.agda) cannot realize that observation under all raw substitutions. Recovering the second coordinate after closing a fresh index needs [exactly $n+2$ static records](proofs/agda/Wall1/ProjectImageRestriction.agda) on the old answer fragment.

Adding reset at the point and read at a matching code yields [an exact return criterion](proofs/agda/Wall1/ProjectGraph.agda). At a free first letter, success forces agreement of the two indices up to old conversion. [Local confluence](proofs/agda/Wall1/ProjectLocal.agda) holds for all raw steps. [Certified paths](proofs/agda/Wall1/ProjectPaths.agda) preserve old distinctions. [Nested projections over old leaves](proofs/agda/Wall1/ProjectTrees.agda) require no termination assumption and keep the $n+2$ bound at the closed prefix. [Simple shapes](proofs/agda/Wall1/ProjectTyped.agda) cover another class, including projections inside functions and pairs.

A [closed raw example](proofs/agda/Wall1/ProjectKlop.agda) disproves general confluence. Separately, the old conversion rule admits a discarded loop, defeating a shape argument for every representative. The next target is compatibility of certified representatives with mixed dependent contexts. The [native probe](verification/paper1_two_regimes/companion/project.md) leaves the new law unimplemented.

**16 December 2026 · [What changes when Unit elimination returns a function?](proofs/agda/Wall1/FunIndex.md)**

[Paper 1, 3ak.1–3ak.8](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=127) proves a [closed-prefix representation theorem](proofs/agda/Wall1/FunIndexClosed.agda) for small dependent functions and pairs. With $n$ inputs and two named values there are $n+2$ payload answers and $n+4$ behaviours of fully supplied binary selectors under constructor comparison. Any implementation defined over the old names makes the same generic choice through all later substitutions.

A [single free index](proofs/agda/Wall1/FunIndexTrees.agda) can keep both inputs in the new selector and detect a hidden pair. Contextual arity two also requires a reduct with all occurrences saturated. A free index even permits [arbitrarily long words](proofs/agda/Wall1/FunIndexBackendWords.agda), although [neither coordinate of the selector](proofs/agda/Wall1/FunIndexOpacity.agda) can be projected to distinct names by a single program. [The pinned experiment](verification/paper1_two_regimes/companion/fun-index.md) distinguishes stock conversion from three individually registered steps. The corresponding composite remains unverified by the native checker.

**16 December 2026 · [Can the registered comparison itself supply the readout?](proofs/agda/Wall1/Readout.md)**

[Paper 1, 3aj.1–3aj.7](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=120) gives a negative answer for the first-order rules with dependent cuts and constructor comparison. [The exact count](proofs/agda/Wall1/ReadoutRank.agda) is one Unit class and $n+2$ payload classes with two constants and $n$ inputs. [External tests](proofs/agda/Wall1/ReadoutRankTests.agda) identify them in exactly $\lceil\log_2(n+2)\rceil$ binary trials in the worst case. [Fresh evidence pairs](proofs/agda/Wall1/ReadoutExchange.agda) can change the types at which evidence is usable while leaving the old judgments unchanged, term for term.

[All the resulting selector tests](proofs/agda/Wall1/ReadoutPanel.agda) still admit the same hidden branch. The [Rust replay](verification/paper1_two_regimes/companion/readout.md) distinguishes six original receipts. Each of two fixed seeds yields a common result across those receipts. [An alternative action on evidence](proofs/agda/Wall1/ReadoutModel.agda) can transmit a bit under weaker assumptions. The next test is to allow function-valued motives and compare closed and free indices.

**16 December 2026 · [When do substitutions reveal a hidden operation?](proofs/agda/Wall1/Coverage.md)**

[Paper 1, 3ai.1–3ai.7](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=113) proves that one test must retain all inputs of all binary value selectors together in the finite setting. A [partially applied family](proofs/agda/Wall1/CoverMotive.agda) behaves differently. A replacement fixing every complete public use can still hide a missing lambda in a motive. The [tree bound](proofs/agda/Wall1/CoverTreeRows.agda) is sharp at $2k$ for $k$ selectors. With countably many selectors, an increasing sequence of incomplete tests can detect every finite hidden branch.

The [literal prefix](proofs/agda/Wall1/CoverPrefix.agda) admits only one occurrence of a payload in any stock-checked public result at $P(\star)$. No panel of its replacement bodies suffices. A supplied readout $d:[P(\star)]U$ supports a single adequate test. Twenty new safe modules bring the count to 363. The [finite check](verification/paper1_two_regimes/coverage.mjs) covers 130,095 substitutions and 65,536 two-selector panels. The [native check](verification/paper1_two_regimes/companion/coverage.md) tests the archived Unit call, a binary family and six selector replacements. The [next priority](research_priorities.md) asks whether a registered transport can supply the readout.

**16 December 2026 · [Public reconstruction of backend assignments](proofs/agda/Wall1/Reflection.md)**

[Paper 1, 3ah.1–3ah.6](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=107) recovers a typed public substitution for all fully supplied uses from one permitted sample per slot of a checked backend assignment. The [prescribed test](proofs/agda/Wall1/ReflectCollapse.agda) keeps earlier slots free and puts the point in every fresh position. This is a syntax test, even when the tuple would fail typing. [No checked solution](proofs/agda/Wall1/ReflectReturn.agda) to the free return premise over $P$ alone admits a public presentation.

Twenty-two safe modules bring the replay to 343 plus the generated proof. The [finite check](verification/paper1_two_regimes/reflect.mjs) confirms 60,870 samples with the selector fixed. Two projections of that selector together admit 575 extra expressions. The [native run](verification/paper1_two_regimes/companion/reflect.md) finds that both projections can even collapse the stored assignment digests. The [next priority](research_priorities.md) tests replacements that use both arguments.

**16 December 2026 · [Return from a free argument](proofs/agda/Wall1/Return.md)**

[Paper 1, 3ag.1–3ag.6](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=101) proves that no term of $P(\star)$ can be obtained from $x:U,m:P(x)$ under the four rules, even with cuts through arbitrary dependent signatures. [Two directed comparisons](proofs/agda/Wall1/ReturnEta.agda) suffice and neither alone does. [The seed leaf](proofs/agda/Wall1/ReturnTrees.agda) determines which single tree requests force general return. A [shared evaluator](proofs/agda/Wall1/ReturnClients.agda) for programs including identity needs exactly a contextual return with point computation and a shared point code, under the stated extension hypothesis.

Twelve new safe modules bring the replay to 321 plus the generated proof. The [independent check](verification/paper1_two_regimes/point-return.mjs) covers 2,090,918 trees. The [native checker](verification/paper1_two_regimes/companion/point-return.md) accepts a supplied premise, and its backend can fill that premise using Functions. The [next priority](research_priorities.md) tests when backend assignments can be reconstructed as typed public bodies.

**15 December 2026 · [Authenticated transport](proofs/agda/Wall1/Transport.md)**

[Paper 1, 3af.1–3af.10](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=91) follows the inner computation through the dependent application. [Graph transport](proofs/agda/Wall1/TransportLeibniz.agda) carries the assertion in two steps. Under small dependent products all such clients starting at an independent method work exactly when that method compares with the old section value. [A return map](proofs/agda/Wall1/TransportCanonical.agda) exists with the stated functions available. Testing old seeds characterizes its action up to predicate comparison.

The exact [directed cost](proofs/agda/Wall1/TransportGraph.agda) on a closed tree of height $d$ is $d+1$ uses with stock conversion free. [Judgmental congruence](proofs/agda/Wall1/TransportJoin.agda) computes both closed routes but leaves the comparison of methods. [Generic extension](proofs/agda/Wall1/TransportExtension.agda) still fails for $L\to D$. [Keeping only the two normalized types](proofs/agda/Wall1/TransportObservation.agda) loses the very distinction that resolved the stock ambiguity.

Seventeen new safe modules bring the local suite to 309 plus generated replay. The [independent search](verification/paper1_two_regimes/transport.mjs) confirms the cost on 677 trees. The [native probe](verification/paper1_two_regimes/companion/transport.md) composes both chains with explicit premises. None of the ten nonempty replacements by receipt lambdas passes stock typing. The [audit](verification/paper1_two_regimes/companion/transport-audit.md) locates the original judgmental clause. The [next priority](research_priorities.md) tests return at a free variable without granting small functions.

**15 December 2026 · [What generic access buys](proofs/agda/Wall1/Generic.md)**

[Paper 1, 3ae.1–3ae.8](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=83) traces two assignments to the same registered Use section. The generic use is available after publication. Retaining the section and supplied maps implements both routes. [The application theorem](proofs/agda/Wall1/GenericService.agda) shows that correctness on every delivered reduct implies commutation under every further substitution. Extending the edit naturally to every application is strictly stronger.

[Two normal types](proofs/agda/Wall1/GenericObservation.agda) suffice exactly when the point domains agree and the input tree is live or unchanged. A result type alone can hide [exactly $2^{n+1}$ replies](proofs/agda/Wall1/GenericCost.agda) at a fixed argument. Even adding the method type leaves a [single generic commutation test](proofs/agda/Wall1/GenericPair.agda) that rules out every change except identity and freezing. The [native test](verification/paper1_two_regimes/companion/generic.md) finds two ambiguous inputs in 42 typed trials and none when paired with their method types. The [audit](verification/paper1_two_regimes/companion/generic-audit.md) identifies no requirement for an edit made from these types alone.

Fifteen safe modules, a [finite sweep](verification/paper1_two_regimes/generic.mjs) and a separate Rust replay cover the new results. The local suite now contains 292 modules plus the generated witness. The [next test](research_priorities.md) follows the authenticated inner computation under dependent transport.

**15 December 2026 · [One commitment, two clients](proofs/agda/Wall1/Fork.md)**

[Paper 1, 3ad.1–3ad.8](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=75) gives a compatibility test and the least additional record for a later assignment or a finite menu. The [conversion theorem](proofs/agda/Wall1/ForkKernels.agda) and [factorization decision](proofs/agda/Wall1/ForkFactor.agda) separate two questions. All live index trees in this family preserve the same stock comparisons on arbitrary two-slot terms. Yet there are $2^k$ mutually incomparable substitutions with one method telescope at depth $k$. Extending a reader compatibly to [one fresh variable](proofs/agda/Wall1/ForkExtension.agda) already forces factorization. The same module supplies a counterexample. A reader commutes with all tree restrictions on all delivered open inputs, while no reader can satisfy the required square at the missing generic query.

The [native test](verification/paper1_two_regimes/companion/fork.md) finds that all 81 ordered choices in the constant/opaque case fit some common source. Only nine honor the first choice. Retargeting normal terms across sixteen typed spines succeeds in 2,304 of 2,304 trials. The [archive audit](verification/paper1_two_regimes/companion/fork-audit.md) finds no requirement to reconstruct the generic query from the specialized image alone. The [next priority](research_priorities.md) is to test that requirement at a real shared key.

Fifteen new safe modules and the generalized inert substitution proof passed fresh checks. The full replay checks 277 local modules and the generated witness. The [finite sweep](verification/paper1_two_regimes/fork.mjs) checks 63 uniform and 7,381 positionwise pairs per alphabet.

**15 December 2026 · [What survives authenticated replay?](proofs/agda/Wall1/Specialize.md)**

[Paper 1, 3ac.1–3ac.7](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=68) follows a [shared Unit instance](verification/paper1_two_regimes/companion/specialize-audit.md) into continuation tests. The [reconstruction theorem](proofs/agda/Wall1/SpecializeReplay.agda) recovers the normalized pairs in every chain of forward outer constructor steps with stock conversion bridges, given the designated endpoints. Each pair requires its own check. [Composition](proofs/agda/Wall1/SpecializeFusion.agda) preserves this list through normalized reissue and checked cuts.

At fixed opaque type and method the [motive classification](proofs/agda/Wall1/SpecializeMotive.agda) gives $3^n$ direct starts or $2^n$ wrapped starts. A dependent lambda as the new family leaves exactly $2^n$ possible images. A constant family leaves one. The [native test](verification/paper1_two_regimes/companion/specialize.md) distinguishes all 36 pairs of nine direct two-step starts and confirms identical normalized receipts after constant specialization. The same checked endpoint can hide an earlier refused request. [Grant tests](proofs/agda/Wall1/SpecializeSupport.agda) distinguish precisely the requirements still visible above the shared baseline.

Fifteen new safe modules passed fresh checks. The full replay verified 262 local modules and the generated witness, retaining the census of 5,523,888 histories. The [independent enumeration](verification/paper1_two_regimes/specialize.mjs) checked 1,210,778 ordered pairs. The next [priority](research_priorities.md) concerns one prior commitment and two later assignments.

**15 December 2026 · [Which program was selected?](proofs/agda/Wall1/Branches.md)**

[Paper 1, 3ab.1–3ab.7](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=61) studies an earlier choice between programs with the same constructor result. The [native replay](verification/paper1_two_regimes/companion/branches.md) checks an early choice and two chains of authenticated steps. The [audit](verification/paper1_two_regimes/companion/branches-audit.md) finds one registered Unit filler. The earlier Functions equation accepts a supplied body. Its archived run leaves that body open.

In the direct grammar [one call changes the index](proofs/agda/Wall1/BranchMarked.agda). The [minimum](proofs/agda/Wall1/BranchOpaque.agda) is the largest count before that call, plus one, plus the largest count after it. One common evaluator also achieves the least binary capacity. Two programs that both become the word $zz$ need three positions and one bit at an opaque family. A [change of presentation](proofs/agda/Wall1/BranchHead.agda) from a bare family to its lambda expansion cannot be selected through Unit operations alone.

Fourteen new safe modules accompany the [enumeration](verification/paper1_two_regimes/branches.mjs) of 131,071 marked menus. The next [priority](research_priorities.md) is to test which clients require a checked assignment or its history to survive specialization and composition.

**15 December 2026 · [Who consumes the section?](proofs/agda/Wall1/Consumer.md)**

[Paper 1, 3aa.1–3aa.6](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=55) follows the selected Use derivation into [two typed calls](verification/paper1_two_regimes/companion/consumer.md). A fixed local answer fails the second. Open substitution reproduces both applications. Wrapping a neutral motive preserves its application type but changes the exact result. Wrapping a section preserves all applications but can fail a whole-section observer. The [audit](verification/paper1_two_regimes/companion/consumer-audit.md) distinguishes the registered obligation from the stronger diagnostic.

The new [decision theorem](proofs/agda/Wall1/ConsumerDecision.agda) checks reachability of a normal target by either restricted interface. Three models separate all closed checks, contextual action, full Unit products and general functions. A semantic change of coordinates challenges the default action, but [homogeneous Unit expressions](proofs/agda/Wall1/ConsumerSymmetry.agda) cannot implement it. A change fixing the point fiber either acts as the identity up to conversion or has no fixed open reply.

Seven new proofs passed individual fresh checks with `--safe --without-K`. The full runner verified 233 modules plus the generated replay and reproduced the census of 5,523,888 histories. The [finite check](verification/paper1_two_regimes/consumer.mjs) covers 493,408 scoped expressions and a separate 3,873 homogeneous terms. The native replay verifies all three result hashes. The [next priority](research_priorities.md) is an independent choice between two operations with the same constructor value and different open results.

**15 December 2026 · [What does the founding computation actually require?](proofs/agda/Wall1/PositiveUse.md)**

[Paper 1, 3z.7–3z.12](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=49) follows the registered positive equation from [its source](verification/paper1_two_regimes/companion/positive-audit.md) through [the actual generated substitution](verification/paper1_two_regimes/companion/positive.md). It rejects a point answer at a live method. The method is supplied to Use. The computation fixes a constructor result and leaves open what must happen at the independent neutral.

In the direct grammar, the returned expression reveals its input even when the earlier program is unknown and can vary independently across histories. A finite adaptive tree of equality questions alone can be defeated on all live arguments by one implementation. A fixed question asking for direct evidence can separate the original pair for every implementation. The [finite observer theorem](proofs/agda/Wall1/FiniteObserver.agda) classifies the pairs where this is possible. If the receiver owes only one positive move, any finite set can share a single answer, yet all inputs together defeat every finite answer menu. The exact cost for the tower of length $n$ is $2n$ syntax nodes under the stated measure.

Sixteen new modules and the revised mixed equation analysis passed individual fresh safe checks. The runner verified 226 modules and generated replay. The [independent checks](verification/paper1_two_regimes/positive.mjs) pooled 56,244 replies, compared 7,260 pairs of inputs and verified the sharp costs through seven histories. Both native receipt hashes matched.

**Next test.** Follow a verified use of the section at a fresh argument. Determine which check, if any, fails under a local answer or a contextual evaluator lacking a first-class section. See [research priorities](research_priorities.md).

**15 December 2026 · [What must survive a change of context?](proofs/agda/Wall1/Retention.md)**

[Paper 1, 3z.1–3z.6](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=43) follows the two earlier histories through [publication and replay](verification/paper1_two_regimes/companion/retention-audit.md). The [three-issuer experiment](verification/paper1_two_regimes/companion/retention.md) compares nine policies in 27 fresh receiver processes. The module file was identical before the calls. The maps, chosen answers, proofs and exact goals retain information. The registered rules examined leave these inputs available.

[One positive equation](proofs/agda/Wall1/PositiveReplay.agda) can already force replay. For a finite list of equations on a common reply in the Unit grammar, either the point succeeds throughout or one equation forces the exact reply at every live input. A receiver returning a value from the record alone then needs arbitrarily many states. It need only pass each history's own check. Supplying the verifier's reference to the receiver can remove this lower bound.

For a reader answering comparisons alone, the bound turns on who can move the reference. One comparison accepting $H(w)$ and rejecting $H(L(w))$ forces arbitrarily many distinguishable records if the reference alone can be repeatedly changed by $L$. A joint move needs one bit. The exact finite and infinite cases, bounds for adaptive equality questions and direct evidence questions, and synthesis of replay from finite Unit fields are now proved. A fixed finite list supporting every direct program must contain the hidden value up to conversion.

All fifteen additions passed fresh safe Agda checks. The full runner verified 210 local modules and the generated replay. The [independent control](verification/paper1_two_regimes/retention.mjs) tested 50,625 mixed equations, 41,745 positive instances and both substitution orders in 1,800,964 live trials each.

**Next test.** Find an existing positive demand that rejects the point and keeps the reference separate until the receiver has returned a value. Audit all data available before delivery and test the licensed escape routes. See the [research priorities](research_priorities.md) for the order of checks.

**15 December 2026 · [How many replies can one request have?](proofs/agda/Wall1/EndpointCapacity.md)**

[Paper 1, 3u–3y](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=38) tests the [origin of the comparison](verification/paper1_two_regimes/companion/tie-audit.md). A client with the existing four grants can distinguish the two witnesses. The [native driver](verification/paper1_two_regimes/companion/observe.md) checks two maps from one authenticated transport. Both obey composition. Neither agreement of the predicate images nor coincident endpoints identifies their evidence images.

In the direct fragment, one point observation suffices to detect preservation of the original witness. We also counted how many replies a client must allow while holding the indices fixed. With one late operation, any possible transfer admits a program with a finite list per pair. There is one open pair of expressions with sharp minima $n+1$ at a sequence of ties. With two operations, every direct program for the example reveals an arbitrary hidden argument even though both indices are literally the point. The substitution $w\mapsto R(\star,w)$ reflects every old Unit equation in the one-variable fragment but has no inverse there. The function-valued alternative uses only the endpoints and can change the witness at a neutral tie.

Eleven new safe modules and the amended TiedEvidence module passed fresh checking. The full run verified 195 local modules and generated witnesses. The [independent control](verification/paper1_two_regimes/observation.mjs) checked 25,800 single-operation replays and 732 two-operation trials at fixed endpoints. Three hashes matched in the separate native run.

**Next test.** Search for an actual requirement to merge the two histories with the outer operation constantly the point and the inner one constantly $w$ or $R(\star,w)$. Confirm independently whether a client is owed the reply of the earlier program and can test it. Check both the full-map replay and the intermediate identity escape.

**15 December 2026 · [Evidence after substitution](proofs/agda/Wall1/EvidenceHandoff.md)**

[Paper 1, 3p–3t](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=33) follows the previous exchange of receipts into the [registered rules](verification/paper1_two_regimes/companion/anchor.md). An independently retained transport request determines the raw equation. The saved public grants lose the particular substitution. The [pinned checker](verification/paper1_two_regimes/companion/link.md) accepted 26 of 40 comparisons at fixed requests and all 40 reissued with their own matching requests.

A direct transfer from $Q(x)$ to $Q(y)$ exists exactly when the normal form of $x$ can be pruned from that of $y$. Existence separately for every terminal operation yields a single open program for the given pair. A test chosen from the pair suffices. Every fixed finite list misses a counterexample. Honest advance admission still requires distinguishing all normalized residuals, since two offers sharing a trusted record can cross in both directions.

Allow functions and a return through the point can supply new evidence for any target. Requiring the original witness on later ties changes the answer. Even $S(\star,\star)$ and $S(S(\star,\star),S(\star,\star))$ separate individual choices from a uniform program. In a relation-preserving model with functions and pairs, the cost of advance admission goes from one trusted state at selector depth one to unboundedly many at depth two.

Eleven new safe modules passed fresh checks. The full replay passed 184 local modules and the generated replay. The [independent enumeration](verification/paper1_two_regimes/directed-evidence.mjs) found 258 direct moves on 3,721 ordered pairs. Of the 197 strict moves, 118 fail the witness requirement.

**Test taken up above.** Find a registered consumer entitled to demand identity after a substitution creates a tie between previously distinct indices. Check the right to compare witnesses, timing of admission and whether the earlier program could choose its own evidence. The present model assumes preservation of relations. The public activation and implementation questions remain open.

**15 December 2026 · [What a receiver can recover after erasure](proofs/agda/Wall1/ReceiverCost.md)**

[Paper 1, 3j–3o](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=27) follows a [registered shared verification](verification/paper1_two_regimes/companion/downstream.md) into a changed context. The interpreter reconstructs its proof from the transmitted program. Carrying the old equation succeeds where issuing a new equation at the last context variable fails.

Two terminal substitutions determine an open expression up to the indicated Unit conversion. The minimum number of opaque calls is the number of distinct selector-headed subterms in its normal form. Even at depth one this cost is unbounded. No single accepted expression in this grammar can serve all encodings with independent early binary placeholders under sound specialization. A [higher-order receipt](verification/paper1_two_regimes/companion/functional.md) works in the simply typed extension.

There is also a first-order solution. After the old mark vanishes, every fixed family of ground values collapses. A single expression with a local argument survives when an external reader may supply a fresh neutral, inspect the response and compile a plan. The late operation stays opaque. Fourteen new safe modules passed fresh checking. The full replay checked 173 modules and generated witnesses. Independent controls included 2,837,520 replays of the one-argument construction.

[The four-grant test](verification/paper1_two_regimes/companion/unary.md) checked eleven receipts and thirty-three later answers. Two valid receipts traded places without a type error. Both failed the external check against the actual source. [Section 3o](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=32) derives the exact trusted record needed to check the remaining answers. Erase the original mark and normalize with the selector still open. On the 7,882 sources the resulting 61 classes exactly matched the partition induced by a single fresh request.

**Test taken up above.** Find the first actual rule that would require a verifier to reject those swapped receipts. Check which record that rule retains and whether it makes an open answer compulsory before the early receipt is readable.

**15 December 2026 · [What survives a public substitution?](proofs/agda/Wall1/Substitution.md)**

[Paper 1, 3g–3i](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=24) traces the question back to the linked Unit computation. The founding context has two substitutions but just one linked answer at fixed data. In a larger structural context, two binary selectors give 16 responses on projections and 74 when constants are allowed. One substitution using Unit elimination can force lossless retention of the original seed if a later endpoint check is owed. One selector already defeats every fixed finite bound in the unrestricted grammar.

The [native exercise](verification/paper1_two_regimes/companion/selector.md) distinguishes two public judgments that leave the same saved world. A fresh receiver with one private instance reproduced all 74 projection deliveries across separate runs. The downstream investigation above follows up on whether the rule admits that kind of reconstruction.

Nine new safe modules check the proofs. The public evaluation argument also rules out a common same-language evaluator under copying, Boolean complement and a common type for names and inputs. Iterating that requirement rules out a finite stop. The Unit grants alone give no such rule.

**15 December 2026 · [Continuation and open command positions](proofs/agda/Wall1/Continuation.md)**

[Postscript 3e](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=20) derives the right to continue a stored operation from two other public uses. Input calibration alone needs six receipts, inverse use ten, and the two together twelve. Even retaining the raw program can require reading every block to answer the next question.

[Postscript 3f](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=21) admits independent late substitutions by two eligible commands from one orbit. If the assignments arrive first, exactly one bit per relative choice must survive. If the program arrives first, it can ask for any Boolean predicate of the choices. No common finite capacity suffices across arities. A growing tree works for explicit bits and a reconstructed word works for callable commands. The open Unit investigation above tests the substitution premise.

**15 December 2026 · [Paper 1, postscript 3c](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=18)**

Three readings identify the orbit of a winning command. Even two adaptive readings cannot always do this. Discarding the command and state leaves eight distinguishable records for later word queries. A finished request needs six names. The right to append even one further winning command requires twelve prefix summaries. With only the six names, the extension request yields a live CL5 debt conditional on contextual activation. These exact bounds leave a decisive question open. When does a verified use require a compiler represented inside the language? The richer prefix table suffices if the old language admits its cases. See the [proofs, controls and remaining gap](verification/finite_reports/README.md).

**13 December 2026 · Paper 1 v1.2.0** now reports the selection, access, reconciliation and fixed-jet results. [Read the paper](papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf) or start with the [proof map](README.md#paper-1-asks-what-a-public-interface-makes-possible). **The origin of the public questions remains open.** A regulative law can leave ties, and in the four-state model no invariant choice of a concrete winner exists.

From $\mathcal U_0:\mathcal U_1$, $1:\mathcal U_0$ and $\star:1$, which public operations can be justified from the resulting history itself? Which capabilities are inevitable across all maximal histories? [Paper 1, §§3.3–3.6](papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L242) and [Technical Postscript 3d](papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L655) distinguish this problem from reproducing a preassigned sequence. No founding experiment has autonomously generated the proposed spine through $M_{10}$ with its universe levels respected and premature halts excluded. [Paper 0](papers/foundations_reality.tex#L416) leaves the choice among eligible continuations open. The [research index](proofs/agda/Wall1/README.md) gives the details across 26 investigations.

## 1. What can activate a debt?

For a public question and a capability at its actual levels, write $t$ for the pair. Let $W(u)$ witness a successful replay after deleting the capability from presentation $u$. The strongest invariant trigger sound for individual deletion is

$$
\operatorname{Must}(t)\iff \forall u\sim t,\ \neg W(u).
$$

[EssentialUse.agda](proofs/agda/Wall1/EssentialUse.agda) proves invariance and maximality for a supplied equivalence relation. One successful replay refutes necessity across the class. A positive result from finite search requires a coverage proof. Alternatives can also make each operation individually dispensable while leaving a disjunctive obligation.

A working verifier must connect three kinds of evidence.

1. **Origin.** Identify an exercised public question, its shared premises, levels and linked computation. Checking the implementation of an answer alone cannot create its own demand.
2. **Necessity and debt.** Establish what every equivalent replay must preserve and certify that the sealed basis lacks the required interface.
3. **Payment.** Supply a verified extension answering that same question. If every answer translates back into the old basis, the proposed advance fails the [first-step test](proofs/agda/Wall1/FirstStep.agda).

An unresolved search leaves the question open. It licenses neither a debt claim nor a halt. The existing [contextual compiler](proofs/agda/LawV2/ContextualInternalizationAndCensus.agda) and [transport compiler](proofs/agda/LawV2/FiberTransportDebtV6.agda) still take crucial use or non-internalization evidence as inputs.

## 2. What the founding acts can force

The first client asks for a section of $P$ through $b:P(\star)$ and a computation at $\star$ for that very section. The [archived-source audit](verification/paper1_two_regimes/choice-source.mjs) checks this linkage.

| Finding | Consequence for activation |
|---|---|
| [Founding replay and level audit](proofs/agda/Wall1/README.md#2-a-decisive-test-at-the-supplied-three-acts) | With telescopes available, the question can be posed without a dependent sum. The archived spelling uses product formation and application at $(0,0)$ and $(0,1)$. Packaging the parameters cannot make a sum indispensable. |
| [Adjoint independence](proofs/agda/Wall1/AdjointIndependence.agda) and [substitution objects](proofs/agda/Wall1/SubstitutionObjects.agda) | A split reindexing alone forces neither adjoint. In the decoded-family model, representing all substitutions fixing each boundary yields both adjoints by their universal properties. Global closure is equivalent to having both coding operations. A universe containing only Unit can satisfy it. |
| [Section probe](proofs/agda/Wall1/SectionProbe.agda) and [open Unit comparisons](proofs/agda/Wall1/Point.md) | Under the stated naturality assumptions evaluation at the point supplies both adjoints. For a contractible owner the same fiber code can serve both. Computation at the point alone leaves the required open comparisons unsettled. |
| [Two-regime selection](proofs/agda/Wall1/TwoRegimes.agda) and [convergence](proofs/agda/Wall1/Convergence.agda) | Open offers can resume growth after a certified clear census. The [bounded runs](verification/paper1_two_regimes/README.md) depend on costs, observations and permitted extensions. Even terminal capabilities can differ. |

The first unresolved transition is already here. What independently requires the two boundary tests, and what makes their answers new public capabilities? The subsequent inductive clients also need a source.

## 3. When does public use require paths?

**A useful positive result emerged from reconciliation.** If independently committed contexts must retain their legitimate local operations, one shared position can suffice to force inequivalent comparisons between the same endpoints. A retained input on which the operations disagree witnesses the distinction. Requiring all those operations to act by transport then forces distinct paths. See [PartialReconciliation](proofs/agda/Wall1/PartialReconciliation.agda), [ReconciliationTransport](proofs/agda/Wall1/ReconciliationTransport.agda) and the [hypotheses and controls](proofs/agda/Wall1/Reconciliation.md).

The conditions matter. [DiscreteGrowth](proofs/agda/Wall1/DiscreteGrowth.agda) allows continuing invariant growth with trivial loop action. [SetBarrier](proofs/agda/Wall1/SetBarrier.agda) shows why the specified closure operations on set-valued seeds cannot produce moving loops. [DependentReplay](proofs/agda/Wall1/DependentReplay.agda) extracts a path from sufficiently natural dependent replay. Its anchored identity test is an external assumption until licensed internally.

The subsequent investigations traced where a binding observation could come from.

| Question | Result and evidence |
|---|---|
| Does sealing preserve access through private extensions? | [SealedSubstitution](proofs/agda/Wall1/SealedSubstitution.agda) preserves the linked public record under agreeing substitutions. [SealedDelivery](proofs/agda/Wall1/SealedDelivery.agda) gives the recovery criterion. A surviving equation alone does not guarantee a receiver can execute its previous decoder. See [Sealing](proofs/agda/Wall1/Sealing.md) and [Occlusion](proofs/agda/Wall1/Occlusion.md). |
| Can independent promises force a specific action? | [Independent extension](proofs/agda/Wall1/Amalgamation.md), [delivery](proofs/agda/Wall1/Delivery.md) and [receiver access](proofs/agda/Wall1/Receiver.md) identify when uniform recovery forces an exchange or a designated position. Extra storage or a different permission can change the conclusion. |
| Must a program or a comparison itself be represented? | [Comparison action](proofs/agda/Wall1/Action.md) and [composition](proofs/agda/Wall1/Composition.md) separate verified inputs from permission to combine them. [HandoffRepresentation](proofs/agda/Wall1/HandoffRepresentation.agda) characterizes representation given coverage, stable normalization and a splitting through an eligible object. [Dependent inputs](proofs/agda/Wall1/Suffix.md) and [projection choice](proofs/agda/Wall1/Choice.md) show when retaining a substitution already suffices. |

## 4. Latest results on normalization and computation order

[ImageUnit](proofs/agda/Wall1/ImageUnit.agda) and [ImageRank](proofs/agda/Wall1/ImageRank.agda) prove that every idempotent substitution in the direct Unit grammar splits through a minimal set of coordinates, unique up to renaming. [ImagePayload](proofs/agda/Wall1/ImagePayload.agda) extends splitting to arbitrarily many dependent slots of one fixed family. On the founding pair, [ImageFamily](proofs/agda/Wall1/ImageFamily.agda#L223) finds three classes in the direct grammar. Only the identity preserves the generic result type. [ImageLinked](proofs/agda/Wall1/ImageLinked.agda#L375) characterizes the registered section by one remaining dependent call. The [image report](proofs/agda/Wall1/Image.md) explains why a representing context still need not be a single small type.

For $a=r(\Delta P(\star),b,\star)$ and $w(y)=r(P,y,\star)$, compare

$$
w(a)\longrightarrow a\longrightarrow b,\qquad
w(a)\longrightarrow w(b)\longrightarrow b.
$$

The [native probe](verification/paper1_two_regimes/companion/routes.rs) checks the individual transports. Using the first converted judgment as the next premise requires a further inference. With that inference, [RoutesClient](verification/paper1_two_regimes/companion/RoutesClient.agda#L118) proves identical terms and result types for dependent continuations. The [derivation histories remain distinct](verification/paper1_two_regimes/companion/RoutesClient.agda#L291) under every admitted mixed substitution.

[RoutesAction](proofs/agda/Wall1/RoutesAction.agda#L67) supplies the naturality square by path induction when the outer proof is one generic homotopy. [RoutesDirect](proofs/agda/Wall1/RoutesDirect.agda#L620) extends local agreement to all typed routes for reversible actions with discrete names in the specified reduction grammar. [RoutesSeed](proofs/agda/Wall1/RoutesSeed.agda#L143) gives a three-state counterexample under weaker invariance. [RoutesHigher](proofs/agda/Wall1/RoutesHigher.agda#L56) shows that the comparison witness itself can carry information in a richer external universe. No inspected founding client independently requires that witness. See the [full route analysis](proofs/agda/Wall1/Routes.md).

## 5. What has been repaired at the horizon?

The [repaired contract](proofs/agda/Wall1/Connection.agda) fixes the sealed jet $T$, base, family, loop and input before choosing a payment. The lift and holonomy must come from the same normalized connection. The outstanding problem is extension to **all paths between jet images**.

* [FixedJet](proofs/agda/Wall1/FixedJet.agda) characterizes the all-family package by a normalized retraction from paths of images to base paths. Evaluation supplies it for $TB=(1\to B)$ when the required rules are public. The constant jet satisfies the same eleven fields yet kills a loop whose transport swaps sheets.
* [JetSeparation](proofs/agda/Wall1/JetSeparation.agda) gives opposite outcomes for two families with the jet and base fixed. [PaymentCode](proofs/agda/Wall1/PaymentCode.agda) can represent even an impossible payment question.

The actual $M_9$ export, a witnessed client and a basis-relative non-derivability certificate are still required to establish live $M_{10}$ debt.

## 6. What independent commitments force

**Forward composition alone does not force reversibility.** [ReverseOrder](proofs/agda/Wall1/ReverseOrder.agda) proves that a first-order specialization can be reversed exactly when every argument still read by the expanded template stayed unchanged. A fresh $D$ retains the call in $D(w(b))$. [ReverseClients](proofs/agda/Wall1/ReverseClients.agda) gives a coherent forward client with evidence at $D(b)$ and none at $D(w(b))$, and a version stable under further substitution.

With $Q(y)=D(y)\to D(w(b))$, transporting the identity forward produces a reverse function. [ReverseClient](verification/paper1_two_regimes/companion/ReverseClient.agda) checks both typed composites, their beta steps back to the input and stability under mixed substitution. The [native control](verification/paper1_two_regimes/companion/routes.rs) checks permissions and endpoint bridges. The [report](proofs/agda/Wall1/Reverse.md) separates these results from an assertion of symmetric conversion.

**The multi-site conjecture is conditional.** [OriginHandoff](proofs/agda/Wall1/OriginHandoff.agda) and [OriginOverlap](proofs/agda/Wall1/OriginOverlap.agda) characterize exactly when every invariant policy accepting direct matches must accept a changed producer. In the overlap model, the producer change must agree on shared data with an allowed self-change of the consumer. A fixed-port delivery promise then yields a reverse. Faithful readback and an injective forward action give both inverse laws. [The controls](proofs/agda/Wall1/OriginLock.agda) show that one owner can already be bound and two can coordinate before sealing. If judgmental conversion already acts symmetrically, the same witness serves both slots.

**The handoff does not select Functions.** [OriginCompetition](proofs/agda/Wall1/OriginCompetition.agda) proves an exact disjunction for one pair. Uniform symmetric replay and simple arrows answer the same atomic questions in a one-input calculus. The [bare reverse](verification/paper1_two_regimes/companion/OriginClient.agda) can wait for later data. [New computations](proofs/agda/Wall1/OriginFuture.agda) defeat a finite menu on isolated pairs. [Callbacks](proofs/agda/Wall1/OriginCallback.agda) require function-like representation under a stronger coverage requirement.

**The common observation determines which comparisons remain possible.** [OriginSites](proofs/agda/Wall1/OriginSites.agda) and [OriginBirths](proofs/agda/Wall1/OriginBirths.agda) show how a symmetry preserving the older record can move a later mark. Retaining the actions and testing that mark gives a binary distinction, with distinct paths if realized as transport. Fixing the same faithful readout across all links rules out the split. [The same independent histories](proofs/agda/Wall1/OriginControls.agda) support both outcomes under different permissions. Nothing here installs Bool or a moving loop at the three-act boundary.

## 7. Can open selection expose an older symmetry?

**A fixed archived replay distinguishes information loss from the choice of representation.** The [V22 check](verification/paper1_two_regimes/retain-archive.mjs) gives two identical old readings and opposite answers to the same later swap-read query. [RetainSeal](proofs/agda/Wall1/RetainSeal.agda) shows why a coarse record fails and one bit suffices. [RetainPaths](proofs/agda/Wall1/RetainPaths.agda) also recovers the call by univalent transport. Truncating the witness space to a set still works. Keeping only loops of the set-truncated base fails.

**A bounded interaction theorem holds.** [RetainFour](proofs/agda/Wall1/RetainFour.agda) offers every permutation on the four states at equal cost. All eight winners single out one point in each old fiber. The selected command must be retained to recover which point. [The controls](verification/paper1_two_regimes/retain.mjs) include one unrelated winner that breaks inevitability and a symmetry-preserving restriction that prevents any split. [RetainFrontier](proofs/agda/Wall1/RetainFrontier.agda) gives the finite criterion. Exposure is possible exactly when some sufficient prime exposes. It is forced across ties exactly when every blind sufficient prime has a strictly better prime rival, with a separate existence check.

The [original open example](proofs/agda/Wall1/RetainOpen.agda) leaves the link from services to the old positions unspecified. V22 supplies contract variants and the new experiment supplies a command field. Neither is a recorded consequence of the three acts. When replay and composition already answer the new question, the distinction itself leaves no unpaid delivery debt.

## 8. Covariant integration, founding growth and CL5

**An invariant law can have no invariant concrete winner.** [CovariantSeal](proofs/agda/Wall1/CovariantSeal.agda) proves that an old symmetry $h$ transports the chosen command $g$ to $hgh^{-1}$. It survives as a self-symmetry exactly when $hg=gh$. [CovariantFour](proofs/agda/Wall1/CovariantFour.agda) transports the actual selection law and each chosen mark. [CovariantIntegration](proofs/agda/Wall1/CovariantIntegration.agda) proves that every four-state winner has trivial stabilizer on states. The eight named winners form two orbits of four. Rigid commutation still allows a visible flip while preventing any exposure of the hidden pair. A global section on the old unmarked family really does need the commutation square.

**A second universe code can leave every small fiber thin.** [CovariantProps](proofs/agda/Wall1/CovariantProps.agda) constructs two such models closed under both adjoints. [CovariantFirst](proofs/agda/Wall1/CovariantFirst.agda) applies the frontier proof to the creation of a new observable. In the [twenty founding configurations](proofs/agda/Wall1/Covariant.md#replaying-the-founding-experiment) the unique first payment repairs Unit. None forces a finite table of width at least two on the first open step. Eighteen reach widths two, four and six on every maximal history. An extra scale experiment forces the binary table with dependent totals at observation bounds eight and twelve, and halts at six.

**Essential use of a command leaves the origin of contextual debt open.** [CovariantAudit](proofs/agda/Wall1/CovariantAudit.agda) decides eligibility by finite closure for all word lengths. [CovariantCapacity](proofs/agda/Wall1/CovariantCapacity.agda) proves that deleting the command loses the observed distinction. The existing action bit and new command already pay the replay question. Handing off any balanced reading before its input needs at least six codes. [CovariantCL5](proofs/agda/Wall1/CovariantCL5.agda) checks a conditional hard payment for that stronger request. The same missing interface and repair work under either label. Only a separately supplied contextual classification gives live CL5 debt.

**Combining the two experiments changes the prediction.** The binary table and dependent totals already supply six slots. If both coordinates are public and finite cases compose, the receiver can tabulate all six readings before receiving the new command. [PublicCases.halt](proofs/agda/Wall1/Covariant.md#5-putting-the-two-experiments-together) proves a relative halt in that command cone.

## 9. What does opaque sealing itself require?

**The receiver theorem is exact.** In [OpaqueAccess](proofs/agda/Wall1/OpaqueAccess.agda) a receiver has an abstract carrier, a visible reader and a flip. It even knows their isomorphism class. With no chosen coordinates every uniform Boolean observation factors through the visible bit, and every function of that bit occurs. A uniform global endomap must commute with the flip. A named parameter can transform to a conjugate sibling and expose the second bit while every old reader still works.

**Opacity enforces the chosen signature.** [SealingWitness.Policy](verification/paper1_two_regimes/companion/SealingWitness.agda) varies the algebraic export flag without changing structural clauses or trace export in the pinned raw record. The [access note](proofs/agda/Wall1/Opaque.md) explains the exact scope. This provides a structural analogy with the First Cut in Paper 2. The export policy and its physical interpretation require independent justification.

## 10. Research decision and verification

Pause the finite experiments. The [next research priority](research_priorities.md) is a prospective test of the compression claim in Paper 4. If Wall 1 resumes, begin with one universe-polymorphic exported judgment. Derive its indispensable logical use and the absence of a public interface at the correct level before registering any CL5 obligation.

The latest full run passed **140 Agda modules** (13 production and 127 Wall 1), generated replay, six JavaScript tests, ten optional companion proofs and ten native probes. The finite diagnostics include [one million Unit substitutions](verification/paper1_two_regimes/image.mjs), [17,066 marked inputs plus 256 transport squares](verification/paper1_two_regimes/routes.mjs), [531,441 graph and reverse-grant combinations](verification/paper1_two_regimes/origin.mjs), [all four-state commands](verification/paper1_two_regimes/retain.mjs) and the [orbit and founding replay](verification/paper1_two_regimes/covariant.mjs) across 5,523,888 maximal histories counted over the twenty configurations. These checks establish results in the stated scopes. A general correspondence between the Rust checker and the Agda models remains open.

Run the [verification script](verification/paper1_two_regimes/verify.ps1) from the repository root. The [reproduction guide](verification/paper1_two_regimes/README.md#reproduction-and-trust-boundary) gives dependencies and optional companion inputs.

```powershell
./verification/paper1_two_regimes/verify.ps1
```
