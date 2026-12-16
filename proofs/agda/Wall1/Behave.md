# Delayed application and the minimum record for later calls

[Paper 1, §§3an.1–3an.8](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=151) continues [representatives inside dependent programs](Represent.md). A function need not have an old representative in order for its applications to have one. The results use the actual reductions in [ProjectStep](ProjectStep.agda), including reductions under binders. The semantic judgments below do not require an intrinsic derivation for every subterm.

## What the call promises

Write $t\Downarrow_{\mathrm{rec}}a$ for $\forall u,\ t\to^*u\Rightarrow u\to^*a$. The code calls this `Must t a`. An infinite sequence may keep ignoring an available contraction. For normal $a$, this property is exactly a path to $a$ together with confluence at $t$. Here confluence at a source means that every two finite paths from that source have a common continuation.

* [BehavePoint](BehavePoint.agda) proves that $D_v(r)=(\lambda z.R_z(v))(r)$ reaches a free name $v$ iff $r$ reaches $\star$. Recovery at $v$ is equivalent to recovery at $\star$ on the index. For arbitrary payloads, `enough` propagates recovery, including below beta. Necessity uses the inert free name.
* [BehaveFrame](BehaveFrame.agda) follows a waiting reader or Unit eliminator through further applications in function position and projections. Every descendant can meet the corresponding expression with the wait removed. If an early read wins, the packet itself can reduce to the selected letter because its index can still reach the point.
* [BehaveBoundary](BehaveBoundary.agda) proves $D_v$ cannot join any old expression. The fresh-tag test $T_h(t,u)=R_{h(t)}(C^U_{h(u)}(\star,\star))$ is stable iff every descendant of $t$ can meet every descendant of $u$. Applying the test to a constant tag can erase the distinction. A raw fork gives a delayed call with one successful path and an unrecoverable branch.
* [BehaveTogether](BehaveTogether.agda) proves this last relation on inputs is the largest reduction-closed partial equivalence contained in joinability. Equivalently the two sources are confluent and have a common reduct. The relation agrees with old conversion on old syntax. `Separation` relates the delayed function and the constant by their calls while separating the functions by the fresh probe.

## Admission, representation and minimality

Fix a finite list of Unit and payload arguments ending in a payload result. The free slots are payloads. Each ready payload recovers one free name. A ready Unit input recovers the point. Admission requires just that **each fully applied ready call recovers some name**. It quantifies over all ambient name sets, assignments and argument lists. Agreement requires the same recovered name on all pairs of calls with matching payload names and stable Unit inputs.

1. [BehaveSpine](BehaveSpine.agda) proves `Unary` admission equivalent to `Adm`, relational agreement with oneself. The generic call supplies distinct names in every payload position and the point for each Unit input. Its path to a selected slot specializes to arbitrary payload terms whenever each Unit input has a path to the point. On ready calls, admission forces recovery of the name carried by that slot. `necessary` and `sufficient` characterize agreement by equality of slots.
2. [BehaveSpineBoundary](BehaveSpineBoundary.agda) shows a path to a name on the generic call suffices for a path to a name on every ready call. Even a path to the same input on every raw call may coexist with a failing branch. `Admission` in [BehaveTogether](BehaveTogether.agda) proves admission equivalent to generic reachability **and** confluence at each ready call. `Independence` separates these premises. `Test` proves the one fresh probe on generic calls is complete for comparing admitted programs.
3. [BehaveSpineCount](BehaveSpineCount.agda) builds actual lambda terms for all labels. For $n$ original payload names and $k$ payload arguments exactly $n+k$ records are necessary and sufficient. `Count.minimum` allows the recorder to inspect the proof of admission. `attained` and `invariant` give a complete record. Here $n$ includes the two fixed names counted separately in §3am.7. There are no admitted selectors for $n+k=0$.

## Why repeated inputs matter

* [BehaveFreeze](BehaveFreeze.agda) suspends an arbitrary raw term inside a normal form. Closing one free index to the old Unit point releases the term. A diagonal probe is stable before the assignment and stable afterwards iff the original term is confluent. The [raw fork](ProjectKlop.agda) witnesses failure.
* [BehaveSafety](BehaveSafety.agda) characterizes substitutions preserving **all** raw stable results. This is equivalent to preservation of source confluence, also under every finite lift. The key is the diagonal test with the inert tag $E(t)$ supplied just one argument. Identity, composition, binder extension and split renamings preserve the property. No such substitution can send a variable to a term reaching $\star$.
* [BehaveApart](BehaveApart.agda) guards the suspended fork by a marker. The guard preserves confluence while a confluent marker cannot reach the point. Reaching the point releases the fork. Consequently safe substitutions preserve nonjoinability between confluent sources. `finite-safe` and `finite-only` prove that a renaming between finite name sets is safe exactly when injective.
* [BehaveAlias](BehaveAlias.agda) proves that on a nonempty source, preserving recovery of some payload name for all raw terms amounts to raw stability preservation plus ready images. More sharply, `Example` supplies a program at every argument-list shape, with two distinct original slots. It recovers the first name on the generic call and on every ready assignment where the two images cannot meet. Giving both slots the same name destroys recovery. The generic test classifies admitted programs and cannot certify admission by itself.

### A finite family of tests for a restricted input class

[BehavePanel](BehavePanel.agda) requires only that the ambient names have decidable equality and that supplied ground terms are convertible by the old rules to the specified names or point. Mixed code, repeated names and infinite ambient sets are allowed. Write $m=n+k$ and let $L$ be the $m$ slots. For each $0\leq j\leq m$ and $c:L\to\mathrm{Fin}(j)$, test the generic call with names reassigned by $c$. Redundant labellings are harmless.

* `Check.necessary` and `Check.sufficient` prove that these tests exactly cover recovery on this input class. `cover` factors the name map through one finite test and a split injection. Raw safety transfers the answer along the injection. Old conversion transfers it to the actual call.
* `Check.identifies` selects one fixed slot for all such calls. `original` reflects the sample test back through the slot enumeration. `peaks` and `admit` reduce the tests to one generic path and confluence at the finitely many sources.
* `Check.restrict` proves full admission implies a passing panel. The reverse for all ready inputs is open. The finite set of inputs gives no reduction-length bound or general decision procedure.

## Dependent use and function arguments

* [BehaveRelation](BehaveRelation.agda) defines partial equivalence relations closed under reduction, old conversion and the waiting operations. Unit, payload names, dependent functions and dependent pairs satisfy these laws. `compare` proves the point test for functions in the domain.
* [BehaveEnv](BehaveEnv.agda) relates assignments and interprets families that transport across related assignments. `Maps` requires precomposition to preserve related environments. The rules include identities, composition, weakening, lifting, a single substitution and simultaneous substitution of terms and their family.
* [BehaveDependent](BehaveDependent.agda) constructs dependent products and sums. `Rules` proves abstraction, application, pairing and both projections with the actual substituted fibre. `guard` only requires family coherence at admitted assignments.
* [BehaveSection](BehaveSection.agda) proves dependent Unit elimination and comparison by evaluation at the point for functions already in the domain. `lift-delay` and `lower-delay` prove $D_t=K_u$ in the dependent function relation exactly when $t=u$ in the point fibre.
* [BehaveBridge](BehaveBridge.agda) identifies fully applied comparison with iterated function comparison. A higher-order client supplied a delayed identity with no old representative recovers every supplied payload name. The $n+k$ count concerns first-order argument lists.

## Reproduction

Run `.\verification\paper1_two_regimes\verify.ps1` from the repository root. The 17 modules above use `--safe --without-K`. The [finite reduction experiment](../../../verification/paper1_two_regimes/behave.mjs) traverses 8,003 states and 28,984 edges, separately checking finite prefixes of the infinite obstruction. The [optional native replay](../../../verification/paper1_two_regimes/companion/behave.md) distinguishes all eight opaque calls from the constant and checks 24 dependent lifts. It supplies no native implementation theorem.

## Proposed next proof, still open

The remaining question is whether an input that needs a reader step to recover its name or point can generate a failing branch invisible on every name assignment. Keep the same decidable ambient names throughout. A negative example must pass **all** identifications, including repeated names.

For a positive proof, try a parallel replacement relation $a\triangleright b$. Mark occurrences of actual arguments, allowing separate copies to reduce independently. Replace a marked occurrence by its recoverable name or point. Beneath a binder, require the marked computation to be a weakening from the original context or supply evidence that recovery survives substitution for the local variables. Arbitrary recovery in the open body is too weak by [BehaveFreeze](BehaveFreeze.agda).

The target step is

$$
a\triangleright b,\quad a\to a'
\quad\Longrightarrow\quad
\exists b'.\ b\to^* b'\ \land\ a'\triangleright b'.
$$

Each replacement is itself a reduction. The displayed step would therefore transfer recovery from the name instance to the actual call by induction on its finite prefix. Two cases deserve separate proofs.

1. **Different copies of the same index or annotation.** The read rule tests literal equality. After replacement the copies may have different markings. Try taking their union. If one mark lies inside another, reducing inside preserves the outer recovery target. Check the weakening requirement separately for the copies of $A$ under the motives.
2. **A whole packet replaced by its name.** A read on the original side might then have no matching read. Prove that recovery of a packet forces its internal index to recover the point and its first letter to recover the packet answer. The other side could then reset. Check the same issue when only the inner scrutinee of the packet is marked.

The step and both critical cases above are research targets. The verified finite theorem uses old conversion instead.
