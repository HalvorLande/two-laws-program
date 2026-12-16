# What survives a covariant commitment?

**A law can preserve every symmetry of the old record while every eligible named extension breaks one.** In the four-state experiment all eight winners have trivial stabilizer. They form two orbits. Which concrete point is marked depends on the presentation. The existence of a unique mark in each fiber is invariant.

There are two obstacles to using this result as an autonomous step from the three acts. First, the assumptions that yield a finite carrier also determine who can inspect it. With unrestricted finite cases, the whole experiment can already be run before any new command arrives. Second, checking a winner and replaying its observations can both be done without demanding a new contextual adjoint.

## 1. Integrating a parameter

[Paper 0](../../../papers/foundations_reality.tex#L251) excludes counting mere changes of presentation as differences in being. Its [selective law](../../../papers/foundations_reality.tex#L416) leaves the choice among unbeaten continuations open. To test a precise implementation, take a history $H$ with states, named operations and a public readout. A change $a:H\simeq J$ preserves the readout and intertwines the operations. Integration adjoins a named endomap $g$ and retains the old data. The witness is recoverable up to its action. No claim about retaining the original syntax or its proof term is needed.

[CovariantSeal](CovariantSeal.agda) proves the following equivalences pointwise.

$$
\begin{aligned}
a\text{ lifts to } I(H,g)\simeq I(J,k)
  &\iff k a=a g\\
  &\iff k=a g a^{-1},\\
a\in\mathrm{Aut}(H)\text{ lifts to } \mathrm{Aut}(I(H,g))
  &\iff g a=a g.
\end{aligned}
$$

`lift` and `restrict` prove the first equivalence, `canonical` and `unique` the second. `past` and `inverse` check compatibility with composition and inversion. `stabilizer` specializes the result to the same command. These are statements about maps of states over a specified old map. They assert no uniqueness of higher coherence data.

The selection component uses [TwoRegimes.Invariance](TwoRegimes.agda). A bridge must compare the two surveys, old and new tests, admissibility, payment, connection of paid clauses, proper components, costs and criticality. The recodings cover both sides. When matched commands also satisfy the square, `Law.Over.Image` gives transported eligibility, equal burden and an isomorphism of the two integrated records. This is a sufficient structural criterion. A bare bijection of names would leave these checks undone.

## 2. The actual four-state law

In [RetainFour](RetainFour.agda) the old state is $(v,b)$, its reading is $v$, and $q(v,b)=(v,\neg b)$. The new generators are all permutations at unit burden. Tests are the six balanced Boolean rows. A word uses $q$ and the offered generator before reading $v$. The selection rule compares the sets of additional executable rows. It never inspects a preferred point.

[CovariantFour.Action](CovariantFour.agda) takes **any** old automorphism $h$ preserving the old reading and commuting with $q$. It builds an actual permutation of the tests by $t\mapsto t\circ h^{-1}$. The same program on the conjugate offer computes the transported row. `bridge`, `gain`, `better` and `eligible` establish the selection law in both directions. `ties` excludes strict preference in either direction. In a general partial order this allows incomparability. Here all winners have exactly the same six executable rows and the same burden.

[CovariantIntegration](CovariantIntegration.agda) connects that proof to the integrated history. For every winner $g$,

* `At.Winner.sibling` and `eligible` transport the chosen command and the seal together. `Action.transported` sends each marked point to the corresponding mark.
* `At.Winner.trivial` shows that any surviving automorphism fixes every state. It fixes the unique marked point over each visible value and then its partner by commutation with $q$.
* `lost` and `no-renaming-over-id` distinguish the two ways to compare branches. The flip gives an isomorphism to its conjugate. No isomorphism to that sibling lies over the identity on the old states. `changed` shows that the marks reverse in both fibers.
* `no-fixed-winner` rules out a single-valued equivariant choice of a **concrete** winner at this old history. Such a choice would have to be fixed by $q$. Choosing an orbit or enriching the history changes that question.

The [finite check](../../../verification/paper1_two_regimes/covariant.mjs) tries all 24 commands against all four old automorphisms. Write the images of $00,01,10,11$ using digits $0,1,2,3$ in that order.

| Orbit | Named winners |
|---|---|
| 1 | `0231`, `0312`, `2130`, `3102` |
| 2 | `1203`, `1320`, `2013`, `3021` |

There are two classes under precisely these recodings. Counting eight ontologically different outcomes would overcount. A quotient retaining only the common capability profile would identify even the two classes. A further quotient in a different calculus needs its own justification.

### Why commutation sometimes is mandatory

A global operation on the **old unmarked family** must transport to itself around an internal old loop. In that problem the square has $k=g$. [Paper 1 on binary trace](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L136) explicitly tests this requirement. For a family of **extensions carrying a chosen parameter** the square instead relates two parameter values. This is the distinction between a section and the total family of choices. The second construction by itself gives no section of the first.

`CovariantFour.Rigid` restricts the offers before selecting again. The visible flip wins. Every word remains invariant under the hidden flip, so no such word exposes the pair. Growth in the visible coordinate survives. The [frontier criterion](RetainFrontier.agda) still applies, and its exposure premise fails. The stronger restriction is additional to equivariance of the eligible set. Whether it is required depends on the declared domain of the new operation.

Companion sources checked alongside the local papers, with paths relative to this repository, are

* `../coherence-depth/paper/1_coherence_depth_LMCS.tex` lines 141–162 and 250–261, and `../coherence-depth/agda/Metatheory/AdjunctionBarrier.agda` lines 85–107 on the global trace and conjugation.
* `../book/appendices/app_a_two_laws_formal_axioms.tex` lines 98–169, 704–731, 765–781 and 854–865 on public signatures, the quotient used to count branches, sealing and recoding. Retaining a verified generator is compatible with the seal. The signature and verified equations still have to be justified. The companion hard rule halts on a certified clear ledger. The open experiment studies a separate research variant.
* `../atomic-m1-integrated/docs/open_s0/sealed_extension_v23/law_audit.md` lines 11–65 on the distance between raw permutations and certified public use.

The Agda model gives a concrete equivariant law and a rival rigid contract. It does not certify any of the 24 permutations as new declarations in the companion checker.

## 3. The first small carrier

At $B_3$ the pair required by the old exposure test is missing. [CovariantFirst.Thin](CovariantFirst.agda) proves that every test agrees on $x$ and $h(x)$ when the old carrier has at most one point. The open universe permits new codes. A new code need not supply two elements of one small type.

[CovariantProps](CovariantProps.agda) gives two Cubical controls. `TwoCodes` represents precisely the empty and unit types up to equivalence. `Props` ranges over all small propositions. Both distinguish the empty code from the unit code, represent dependent totals and sections, and satisfy the [substitution closure](SubstitutionObjects.agda) on represented inputs. Every represented fiber remains a proposition. `no-two`, `no-four`, `fixed` and `no-motion` rule out the needed carrier or a moving action there. `no-reflection` rules out reflecting the code distinction into a represented small object by a silent change of levels. These are controls on the public range of representations. They place no restriction on what the ambient universe may contain.

Conversely, `Supply.four` constructs a representation of $2\times2$ from a represented binary type and dependent totals. `from-closure` obtains it from Unit, the binary type and full substitution closure. `Realized` transports the preserving, moving flip to any such representative. Its existence in the model leaves public command rights to be proved.

### Using the same ranking proof before a pair exists

[RetainFrontier.Filter](RetainFrontier.agda) factors out the proof for any property preserved by strict Pareto improvement. [CovariantFirst.At](CovariantFirst.agda) takes the property to be a new executable test meeting a stated condition. The condition is evaluated **after** ranking. In a finite covered, decidable, clear cone

1. Some winner meets the condition exactly when some sufficient prime meets it.
2. Every winner meets it exactly when every sufficient prime missing it is strictly beaten by some sufficient prime. Check existence separately.
3. A proposal replaying all its observations in the old basis cannot win. If every proposal missing the condition replays this way, the condition is forced at any advance.
4. An affordable admissible fresh test rules out a halt. This can constrain the endpoint of a maximal run even when its first step is unconstrained.

The converse of the alias test is the problem. A new service can be useful while the only finite table is Unit. The `prefixes-only` laboratory admits generic totals and sections in either order. Their reusable services are separately observable.

### Replaying the founding experiment

The [diagnostic](../../../verification/paper1_two_regimes/covariant.mjs) rechecks all 20 stored census digests and history counts. It starts at the recorded three acts. In every configuration `E` is the only eligible **debt payment**. It repairs the linked Unit elimination problem. The executable observation profile is unchanged. Only then is the ledger clear. The table below counts configurations, with the first decision measured from that clear stage.

| Gain | Possible first | Forced first, with advance | Every maximal history eventually | Never |
|---|---:|---:|---:|---:|
| A finite width other than one, including zero | 19 | 10 | 19 | 1 |
| Any finite width at least two | 18 | 0 | 18 | 2 |
| $F_2$ | 18 | 0 | 18 | 2 |
| $F_4$ | 13 | 0 | 18 | 2 |
| $F_6$ | 9 | 0 | 18 | 2 |

$F_n$ records an executable finite table of width $n$, primitive or derived. This measures one observable family. Other structures could supply distinctions. A width alone certifies neither a new primitive type nor permission to offer every permutation. The traversal sums 5,133 state visits and 5,523,888 maximal histories across configurations, counting multiplicities where branches meet. These totals measure the bounded search, with no probability interpretation.

* `cost-6-scale-1` has one history, `E` then `F0`. All 18 remaining packages fail sufficiency. The only finite widths are zero and one.
* `cost-7-scale-2` has three first open choices, `F0`, `D0+F2` and `D1+F2`. Eleven of sixteen maximal histories reach a plural table on that step and five on the next. All reach widths four and six.
* The distinction between immediate and eventual forcing survives every tie in the replay. The two negative configurations rule out an unconditional endpoint theorem across this family.

### A positive interval and its cost

Hold the `cost-7-scale-1` grammar and per-package budget seven fixed. Vary the observation bound $W$ on table sizes, including intermediate ones, and the scale $d$ in $d\,|\Delta|\geq\text{cost}$. For $W=8,12$ the only package with strictly more gains than cost is `D0+F2`. A generic total costs four and the binary table costs three. Together they earn the service and widths two through $W$, hence $W$ gains. At the first open step,

$$
\begin{array}{ll}
0\le d<7/W & \text{relative halt},\\
7/W\le d<1 & \text{sole winner } D_0+F_2,\\
1\le d & F_0\text{ is among the winners}.
\end{array}
$$

The script checks every cost-to-gain breakpoint using integer products. Sufficiency is constant between consecutive breakpoints. At $W=6$ there is no interval forcing this binary package. At $d=7/8$ the same grammar halts at six and uniquely advances at eight and twelve. This provides a target-blind positive example conditional on prices and observation scope. There is no derivation here of the favorable scale or cap from the three acts.

## 4. Does exercising a winner generate CL5 debt?

### Verification and delivery

[CovariantAudit](CovariantAudit.agda) proves an executable decision procedure for actual `RetainFour.Rule.Eligible`. Represent a binary observation by its four responses. Start from the old reading, close under precomposition with the two commands, and insert only previously unseen rows. The inventory of 16 rows bounds the number of insertions. `Work.search` proves that stopping at closure accounts for **arbitrary word length**. `Check.sound` extracts a word, and `complete` proves every word is covered. The existence of the original equal-cost full competitor then gives

$$
g \text{ is eligible}\ \iff\ \text{all six balanced readings are executable}.
$$

`Check.full` returns actual programs from a winner. `wins?` decides the whole ranking question by finite tables. The check does not presume that an enumeration of arbitrary programs terminates. This supplies an alternative to invoking a generic operation on open contexts during this finite audit. The metatheory still uses functions to prove correctness.

[CovariantCapacity.Chosen](CovariantCapacity.agda) establishes a genuine deletion result. The program issuing the new command once distinguishes the two archived actions. Without that command no old unary word does. Yet the action bit, its evaluator and the new reading already give a composite answering the replay request. [CovariantCL5.Following.delivered](CovariantCL5.agda) rules out live CL5 debt on that one-question ledger for **every** proposal. Deleting an object command tests a different necessity from deleting a logical operation used to verify an exported judgment.

### A stronger client and an exact size bound

Suppose a receiver must get one code for any executable balanced reading **before** the state is supplied, with a single evaluator for every code and state. The six readings include the old one. The first three responses identify each balanced row. `Bound.All.retract` recovers each of six indices after preparation. `Bound.too-small` rules out every carrier injecting into fewer than six slots, even with an unrestricted decoder. `no-unary` rules out a decoder depending only on the code or only on the state, regardless of size.

Six slots suffice. `tabulate` also works with padding given a retraction and joint lookup. For extensional codes, `Following.Parameter` gives evaluation, pointwise uniqueness and naturality under parameter substitution for the represented rows. The family contains six of the sixteen Boolean functions on four points. This restricted property supplies no general dependent product.

`Following.Register` runs a controlled hard step. **Assume** the stronger client is registered, its old carrier is restricted to four slots and the whole extensional six-row service is an admissible atomic repair. `missing` proves old underivability and `accept` supplies [LawV2.AcceptS0](../LawV2/SelfContainmentGenerativity.agda#L278), including actual use of the paid declaration. `selected` and `Next` give a hard selection and a clear complete inherited survey. There is one question and one repair. The audit of fresh successor questions remains external.

Hold all this fixed and change only the classification. `as-context` constructs `LiveCL5Debt` under `c-ctx`. `as-interface` refutes it under `c-iface`. Both runs take the same hard step. The record [LiveCL5Debt](../LawV2/SelfContainmentGenerativity.agda#L481) takes a classified obligation and underivability. It cannot certify where the classification came from.

The companion Appendix A (lines 180–238) requires a verified public use in a judgment, indispensability under removal from the adopted grammar and absence of an equivalent interface. The [contextual compiler](../LawV2/ContextualInternalizationAndCensus.agda#L138) also takes the genericity and polarity evidence as input. `none` and `positive` test its two outcomes. With both polarity flags false, the compiler emits an empty list even when genericity and missing representation are granted. A certified right use with the other positive flags gives a right obligation with its equation ports. No verified projection, polarity or Phase JG bridge has been extracted from the selected word.

## 5. Putting the two experiments together

**The strongest positive founding example would invalidate the assumed scarcity under full public cases.** The very same `D0+F2` supplies $F_4$ and $F_6$. Write $3=2+1$ and $6=3+3$ as dependent totals over two points. [PublicCases](CovariantCL5.agda) builds these codes and an extensional evaluator by nested cases. No declaration of a 24-element product is needed. If all the corresponding case rules are public, the stronger representation request is already paid.

There is a more immediate obstruction. With public access to both coordinates and finite cases, **all six readings are already old**. `PublicCases.halt` keeps the command field and ranking, enlarges the old and new observation languages by the same case tables, and proves a relative halt for that experiment. The separate finite implementation checks all 24 offers again. This halt concerns the four-state command cone alone. It makes no assertion that the full founding laboratory has no other offers.

Thus the interesting regime requires a public **access restriction** with a positive origin. A represented four-state object can be rich enough internally while a receiver initially has only the visible reading and the hidden flip. Simply discarding already exported case eliminators to manufacture a fresh gain would change the earlier commitments.

### Which uses can force a continuation?

[Continuation and late substitution](Continuation.md) checks exactly when input calibration and inversion together recover the output extension. It derives a Boolean predicate service from the word grammar with independently supplied command variables, and tests a fixed capacity bound against growing trees and reconstructed programs. The activation kind remains independent of storage adequacy.

### Next priority

The [bounded test of opacity](Opaque.md) proves what a uniform receiver can recover and checks the export policy in the pinned companion representation. Automatic extraction of the selected interface from the founding acts remains open.

[Reproduction](../../../verification/paper1_two_regimes/README.md#covariant-integration-and-the-founding-boundary) includes the complete replay and the option to print the first-hit histograms.
