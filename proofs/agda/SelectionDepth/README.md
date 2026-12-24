# What must a record preserve, and when does a coherence check force a choice?

## Representation and minimality

[Paper 0 §4](../../../papers/foundations_reality.pdf#page=10) starts with questions about events at finite resolution. The reader knows the candidate labels. A report may reveal which labels are possible, which one was realized or both in combination with other reports. The reader gets neither the possible set nor the realized label as side information.

| Result | Checked argument |
|---|---|
| Necessity | [ReportBound](ReportBound.agda) checks four legal registers, separation by singleton events and a pigeonhole proof. Even arbitrary decoders of one nonempty subset cannot recover all answers (`one-impossible`). |
| Sufficiency | [RegisterTests](RegisterTests.agda) reconstructs a unique support and mark from finite Boolean tests and proves the converse. `Adjacent.to-image` and `Adjacent.from-image` equate consistency under pullback with projection of supports and marks. |
| Histories | [HistoryRepresentation](HistoryRepresentation.agda) reconstructs a prefix system for a decidable language with a valid finite mark. `System.residual` handles continuations when a label has at most one successor per state. `Factor` proves unique factorization of invariant observations. `Register` witnesses both losses of information. |
| Exhaustiveness | [OutcomeReports](OutcomeReports.agda) classifies nonempty subset reports commuting with surjections. `Minimality.Family.Necessity.necessary` finds both kinds in every adequate searchable family. `pair-adequate` proves sufficiency. |
| Independent check | [EventQuestions](EventQuestions.agda) drops the subset format. The normalized monotone Boolean questions commuting with pullback are could, did and must. The two complement decoders and four non-recovery results yield exactly two information classes. |
| Changed target | [EligibilityReports](EligibilityReports.agda) permits an independently visible eligible subset containing the mark. `Enriched.exactly-three` classifies reports as the mark, eligible set or full support. |

The subset proofs compare membership by mutual implication. On discrete carriers the unmarked binary membership test determines every report. The two-way classification assumes this one test is decidable. Extracting witnesses from an adequate family uses searchable indices and a decision per report. The enriched classification uses a Boolean eligibility predicate, two binary decisions and finite search. The paper combines the adjacent-level calculations into a finite tree. Its [trial register](../../../papers/foundations_reality.pdf#page=29) and the further premises connecting reports to explanation are arguments in the manuscript.

To replay these six modules from `proofs/agda` with Agda 2.8.0, run the following PowerShell commands. They use only built-ins and sibling modules.

```powershell
foreach ($name in 'RegisterTests','ReportBound','HistoryRepresentation','OutcomeReports','EventQuestions','EligibilityReports') {
    agda --no-libraries --safe --without-K --ignore-interfaces -i . "SelectionDepth/$name.agda"
    if ($LASTEXITCODE -ne 0) { throw "Agda failed on $name" }
}
```

## Applications to Papers 2–5

| Checked module | Scope |
|---|---|
| [NaturalProbability](NaturalProbability.agda) | Natural probability on bare finite registers, obstruction without a mark and recovery from a fixed source |
| [LocalCertification](LocalCertification.agda) | Strongest positive and negative certificates, refinement, finite classification and the difference between individual and uniform recovery |
| [AgencyMemory](AgencyMemory.agda) | Minimal deterministic future profiles, adaptive public experiments and a targeted reset |
| [PolicyIdentification](PolicyIdentification.agda) | Three fixed or two adaptive comparisons given the ordered row forms, including the strict numerical examples |

The [research log](../../../verification/finite_reports/README.md) gives replay commands and separates these four applications from the six representation modules above. The two related Paper 1 proofs use the existing [Wall 1](../Wall1/README.md) interface.

## Selection depth and uniform choice

**A binary comparison can destroy the last uniform way to select a continuation.** In the example below the unary problem has a unique winner. Imposing the comparison leaves two valid seals, yet no presentation-independent function can pick one over all unmarked inputs. A single point of the input is exactly enough to make the choice. All the higher trace in the example can then be reconstructed up to contractible choice.

This is a conditional connection between the two papers. A second experiment gives an indefinitely extensible system with a genuine three-layer comparison at bounded cost. So nontrivial transport and finite cost alone do not imply the proposed universal theorem.

[Does local sealing force an open box?](Locality.md) tests the stronger assumptions of locality, opacity and preservation of every past. It compares the open and closed versions of the same cube and tests what follows if every lower proposal must extend.

## 1. What would have to be unified?

[Foundations, §§1 and 3](../../../papers/foundations_reality.tex#L175) distinguishes what can be admitted from what enters realized history. Its [exhaustiveness theorem](../../../papers/foundations_reality.tex#L415) concerns uniform reports on finite records. Its [discussion of local satisfiability](../../../papers/foundations_reality.tex#L531) places the depth theorem within the constitutive role.

[LMCS, §5](../../../papers/1_coherence_depth_LMCS.tex#L2083) counts the old opaque interfaces that an obligation irreducibly uses. The [conclusion](../../../papers/1_coherence_depth_LMCS.tex#L2960) gives $d_{\rm obl}=2$ and $d_\mu\leq 2$ for the fixed calculus. The first concerns exact spaces of witnesses. The second bounds the arity of primitive fields in minimal public signatures. Neither counts axioms, steps of time or bits of choice.

The proposed grid helps separate questions, but it cannot prove independence as given. A common condition $C\Rightarrow(P\land Q)$ allows either off-diagonal outside $C$. Static mathematics can describe all possible seals without distinguishing an actual run. It falls outside the target of the foundations argument. And an identity theory alone specifies no filtration of sealed extensions from which to read $d$.

## 2. One object for checking and committing

Take a history $H$ of sealed interfaces with current library $B(H)$. Fix the same candidate schemas $X$ at each depth, allowing an impossible realization to have an empty fiber. Put

$$
A_j(H)=\sum_{X\in C(H)}\mathrm{Real}_j(H,X).
$$

A member contains the proposed content and its structural witnesses. At a provisional depth it can still fail a later check. Write $Q_H=S_H\land P_H$ for sufficiency and primeness. With $y\prec_H x$ meaning that $y$ strictly outranks $x$, form the possible steps

$$
W_j(H)=\sum_{x\in A_j(H)}
Q_H(x)\times\neg\sum_{y\in A_j(H)}
\bigl(Q_H(y)\times(y\prec_H x)\bigr).
$$

This implements the [local eligibility schema](../../../papers/foundations_reality.tex#L711). The order and both filters can depend on the whole public history. Their specific content is a parameter.

Given a winning step $w$ with underlying extension $x$, set

$$
H'=I(H,x)=H\mathbin{\cdot}\mathrm{Seal}_{B(H)}(x),
\qquad
B(H')=\operatorname{cl}\bigl(B(H)\cup S(\mathrm{Seal}_{B(H)}(x))\bigr).
$$

Here $S(L)$ denotes the [opaque public interface](../../../papers/1_coherence_depth_LMCS.tex#L742) of a layer. The chosen seal is the event added to the history. There is no further operation that chooses a separately computed next library. A **realized** finite history is a *specified term* of the corresponding run type. Constructing the type of all runs does not specify such a term. Equally, proving a proposal sealable does not commit it.

[Closure.agda](Closure.agda) defines the general process, its finite runs and the candidate-indexed specialization `Sealing`. It leaves the update abstract. [Commitment.agda](Commitment.agda) supplies an actual history type with a retained choice and a dependent next request.

## 3. A comparison that removes every uniform choice

Let the first old layer export an unmarked two-element carrier $U$ with an action $s$. Let a second layer supply an action $t$ on the Boolean target. Consider a proposed map $f:U\to\mathbf 2$. Unary checking accepts any map. The additional comparison is

$$
t\circ f=f\circ s.
$$

[Alignment.agda](Alignment.agda) proves that this is equivalent to the transport check in the function family along the simultaneous path $(\mathrm{ua}(s),\mathrm{ua}(t))$ for equivalences $s,t$.

**Why two sites?** In the generic schema vary the two old actions independently. For $U=\mathbf 2$ and $f=\mathrm{id}$, the pairs $(1,1)$ and $(\mathrm{swap},\mathrm{swap})$ pass, while $(\mathrm{swap},1)$ fails for this $f$ even though it admits constants. No conjunction of two independent single-site tests on the same $f$ has that behavior. This is a statement about the schema before specialization. Hardcoding one of the actions can change support.

Now specialize to two swaps. The target has a named zero for use by the policy. On the source we have the propositional truncation of an identification with the two-point swap diagram. We know such coordinates exist without being given an enumeration. The policy treats each proposal as atomic and sufficient, and prefers a constant-zero initialization if available. This preference is an experimental choice. It only uses the target label.

| Map in temporary coordinates | Unary status | After the comparison |
|---|---|---|
| Constant zero | Unique winner | Rejected |
| Constant one | Outranked | Rejected |
| Identity | Outranked | Eligible |
| Swap | Outranked | Eligible |

Both survivors were already well typed. They become eligible because **another proposal** is removed by the comparison. Filtering just the unary winner would give the wrong answer.

**Theorem.** Over this family of unmarked sites, for every contractible higher completion of each binary seal, the type of fully certified eligible steps is naturally equivalent to $U$. It is merely inhabited at every site. It has no uniform section over the sites.

**Proof.** The equation $f(sx)=\neg f(x)$ forces the two outputs to differ. Each survivor therefore has a unique zero. Conversely, given $u\in U$, assign zero to $u$ and one to $su$. These operations are inverse. Both survivors have contractible eligibility proofs. Appending contractible trace preserves the equivalence. Thus for every such completion,

$$
W_{\mathrm{full}}(U)\simeq
\{f\mid f(sx)=\neg f(x)\ \text{for all }x\}
\simeq U,\qquad f\longmapsto f^{-1}(0).
$$

Swapping the input alone is an automorphism of the old diagram. A uniform winner would therefore give a point of the input fixed by swap. There is no such point. The Agda proof constructs the loop using univalence and derives the contradiction by transport. Conversely, any extra context providing a point gives a winner. This proves necessity and sufficiency of an origin **relative to the unmarked past**. ∎

The two symmetry tests have different domains. The simultaneous comparison constrains each candidate. Relabeling the input alone transports one candidate to another and constrains any *uniform selector*. Imposing the latter as another fixed-point condition on each candidate would empty the cone. The two alignments are distinct over a fixed past and exchanged by a change of coordinates. An orbit, a distribution and a particular realized alignment answer different questions.

The no-section result is independent of the ranking. Even a generic rule required to return a seal only on *merely inhabited* cones would restrict to a forbidden section here. The preference for zero makes the change in eligibility visible.

The converse loss of information is visible in the same experiment. For $(s,t)=(1,1)$ and $(\mathrm{swap},1)$ the chosen map is constant zero in both cases. The first admits every map, the second only constants. Retaining the chosen map alone loses which alternatives were possible.

The next request in `At.system` asks which input maps to zero under the committed map. Its answer is now forced. The first commitment has changed what the later library can recover. This protocol stops after that answer. The general run theorem below allows arbitrary finite lengths.

### A converse that tests for a third choice

Give each binary alignment $a$ an arbitrary additional obligation type $T(a)$. It might be impossible, uniquely solvable or have several solutions. Rank through the same public map. Let $W_T$ be the full type of eligible steps including all that evidence. There is a canonical map $\rho:W_T\to U$ reading the unique zero of the alignment. Then

$$
\boxed{\quad \rho\text{ is an equivalence}
\quad\Longleftrightarrow\quad
\prod_a\operatorname{isContr}(T(a)).\quad}
$$

**Proof.** Every available lift of either alignment wins because no legal rival can be constant zero. Forgetting the eligibility proof therefore gives $W_T\simeq\sum_a T(a)$ even if some fibers are empty. Under this equivalence $\rho$ is the projection to $a$ followed by the alignment-to-origin equivalence. Cancel the outer equivalences. The remaining projection is an equivalence exactly when each of its fibers $T(a)$ is contractible. See `At.Residual.sufficient` and `At.Residual.necessary` in [Commitment.agda](Commitment.agda). ∎

This precisely tests when one mark recovers the *entire* step. If a higher constraint removes one alignment, some mark is no longer possible. If it adds an independent bit, the same mark admits two completions. A policy that systematically excludes some binary alignments can conceal such failures. Even here, two completions would establish extra information, with no automatic implication that they serve a third explanatory role.

**Control.** In the [LMCS endomap example](../../../papers/1_coherence_depth_LMCS.tex#L2852) the same old carrier occurs on both sides. The identity is a uniform survivor, even though the binary comparison still excludes constants. That example alone cannot establish a need for symmetry breaking. The independent source, fixed target and demand for a particular outcome matter here.

## 4. How much of selection stabilizes?

Here are two answers, depending on what a later observer can ask.

**An eligibility question.** Let $r:A\to B$ forget detailed checks. Add a separate always-admissible fallback, and let exactly the rivals passing a public test $T$ outrank it. The fallback wins on the detailed cone exactly when

$$
\mathrm{NoHit}_r(T)=\prod_{a:A}\neg T(r(a)).
$$

For all small type-valued tests on $B$, agreement with the coarse cone is equivalent to

$$
\prod_{b:B}\neg\neg\operatorname{fib}_r(b).
$$

**Proof.** A coarse absence of rivals always implies a detailed absence. For the converse, if $T(b)$ holds but no detailed rival exists, any lift of $b$ would give a contradiction. Double-negated existence of the lift rules this out. In the reverse direction use the test $T(y)=(y=b)$. A provably empty fiber would let the fallback win only on the detailed side. This proves both directions constructively (`Tests.detect` and `Tests.reflect`). With decidable fibers this reduces to coverage. With fewer permitted tests the converse needs a separate argument that they distinguish the missing alternatives.

This result detects availability. It cannot see the difference between one witness and two witnesses for the same option. In particular, observing one policy can hide a real depth change.

**A full history.** Suppose the candidate-wise restriction maps at every history are equivalences for $k\ge 2$, as in the [fixed LMCS theorem](../../../papers/1_coherence_depth_LMCS.tex#L224). Suppose the filters, ranking and public update on detailed realizations are obtained from the binary data by restriction. This includes evaluating any higher fields by their canonical reconstruction. It excludes reading hidden proof syntax, and it requires that changing presentation preserves the set of competitors.

Then, for every length $n$ and endpoints $H,K$,

$$
\mathrm{Runs}_k(n,H,K)\simeq\mathrm{Runs}_2(n,H,K).
$$

**Proof.** Sum the restriction equivalences over the unchanged schemas. Every detailed rival projects to a binary rival. Every binary rival lifts, so a candidate cannot become eligible by losing a competitor. The equivalence therefore restricts to eligible steps. Their public successors agree. At length zero both run types are $H=K$. At a successor length take the dependent sum of the step equivalence with the run equivalence at its common successor. This proves the claim (`Rule.steps` and `Sealing.Local.Depth.histories`).

This compares *possible* finite commitments, including ties and empty cones. It supplies neither a policy selecting one run nor a guarantee that growth continues. Depth two places no bound on the age of the history consulted by the policy.

[Commitment.agda](Commitment.agda) also checks a concrete higher grammar. Each new entry consists of a free endpoint $y$ and a dependent path from an existing boundary $x$ to $y$. This total type is contractible. Later entries may depend on the earlier choices, so induction gives a contractible telescope. A prescribed endpoint changes the problem. The [LMCS horn analysis](../../../papers/1_coherence_depth_LMCS.tex#L2167) is needed to justify the corresponding hypothesis for its structural obligations. The present modules do not establish a raw elaboration or historical-support theorem for translating this experiment into that calculus.

## 5. A bounded counterexample at depth three

[Third.agda](Third.agda) uses three independent opaque exports $a,b,c$ acting by permutations on a three-element type. A proposed permutation $f$ can be sealed exactly when

$$
f(abc)=(abc)f.
$$

The partial checker has all proposals before the joint test. At depth three it adds the displayed equation, with both composites prescribed. Higher stages add nothing. The actions move points, and conjugation can change the proposal. Each check takes three pointwise comparisons. The system admits every triple as a seed. At each step append $a$ if it passes and the identity otherwise, retaining the previous history. This always extends the history. The last three exports for the next step are $b,c,f$.

Every pair of old exports admits every $f$ under some completion. Solve for the remaining permutation so $abc=1$. Yet $f=(12)$ fails for $(a,b,c)=((23),1,1)$. Thus any conjunction of pairwise predicates on those unchanged exports and $f$ would accept a forbidden triple. In this support filtration the depth is exactly three. The check even changes the selected result from $(12)$ at $((12),1,1)$ to the identity at $((12),(23),1)$.

This lower bound concerns public dependence. A machine can multiply permutations two at a time. Exporting a new summary or allowing shared hidden witnesses changes the interfaces in the claim. The group calculation also works with univalent paths by interpreting the composite as an equivalence and using conjugation on endomaps. The Agda counterexample itself checks the finite permutation version.

The extra rule is a **closed** joint comparison, outside the [LMCS grammar](../../../papers/1_coherence_depth_LMCS.tex#L2099). There is no free face to compute. The same construction with any fixed number of factors shows why bounded local cost gives no distinguished upper bound of two. A third finite comparison need never start a regress.

## 6. What the calculation explains

The strongest link here is between **coherent admissibility and the possibility of choosing naturally**. The very comparison that makes unary data inadequate can remove every uniform way of naming an outcome. Once an origin is supplied, the entire eligible seal follows up to contractible choice. This is a precise sense in which checking and committing do different work in one extension.

The proof assumes a request for one concrete outcome. It cannot explain why there is a realized occurrence, or prove that all explanatory questions reduce to two. A symmetry-respecting law of possible outcomes remains available when a deterministic choice does not. Moreover, on unmarked cycles of size $m>1$ the same equation $f(sx)=f(x)+1\bmod m$ admits $m$ alignments, one for each possible origin. Binary comparison does not count the alternatives.

A stronger unification would have to explain why the relevant histories necessarily expose a family with no uniform choice, why one outcome must be retained, and why every further structural obligation has a free face or an equivalent reconstruction. The two papers supply different parts of that picture. The bounded counterexample shows exactly where a general derivation still needs a premise.

## Replay the four selection depth modules

From `proofs/agda` with Agda 2.8.0 and `cubical-0.9` registered, run

```powershell
agda -l cubical-0.9 -i . SelectionDepth/Commitment.agda
agda -i . SelectionDepth/Third.agda
```

The first command also checks [Alignment](Alignment.agda) and [Closure](Closure.agda). All four modules use `--safe`. [Third](Third.agda) uses `--without-K` and built-ins only. Agda checks the generic operational theorems, the two-point model, its finite free-endpoint completion, the three-point counterexample, the preservation and lifting results, and the finite equations for the closed cube. The extensions to larger cycles and longer products are arguments on paper.
