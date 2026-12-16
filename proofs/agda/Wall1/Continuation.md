# When does a public receipt have to support continuation?

**15 December 2026 · Paper 1, Technical Postscript 3e–3f**

[Read the continuation proof](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=20) · [Read the delayed substitution proof](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=21)

The [first history result](../../../verification/finite_reports/README.md) distinguished six finished questions from twelve prefixes. This investigation asks what earlier uses force the difference, how much raw syntax a receiver can substitute for a better receipt, and what changes when the program has open command positions.

The main finding is conditional. **Two independently exercisable operations on the same receipt entail continuation.** Separately, late substitution yields a family of services that no one finite store can implement. The countermodel at the end explains why a new universal type former still requires a further argument.

## 1. Deriving a right from two other uses

Write $T$ for the transformation represented by a discarded word, $g$ for a winning command and $q$ for the hidden flip. The recipient can read the first coordinate of $T(z)$ on any admitted input. A receipt may contain padding and the sender need not choose a canonical representative.

| Extra use after erasure | Exact number of distinguishable receipts | Reason |
|---|---:|---|
| Prepend any word in $q,g$ | 6 | Pullback preserves the six signed coordinates. |
| Invert the transformation | 10 | The two readings expose one sign at rotation zero and two at either nonzero rotation. |
| Invert and prepend $g^{-1}$ on reusable receipts | 12 | Invert, prepend at the input and invert again. |

The last sequence represents $(T^{-1}\circ g^{-1})^{-1}=g\circ T$. The sufficiency proof implements both operations on twelve summaries. For the lower bound, even two **kinds of reading** suffice, the inverse of $T$ and the inverse of $T\circ g^{-1}$. Range over all $T$ and these are the earlier two probes with $T^{-1}$ as the prefix. Four binary evaluations distinguish all twelve. The old identity and $q$ have the same ordinary and inverse reading. Calibrating before inverse use distinguishes them.

- [OrbitRollback](OrbitRollback.agda) proves the construction for possibly noncanonical receipts in `LowerBound.next` and `LowerBound.retract`. `InverseProbes.retract` proves the weaker lower-bound premise. The six- and twelve-code services are explicit.
- [OrbitAudit](OrbitAudit.agda) checks inverse round trips and the exact ten-class quotient. It supplies a reusable inverse, with no well-defined action of prepending or appending $g$ on those ten codes.

A source being reversible does not automatically license inverse use of its receipt. [RetainFour](RetainFour.agda) scores executable tests before erasure. It has no field returning a receipt for inverse use. Even if both operations exist at different laboratories, one needs the output of one to be a legitimate input to the other.

## 2. Can the receiver just inspect the source?

[OrbitProbes](OrbitProbes.agda) gives the receiver the full word, random access by block, length, command counts and both entire reading functions. A word made from $n$ blocks of $gqgg$ or $ggqg$ has the same two readings for every choice of blocks at fixed $n$. Appending $g$ at the admitted triple 000 reads the parity of the choices.

Every exact deterministic decision tree must visit **every block on every input**. A changed block flips the required result. If the reader never visited that block it follows the same branch throughout. `Necessary.visited` produces a visit for each block, and the injection into execution positions gives the bound. A scan reaches it. This rules out a fixed probe budget, even with a different tree at each length. A sender computing the extra sign before erasure escapes the bound. The argument does not apply to an additional index already encoding parity.

## 3. Is there pressure beyond a twelve-entry table?

Allow $n$ independently bound command names, each taking $g$ or $g^2$ on the same carrier. Repeated occurrences of the same name must agree. Supply the names after storage. The word $ggX_i$ executes either the identity or $g$. Neither an instruction inspecting the choice nor a choice of orbit is needed.

- [OrbitVariables](OrbitVariables.agda) proves $g^3=1$, eligibility of $g^2$, equality of the two orbit bits, and the simulation of every program and suffix. In the version with $n+1$ late names, $X_0$ replaces every reference command, including those in the suffix. A simultaneous exchange is one old relabeling, so the reference need not have a preassigned value.
- [OrbitControl](OrbitControl.agda) constructs a program for $q^{P(x)}$ for **every** Boolean function of the bindings. Composition gives exclusive or. Conjugation and a commutator with one controlled rotation yield multiplication by one variable. These operations implement selection between two smaller programs. The resulting coverage discharges a premise left open in the abstract [delayed return model](OriginCallback.agda) for this finite Boolean example.
- [OrbitProfiles](OrbitProfiles.agda) recognizes and synthesizes all actions. The rotation is affine modulo three in the relative bits. Two arbitrary Boolean functions specify the first two signs, and parity determines the third. The proof of uniqueness works on a single parity class, so allowing all four starts at one fixed winner is enough.

**Bindings first.** Reversing the order of delivery gives a different minimum. Fix a reference $g$ and choose an initial state with $r(z)=0$ and $r(gz)=1$. Every winner allows such a state. The program $ggX_i$ followed immediately by the ordinary reading gives the $i$th relative bit. Thus an exact record made before the program is known must distinguish all $2^n$ assignments. Storing the $n$ bits suffices given the reference. `OrbitVariables.Alignment.Lower.recover` gives a retraction and `lost` excludes a record of individual orbit labels for every positive arity. Requiring invariance under independent exchanges instead restricts the observable programs to constant responses in the binding vector. That quotient leaves six finished questions and twelve actions for every arity.

**Program first.** The exact counts below are mathematical consequences of the Agda representation and separation proofs. The independent check closes the original four-state permutations at arities 0, 1 and 2 for every winner.

| Contract | Minimum at arity $n$ | 0 | 1 | 2 |
|---|---:|---:|---:|---:|
| Conditional flips with a later $g$ reading | $2^{2^n}$ | 2 | 4 | 16 |
| All programs, finished reading | $3^{n+1}2^{2^n}$ | 6 | 36 | 432 |
| All programs, arbitrary ordinary suffixes | $3^{n+1}4^{2^n}$ | 12 | 144 | 6,912 |

Each rotation coefficient has three choices and is determined by the zero assignment and the single-variable assignments. Each sign is a table of $2^n$ bits. The four states on one parity plane separate the six possible signed coordinates. The first two readings recover both signs. Requiring all nonreference names to agree reduces positive arities to one. Supplying their values before storage returns the ordinary twelve-summary upper bound.

## 4. Which internal operation has actually been forced?

An implementation meeting the conditional-flip contract can represent every predicate on the binding set. `OrbitControl.Lower` proves evaluation after abstraction, naturality under parameter substitution and uniqueness when the probe separates codes. These are external equations for the finite Boolean target. They do not give arbitrary motives, an internal abstraction rule or a universe-polymorphic product.

[OrbitArchive](OrbitArchive.agda) rules out every code carrier admitting a common finite bound across arities, even with different encoders and decoders at each arity. It gives two constructive alternatives.

1. With explicit bits, a single type of finite binary trees suffices at all arities. Each leaf stores one of twelve summaries.
2. With callable commands alone, send affine coefficients and two finite sign tables. Synthesize an equivalent word before the bindings arrive. `Opaque.Check.correct` verifies the resulting reply for every port assignment, start and ordinary suffix. The receiver uses the commands by composition.

Both alternatives use storage that can grow. They require the specified data operations to be public. The first is tested on a ledger with one registered request. Under the stated assumption that installing this service is an admissible paid clause, `Boundary.Register.accepted` gives the same repair for either activation kind. Only the contextual tag yields live CL5 debt. When the tree service is already available, the ledger is clear for either tag. No new capability is inferred from a computation cost alone.

**Where the source audit stops.** [The registered B3 client](EssentialUse.agda) asks for a section through a point and its linked computation. It grants substitution in the surrounding calculus. It supplies neither independent delayed choices of commands on a shared four-state carrier nor a public receipt for inverting composed uses. The [four-state contest](RetainFour.agda) fixes one winning command throughout a word. Its score does not authorize rebinding separate occurrences. [The contextual compiler](../LawV2/ContextualInternalizationAndCensus.agda) takes stage genericity, reindexing polarity and absence of internal representation as inputs.

**Test pursued in the [substitution investigation](Substitution.md).** Find an already verified open judgment whose substitutions survive the issuer and act on the same returned object. Check whether its original rules authorize independent late bindings and reuse at both ends. Then test representation by the tree and by reconstructed words at the judgment's actual universe level. A successful implementation blocks necessity of the proposed logical operation for that client. A positive CL5 result needs a proof excluding all equivalent licensed implementations and deriving the projection and polarity from the use. The founding acts, the four-state eligibility score and Paper 0's finite reconstruction alone supply none of those permissions.

## Reproduction

From the repository root, with Agda 2.8.0 and Node.js 24, run the following.

~~~powershell
$modules = 'OrbitRollback', 'OrbitAudit', 'OrbitProbes', 'OrbitControl',
           'OrbitVariables', 'OrbitProfiles', 'OrbitArchive'
foreach ($module in $modules) {
    agda --no-libraries --safe --without-K --ignore-interfaces -i proofs/agda "proofs/agda/Wall1/$module.agda"
    if ($LASTEXITCODE -ne 0) { throw "Agda failed on $module" }
}
node verification/paper1_two_regimes/covariant.mjs
~~~

The [independent controls](../../../verification/paper1_two_regimes/continuation.mjs) run inside the original selector after eligibility has been fixed. They include the two weaker services, all block choices through eight blocks, tied variables, a late reference and the simultaneous exchange check. The [full replay](../../../verification/paper1_two_regimes/README.md) uses the registered Cubical Agda library as well. At this stage all 150 local modules and the generated replay passed. The original census remains 5,523,888 histories.
