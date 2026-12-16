# When does a backend assignment have a public presentation?

[Paper 1, 3ah.1–3ah.6](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.pdf#page=107) · [Previous result](Return.md) · [Native tests](../../../verification/paper1_two_regimes/companion/reflect.md)

**One successful sample per declared slot suffices to reconstruct a typed public substitution**, provided the original backend assignment checks before any sampling and the sampling substitutions respect the condition below. The reconstructed body is unique at each slot. The theorem concerns fully supplied calls, including those occurring inside later types.

For example, $K:[z:U,b:P(z)]P(\star)$ asks for a body that works with $z,b$ still free. A backend may supply a function $h$ for $K$. The task is to find one four-rule body for $h(z)(b)$ which can be used throughout a dependent calculation. Finding some answer of type $P(\star)$ after setting $z=\star$ would leave the original problem unresolved.

## The criterion

Fix a translated public target context, a source signature and a checked backend assignment $H$ as in [ReflectFresh](ReflectFresh.agda). In `Backend` each image checks at the product over its own parameters, with references to earlier slots already interpreted by $H$. Each source declaration uses its slots at their declared arities. No public derivations for the images are supplied.

For each image supply all its parameters as distinct fresh variables, in order. Call the result its open call. The following are equivalent under these hypotheses.

1. Each open call is stock-convertible to a compiled public body.
2. A single typed public substitution agrees with $H$ on all fully supplied public uses, including the open calls themselves.
3. For each open call, some allowed sample is stock-convertible to a complete expression of public shape.
4. Every allowed sample using the true arities has this property.
5. The prescribed sample that leaves all earlier slots alone and replaces every fresh parameter by $\star$ has this property at each slot.

[ReflectCriterion](ReflectCriterion.agda) proves the general criterion. `Result.recover` produces the public map, the witnesses for its bodies and agreement on saturated expressions. `Given.every` recovers the actual arities for forward substitution. [ReflectCollapse](ReflectCollapse.agda) gives `Test.necessary` and `Test.Passed` for the prescribed sample. Its `replay` takes a public derivation with saturated term and type, cuts in the recovered assignment and gives reductions of **both** substituted backend expressions to the exact compiler images.

The prescribed substitution is a raw syntax test. It can send $b:P(z)$ to a point of the wrong type. No client is asked to type such a tuple. The proof uses the given implementation and a comparison with a public form, with no bound on reduction time. The output of the test alone does not identify the implementation. For example, $z$ and $\star$ have the same collapsed image.

## How the proof works

### 1. Recover the public derivation

[ReflectSyntax](ReflectSyntax.agda) separates slot names from local indices. `Face` first checks only the structural grammar. Compilation uses left-associated applications for calls, a lambda over $U$ for the motive of $E$ and iterated dependent products for declarations. [ReflectFusion](ReflectFusion.agda) commutes compilation with renaming, weakening and cuts under binders. [ReflectReadback](ReflectReadback.agda) gives normality and a left inverse. By [stock confluence](SpecializeDiamond.agda), stock-convertible compiler images in the same layout read back to identical bodies. Stock conversion uses beta and projections and leaves $E$ opaque.

[ReflectBackend](ReflectBackend.agda) isolates the typing inversions needed at public heads. Its permissive rules for other heads are used only for inversion. [ReflectLayout](ReflectLayout.agda) relates lookup and context extension on the two sides, allowing convertible domains. [ReflectTyping](ReflectTyping.agda) recovers a `Der basic` judgment of [ReturnSyntax](ReturnSyntax.agda) from backend typing of the compiled term at the compiled type. Peeling the applications recovers each dependent argument type and rules out both too few and too many arguments. The reverse implication would need separate treatment of universe raising and constructor conversion.

[ReflectReduction](ReflectReduction.agda) defines the stronger `Strict` judgment used to check implementations, including dependent functions, pairs and projections, and proves substitution. [ReflectSubject](ReflectSubject.agda) proves preservation under stock reduction. Thus a checked implementation that reaches a public normal body gives a backend typing of that body. There is no assumption that every raw term normalizes.

### 2. Pull a sample back to the open call

[ReflectFixed](ReflectFixed.agda) labels names and expressions by the number of arguments still required. Locals and complete expressions have label zero. Feeding a complete argument to a positive label consumes one place. The special head $E(\lambda z:U.A)$ has two places left. An allowed substitution (`Fixed`) sends each name to a public expression of the same label. It can merge names, repeat inputs and supply partial neutral applications. It cannot replace a binary slot by a lambda that projects an argument.

[ReflectSample](ReflectSample.agda) pulls parallel reduction back across such a substitution. No image contains a redex or exposes a lambda or pair at its head. Given a public normal form $u$ for $t[\theta]$, the proof produces an open normal reduct $v$ of $t$ with $v[\theta]=u$. [ReflectGuard](ReflectGuard.agda) addresses a subtle case. Substitution could make an incorrect motive annotation look like $U$. Inversion at $E$ forces the original domain to be convertible to $U$, and normality makes it literally $U$.

[ReflectShape](ReflectShape.agda) reconstructs public syntax from the normal form. [ReflectSaturation](ReflectSaturation.agda) gets the remaining argument counts from the actual declarations and typing. [ReflectOne](ReflectOne.agda) uses preservation to discharge the typing requirement on the open reduct, then assembles the witnesses. Each slot can use a different sample.

### 3. Reconstruct the dependent types

[ReflectAssignment](ReflectAssignment.agda) specializes the comparison at fresh arguments to arbitrary complete calls. Induction carries this agreement through motive binders, subsequent domains and the final result. [ReflectFresh](ReflectFresh.agda) converts the transported backend product to the product of the reconstructed public types, then applies the image through that telescope. Typing reflection gives each public derivation, hence the simultaneous `MapTo basic`. Uniqueness is pointwise on declared slots. The restriction on samples was needed to recover the open comparison. Once recovered, the comparison survives arbitrary substitution.

## Three limits on the conclusion

* **A function can check with no public presentation.** [ReflectReturn](ReflectReturn.agda) checks $k=\lambda z.E(\lambda t.P(t)\to P(\star),\mathrm{id},z)$ at $(z:U)\to P(z)\to P(\star)$ over $P$ alone. Its `no-sample` excludes every checked solution at this type from the criterion. A successful sample would give an open public body, contradicting [free return](Return.md). At $z=\star$ the answer $b$ checks, yet stock conversion still distinguishes it from $k(\star)(b)$.
* **Agreement on complete calls need not give equality of stored functions.** [ReflectEta](ReflectEta.agda) proves that agreement at fresh arguments is equivalent to agreement at all complete calls. Given that agreement, equality with the abstraction of the body holds exactly when some reduct exposes all required lambdas with convertible domains. [ReflectProbe](ReflectProbe.agda) applies this to the remaining parameters of a partial call. The neutral $K$ differs from $\lambda z.\lambda b.K[z,b]$ both as stored and after $z$ alone. The calls agree after $z,b$. Testing only identical pairs of arguments can also lose a distinction between projections.
* **Two exact deliveries can hide a nonpublic branch.** [ReflectSelector](ReflectSelector.agda) compares $S(v,w)$ with $S(v,S(k(z)(b),w))$ for an earlier binary selector $S$. The second normal form has no public stock representative. Replacing both occurrences of $S$ by the first projection gives $v$ in both programs. The second projection gives $w$ in both. Neither substitution is `Fixed`. [Joint selector tests](Coverage.md) prove that retaining both inputs suffices for this value selector and identify a failure for partially applied families.

## Reproduction and scope

Run the [default verification script](../../../verification/paper1_two_regimes/verify.ps1) from the repository root. It checks all 22 modules above with `--safe --without-K`. The independent [finite check](../../../verification/paper1_two_regimes/reflect.mjs) sets $P$ constant at $U$. Of 12,174 distinct terms through height two, 6,055 are public. Five substitutions for the later arguments preserve that verdict in 60,870 cases. Both selector projections together admit 575 additional terms whose open form is outside the grammar.

The [native probe](../../../verification/paper1_two_regimes/companion/reflect.md) gives the separate launcher, source pin and hashes. It observes the equality and predicate tests, the matching digests after either projection, and the receipt that replays only after composing normalized images in the two routes tested. The formal reconstruction proves no general correspondence with Rust acceptance, resource bounds or wire identity.

For the implementation comparison at commit `2f7145be3ce89fa282378fb5fd59014fc309363a` see the following source locations in the companion repository.

| Source | What to check |
|---|---|
| `experiments/pen-contextual-rules/src/syntax.rs`, lines 185–253 and 286–331 | Supported shapes, calls and declarations |
| `experiments/pen-unit-audit/src/proof.rs`, lines 117–132 and 154–182 | The eliminator signature and absence of a defining body |
| `crates/pen-kernel/src/checker.rs`, lines 505–518, 535–605, 651–672 and 688–735 | Stock comparison and checking of applications and binders |
| `crates/pen-semantic-audit/src/substitution_metatheory.rs`, lines 243–259, 274–331 and 430–472 | Transport of declarations in order and normalization of images |
