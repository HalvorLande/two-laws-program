# Does composition force reverse transport?

**No.** The least closure under forward replacement, first-order contextual specialization, weakening and cut at matching slots has no inverse for the generic Unit computation. This holds for chains of arbitrary finite length. Even complete agreement between parallel forward computations is consistent with failure of reverse transport.

**One extra kind of predicate suffices.** If the public language can form the small family $D(y)\to D(w(b))$ and use its identity and application, the very same forward replacement supplies a reverse program. Both composites compute back to the input in the mixed calculus. The distinction matters for [Wall 1](../../../wall_1_progress.md). Composition alone supplies no obligation to activate Functions.

## 1. What is being closed?

Follow the [previous route question](Routes.md#next-priority). Reopen Universe, Unit formation, introduction and elimination. Take $P$ over Unit, $b:P(*)$, $w(b)=r(P,b,*)$ and a fresh small $D$ over $P(*)$. Write $A=D(w(b))$ and $B=D(b)$. The exposed consequence of the registered computation takes the **same evidence** from $A$ to $B$. We ask for a uniform return on an independently supplied $d:B$.

A symmetric conversion rule would settle this immediately. The question here concerns the executable consequence. In the pinned sibling checkout, `pen-contextual-rules/src/syntax.rs` lines 364–379 builds a telescope whose new evidence starts at the left endpoint. [The source trail](Routes.md#source-trail) gives the authentication checks. Treating the registered equation as an internal path, or identifying both types by normalization before matching cuts, would change the problem.

Keep contextual parameters saturated. A specialization replaces a parameter by an expression in its arguments, possibly ignoring or repeating them. Expand these expressions capture-free before comparing slots. Use the same substitution on both sides of each step. Evidence may be reused in a further step when the output type matches its input exactly. No primitive inverse, extra consumer of $B$ returning $A$, object arrow or hidden conversion across the Unit equation is available. This is an experimental compositional extension of the exposed operation.

## 2. Exact obstruction for forward chains

[ReverseOrder](ReverseOrder.agda) deliberately allows **more** reductions than the typed experiment. Represent a call by a node with the motive and scrutinee packed on the left and the base on the right. Use rigid nodes for ordinary constructors, parameter spines and argument lists. Bound variables can be numbered leaves. Every call may contract to its base, even with a wrong scrutinee. We drop typing restrictions and permit contractions in every child.

The inclusion argument is structural. A primitive instance contracts one call. Each surrounding constructor lifts that contraction in the appropriate child. Each expanded contextual parameter is a fixed tree in its arguments. The lemma `template` applies a pointwise change to all occurrences, including zero occurrences. Thus even specializing a contextual head that duplicates an entire inner computation gives a forward derivation. `specialize` handles ordinary simultaneous leaf substitution, including weakening. Cut is transitivity. These observations give an upper bound for the stated first-order operations. There is no formal translation of the full Rust checker or arbitrary backend conversion into trees.

Count one for each leaf and node. A primitive contraction loses at least the call node. Surrounding constructors preserve strict decrease, and composition cannot restore the loss. Hence `progress` gives either literal equality or a strict drop. By `mutual-equality`, arrows in both directions force identical trees.

There is a sharper test. Suppose each $f_i$ can be transported to $g_i$ and $H$ is the expanded template. Then

$$
 H[g]\Rightarrow H[f]\quad\Longleftrightarrow\quad
 \forall i\text{ occurring in }H,\ f_i=g_i\text{ as trees}.
$$

For necessity, transport forward, use mutual equality and read back each occurrence. For sufficiency, rebuild the unchanged tree by induction. See `necessary` and `sufficient`. In particular,

* A constant specialization has an identity return. It erased the comparison.
* $D(w(b))$ with fresh $D$ retains the call. `no-return` rules out a path back from $D(b)$ for **any** base and call data. Duplicating the hole cannot help.

This size measure proves a fact about the chosen directed presentation. It is unsuitable as a presentation-invariant activation score.

## 3. Could a different evidence program do better?

[ReverseClients](ReverseClients.agda) tests the stronger demand for a map on **every** forward client. At a slot $t$ a client has a set of answers and can move answers along each forward arrow. For $x\Rightarrow y$, a uniform return implies $y\Rightarrow x$. Take the client whose answers at $t$ are derivations $y\Rightarrow t$, act by composition and return the identity derivation at $y$. Conversely any arrow back acts on every client. See `detect` and `available`. This first test allows clients that remember derivations.

Even requiring unit, composition and route independence leaves a counterexample. Fix the target $y$ and let an answer at $t$ be a proof that $|t|\le |y|$. Forward actions preserve the bound. There is at most one such proof, so all diagrams commute. At $y$ the bound holds. At a strictly larger source $x$ it fails. **There is no function at all from the target answers to the source answers.** See `small` through `separate`.

For reindexing, `Stable` requires the same bound after every simultaneous leaf substitution, with the target reindexed too. Further substitution is composition, and the identity substitution still witnesses the obstruction. See `move`, `reindex` and `stable-separation`. This quantified test lives in the metatheory. It introduces no public universe or new small family. The counterexamples concern directed clients. A theorem about all possible object programs of the sibling checker would additionally require an interpretation of that entire calculus.

## 4. Where the reverse program comes from

An external continuation $k:B\to R$ can be precomposed with the forward operation to consume $A$. This changes the consumer in the opposite direction to the desired operation on evidence. In particular, $k=\mathrm{id}_B$ gives the forward map again. Merely naming an opaque contextual family $Q$ supplies neither a starting value at $w(b)$ nor an evaluator at $b$.

Now allow the specific small family

$$
 Q(y)=D(y)\to A.
$$

Start with $\mathrm{id}_A:Q(w(b))$. Forward replacement at $Q$ gives the same lambda at $Q(b)=B\to A$. Apply it to $d:B$. The variable domain is doing the work. In the abstract client model, moving **all** endomorphisms of the source to maps from target to source is equivalent to supplying a return (`run` and `lift-return`). Even this restricted action has genuine additional content. Full dependent Functions are one sufficient implementation. Their necessity has not been established.

[ReverseClient](../../../verification/paper1_two_regimes/companion/ReverseClient.agda) checks `launch` and `back` by formation, folding, one use of the existing forward equation and unfolding. In both open contexts the composite is $(\lambda z:A.z)\,d$. `left-trip` and `right-trip` pair the mixed typing of the composite with a pinned raw beta step to the original variable and its original typing. `along` preserves all three facts under every admitted mixed substitution. This uses the unchanged evidence of replacement. Arbitrary actions on predicates need additional laws for inverse composites. We claim neither general subject reduction at converted types nor an internal identity proof.

[The native control](../../../verification/paper1_two_regimes/companion/routes.rs) records `reversal`. The reopened world accepts the input at $B$, refuses its bare retyping at $A$, and rejects the reversed telescope. The identity at $A$ requires Functions. A separate copy with Functions accepts that identity and still rejects its direct stock typing at $B\to A$. Typed substitution specializes the authenticated forward schema to $Q$ and the identity. Stock checks bridge both specialized endpoints separately. The combination is external. The [runner and receipt](../../../verification/paper1_two_regimes/README.md#computation-routes) keep this distinct from a native inverse inference.

## Next priority

[Follow-up investigation](Origin.md) — The fixed-consumer test depends on the overlap, the delivery promise and the interpretation of judgmental conversion. It also admits competing payments.

**Does an existing public use require a result to be delivered in either presentation of a computation?** Audit a separately sealed consumer whose input slot is fixed at $D(w(b))$ before an independent producer offers $D(b)$. Check whether the public commitment requires accepting that producer, whether the consumer can be reindexed together with the producer, and whether the new handoff is stable under private extensions. If only simultaneous changes are authorized, the broken handoff is an extra demand. If independent replacement is owed, compare direct symmetric retyping, a restricted negative predicate and Functions against that same obligation before scoring a candidate. This is the remaining step from capability to activation.
