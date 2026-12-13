# Where must the old answer remain readable?

**A seal can force an answer to survive while leaving its location undecided.** The actual Unit computation has a particularly strong local reader. Given the delivered section $f$, its recipient can form $f(*)$ without the seed $b$. No second delivery channel is needed for this use. Erase the section and the seed together, and even the authenticated rule can give different answers at exactly the same remaining view.

This follows [the two-position calculation](Delivery.md). The open question there was whether sealing, essential use and primeness force the receiving pair itself to recover the old input. The answer depends on how that interface is specified.

| What the recipient receives | What follows |
|---|---|
| The complete result of a task whose contract includes exact replay | Some executable reader is required by the task. |
| Two designated positions of that result | A prime implementation can require another public field. |
| A shared value and one new value, with two legal trials requiring distinct old values while all other inputs agree | Under the substitution test in §3, the new value must be the old input. |
| An endpoint after any of several reversible programs, with the program forgotten | A single reader is possible exactly for observations preserved by every relative return, given one available program and full domains. |

## 1. Follow the actual old client

In the companion compiler, the single nullary constructor gives the equation

$$
  P:U\to\mathcal U_0,\quad b:P(*),\quad f:\prod_{z:U} P(z)
       \quad\vdash\quad f(*)=b:P(*).
$$

Here $f$ is the response to the use port. The equation is required of the **supplied** response. For a free variable $f$, only the well-typed application follows. The implementation keeps the parameter context, appends $f$ and checks the two sides there. The expression on the left is well typed in the smaller telescope $(P,f)$. The check of the equation still needs the origin of $f$ and the right side.

[The native probe](../../../verification/paper1_two_regimes/companion/receiver.rs#L62) tested both steps against the existing authority. It formed the application at B3, then substituted $f:=r(P,b)$ using the extended signature. The composite was the original dependent computation exactly. Stock conversion rejected it. The experimental UPA-1 checker verified that instance and the linked predicate transport. This uses open telescopes. There is no packaging of the telescope as a level-zero object.

### Why this reader is forced

Fix any pointed owner $(U,*)$. Suppose a reader $d_P:(\prod_z P(z))\to P(*)$ commutes with maps of small families. For an arbitrary section $f$, take the constant family $K(z)=U$, the section $s(z)=*$, and the map $h_z(t)=f(z)$ ignoring $t$. Then

$$
     d_P(f)=d_P(h\circ s)=h_*(d_K(s))=f(*).
$$

[Reader.unique](ReceiverSection.agda#L15) needs neither an eliminator nor a computation rule. Only maps of this special form are used. If motives are restricted to constant families, the analogous argument gives evaluation at $d_U(\mathrm{id}_U)$. The chosen point need not be the designated one. Both conclusions concern readers commuting with the specified maps. Invariance under invertible presentations alone does not give that premise.

Now assume the [external small-family response](FirstStep.agda#L55). Its computation gives $\mathrm{eval}(r(P,b))=b$. Apply the response to the family $z\mapsto(f(z)=g(z))$. Agreement at the point implies agreement everywhere. In particular,

$$
    r(P,f(*))(z)=f(z).
$$

[Owner.Read](ReceiverSection.agda#L49) proves this pointwise inverse, replay for dependent clients and the equivalence between recovering the seed and restoring every section pointwise for encodings that respect pointwise equality. The proof uses the full range of small motives in the external model. The native check covers the application and the authenticated beta instance only. No judgmental eta rule, function extensionality or internal universe of all tests follows from that check. A record of $f$ can carry exactly the information in $b$ while leaving the audit evidence elsewhere.

### Delete both carriers of the answer

Specialize the motive to a constant $A$ and the seed to $x$. Let

$$
  \Gamma=(A:\mathcal U_0,x,y,z:A),\quad V=(A:\mathcal U_0,y,z:A),\quad
  \Delta=(A:\mathcal U_0,x_0,x_1,y,z:A).
$$

Two substitutions into $\Delta$ agree on all of $V$ and send $x$ to $x_0$ and $x_1$ respectively. [The probe](../../../verification/paper1_two_regimes/companion/receiver.rs#L172) compared the entire typed maps to $V$, checked that the reopened public package stayed the same, and obtained different authenticated answers. B3 rejected conversion of the variables and both crossed native returns. UPA-1 rejected both crossed equations. Retaining the instance images allowed both receipts to be replayed after reopening.

A deterministic reader of the common view and common package has the same input twice. It cannot return those two exact answers. For a term stable under substitution the same argument applies modulo the checked conversion. Rejection of conversion supplies no internal proof of disequality. The two instances are compatible specializations of a single law.

| Control | Result of the native check |
|---|---|
| Receive $(A,y,x)$ | Reading the last position factors the original call. |
| Preserve $(A,y,z)$ and also deliver $x$ | The enlarged reading factors the same call. |
| Require $x=z$ | Reading $z$ works on this restriction. Independent inputs would invalidate it. |
| Keep $(P,f)$ in the dependent problem | Application is local. The authenticated computation is checked after pullback. |

The first three controls replay the complete specialized calls. The last one factors the **answer**. It does not recover the audit authority from a section. These checks found no registered use that retires both $b$ and $f$ and still requires their value at an independently addressed receiver. The smaller view $V$ is a deliberate test of that proposed restriction.

## 2. What primeness removes

[Paper 0](../../../papers/foundations_reality.tex#L394) excludes a sufficient proper component. [Paper 1](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L243) also checks demand connection for irreducible public commitments. The companion law permits finite support and earlier public interfaces. Free instances, forced projections and old parameters do not incur a fresh charge simply because an implementation holds them. These conditions do not define a minimum number of runtime fields.

Here is a stronger minimality test. For legal trials $t:T$, fix the existing receiver reading $v(t)$ and the old client's required answer $a(t)$. Consider every code admitting both decoders on actual trials. The least information such a code can preserve is

$$
                         t\longmapsto(v(t),a(t)).
$$

Indeed the two decoders together map any sufficient code to this pair, uniquely on reachable states. Any further merger of distinct reachable pairs loses an observation. [Task.Store and Recode](ReceiverRoutes.agda#L15) prove the factorization and transport both readback and counterexamples through invertible recodings of trials and readings. Changing access to an observation changes the problem. With effective preparation of each view, constancy on its fibers also [constructs a decoder](OccupiedSlots.agda#L90). Absence of a found collision alone gives no executable section.

[ReceiverMinimal](ReceiverMinimal.agda#L29) makes the counterexample an active guarded step. Before the original context is retired, $(x,y)$ and $(y,z)$ coexist. The receiving view must keep $(y,z)$. The client must still be able to form $(x,y)$ afterwards. Allow every function of the remaining view and every $X$-valued additional reading. Two distinct $x$ at fixed $y,z$ block every view-only reconstruction, including after recoding. Retaining $x$ publicly on the enlarged interface permits all dependent uses of the old pair.

* [Case.separation](ReceiverMinimal.agda#L225) supplies guarded acceptance, genuine dependence on the added reading, a nonempty proper deletion and eligibility under the given survey. Every sufficient code recovers the triple. With a supplied preimage of every stored state it is isomorphic to the triple.
* [Diagonal](ReceiverMinimal.agda#L242) removes the independent $z$. A prescribed reading $(y,y)$ still loses $x$. Keeping $x$ and that view contains exactly two independent values.
* [Open](ReceiverMinimal.agda#L272) leaves the second output unspecified. The **same eligible state** supports the readings $(y,x)$ and $(y,y)$. Both preserve $y$, and the whole state still serves the old caller. Only the first reading alone serves it. Repacking into $(y,x)$ is invertible, so strict loss of information cannot choose between these allocations. If only the pair is delivered to the caller, the second allocation fails by definition.

The active interface task, retirement, admissible rows, information order and one-clause accounting are supplied in this model. It instantiates the guarded interface and selection machinery. It does not derive an activated use from a seal or implement the whole essential-use detector. In particular the actual computation above already has a public implementation. Charging an additional copy of $b$ there would require independent justification.

## 3. A local test that forces placement

Take an open old input $x$ and other arguments $r:J\to A$, including a shared value $y=r(j)$. Write the delivered pair as $(y,s_A(x,r))$. Include **everything else executable by the reader** in $h_A(x,r):H(A)$, such as a predecessor projection, a saved section, a receipt, a private parameter or an accessible part of the request. Suppose

$$
        d_A\big((y,s_A(x,r)),h_A(x,r)\big)=x.
$$

There is no bound on $H(A)$ and no naturality assumption on $d$. Suppose just the new value $s$ commutes with substitution of values in this open request.

**Dichotomy.** Either $s_A(x,r)=x$ on every assignment, or for each fixed $A,r$ the map $x\mapsto h_A(x,r)$ has a left inverse. The alternatives can overlap.

**Proof.** Evaluate $s$ on the formal variables $1+J$. Its result is the old variable or one particular $k:J$. Specializing that result gives either $x$ or $r(k)$ everywhere. In the latter case $h\mapsto d_A((r(j),r(k)),h)$ is the inverse at that $r$. [Replay.bypass](ReceiverSupport.agda#L116) gives the construction. The inverse may depend on $r$. Using it as an executable replacement requires access to the corresponding arguments.

One pair of trials with the same $r$, distinct old answers and identical other resources rules out the second case. Even literal equality of those resources is stronger than necessary. [Trials.same-effect](ReceiverSupport.agda#L98) needs only the same effect under the actual decoder at every fallback $(r(j),r(k))$. It uses correctness at just those two trials. This avoids assuming equality of opaque functions from agreement on outputs.

Three consequences narrow the needed hypothesis.

1. **One carrier can suffice.** Given a test distinguishing $u,v:A$, allow the substitutions which send every positive result to $a$ and every negative result to $b$. Only their action at $(u,v)$ is needed. If the new output there tests negative, the output is always the shared value. Correctness at $(u,v)$ and $(v,v)$ is then impossible when the auxiliary effects agree at $(v,v)$. Hence the output is always the old value. [Local](ReceiverSupport.agda#L18) proves this without quantifying over carriers. A separating test and those substitutions must be available. The [three-value counterexample](ThirdChoice.agda) shows why permutations alone are too weak.
2. **Arbitrarily many fixed labels cannot help at one request** if assigning the label commutes with substitution into a constant type. Specializing the generic assignment forces that label to be constant. [Tags](ReceiverSupport.agda#L157) proves this. A hash or receipt that varies with the seed has no such guarantee.
3. **A naturally varying field can help.** For a constant motive the actual section $h_A(x,y)=r(\lambda\_.A,x)$ stores the old value even when both designated answers are $y$. Evaluation recovers $x$. [Hidden](ReceiverSection.agda#L110) proves that this channel commutes pointwise with all maps and agrees pointwise with the native constant section. The constant-section shortcut need not typecheck for a varying motive.

These results change the proposed deletion test. Deleting the old **ability** to answer proves that some implementation is needed. A proof that deleting this particular **position** defeats every implementation, while preserving the rest of the contract, can force where that ability resides. [Delete.necessary](ReceiverSupport.agda#L174) treats the case where the remaining variables are public. One surviving implementation anywhere in the admissible presentation class defeats the corresponding necessity claim [by the orbit argument](EssentialUse.agda#L16).

## 4. Forgetting the route has a cost

The reader for an edge may know which public call it serves. Suppose instead that one common reader must recover an observation $a:X\to O$ after **any** of the allowed bijections $F_p:X\to Y$. Assume each is executable on all inputs. Given one route $q_0$, [Routes](ReceiverRoutes.agda#L84) proves

$$
  \exists D\ \forall p,x,\ D(F_p x)=a(x)
  \quad\Longleftrightarrow\quad
  \forall p,q,x,\ a(F_q^{-1}F_p x)=a(x).
$$

For necessity, compare two executions at the same endpoint. For sufficiency, take $D=a\circ F_{q_0}^{-1}$. An injective $a$ therefore forces all the actions to agree. For partial permissions, compare only legal executions in the common fiber. A total inverse on an inadmissible input cannot justify reconstruction.

This matters for the [triangle](Delivery.md#3-when-two-paths-of-execution-disagree). The direct program from $(x,y)$ and the indirect program from $(y,x)$ arrive at the same pair with different owed first values whenever $x\ne y$. [Triangle.minimal](ReceiverRoutes.agda#L127) proves that even a message chosen with knowledge of the inputs must distinguish these executions. Two labels suffice by using the appropriate inverse. An edge may therefore force a transfer while a stronger common requirement to forget the route would prohibit precisely the observable motion being investigated. The indirect program still fails the direct edge's named agreement on distinct inputs.

For a nonempty finite set of trials, the smallest supplementary alphabet when the reader knows the view has size

$$
         \max_{w\in\operatorname{im}(v)}
              \left|\{a(t)\mid v(t)=w\}\right|.
$$

At fixed $w$ each different answer needs a different label. Conversely number the distinct answers separately in each row and let the receiver use that row's table. [Task.Extra](ReceiverRoutes.agda#L64) proves the lower bound. The finite construction assumes effective enumeration and shared tables. It measures distinguishable alternatives, with no conversion into Law 2 cost.

If the label is chosen from the route **before** seeing any payload, it must determine the whole function $a\circ F_p^{-1}$. [Labels](ReceiverRoutes.agda#L107) proves both directions given a representative for every used label. For all permutations of three values with exact recovery, six route labels are necessary. Three input-dependent labels suffice. Constancy in §3 applies within one fixed request and does not identify different programs.

## 5. Evidence and next experiment

[The independent enumeration](../../../verification/paper1_two_regimes/receiver.mjs) ranges over all partitions of one through six labeled histories, with reading names factored out. It checks 44,168 ordered pairs of observations against 8,509,544 choices of a third partition across those tasks. Exactly 2,905 pairs need no supplement. In 40,991, different minimum-size tag partitions work despite the unique least joint information. For example, with visible bit $y$ and owed bit $x$, either $x$ or $x\mathbin{\mathrm{XOR}}y$ works. That example is a finite coding choice with a fixed Boolean operation.

A separate audit checks all two-input tables on two and three values (16 and 19,683 tables respectively) against every endomorphism and against the local substitutions in §3. Both tests leave exactly the two projections at each size. Pairing those with every auxiliary partition gives 42,324 trials. With three values, the position is indispensable in 18,176 successful cases, the supplement in 2,971 and neither individually in 2,971. The [verification guide](../../../verification/paper1_two_regimes/README.md#receiver-only-replay) gives the commands and scope. These are finite counts in stipulated classes.

### Source checks

* In the companion book, chapter 3 (`../book/chapters/ch03_constitutive_law.tex`, lines 120–124) permits finite support. `../book/appendices/app_a_two_laws_formal_axioms.tex`, lines 180–202, 326–362 and 422–433, requires an indispensable public occurrence, replay over the predecessor and candidate API, and charges fresh irreducible public clauses. Operational initiality and compression relative to declared claims are distinguished in `../book/chapters/app_u_canonical_factorization.tex`, lines 339–380.
* In `../atomic-m1-integrated`, `crates/pen-demand/src/gsc/compiler.rs`, lines 148–235, specifies the equation and its dependency. `docs/open_s0/consumer_scope/RESULT.md`, lines 16–51, reports no consumed internal comparison operand in the narrow actual-consumer slice. Its broader policy adds a comparison dependent on the response. Neither result is a census of all future uses.
* `experiments/pen-contextual-rules/src/main.rs`, lines 53–80 and 140–157, does supply a local second projection once the pair and sum rules are granted. It already assumes the pair constructor as sender. `experiments/pen-replacement-sharing/src/main.rs`, lines 28–105, tests a repeated argument and a mixed pair under retained parameters. Neither client forces an independently addressed second position to receive a new value.
* The earlier companion studies `docs/open_s0/public_use_v24/result.md` and `docs/open_s0/dependency_refactoring_v27/result.md` distinguish behavioral compression and actual support. The former tests a supplied Raw task. Here the dependent readback, the two typed substitutions and the operational countermodel are separate checks.

### Next priority

Look for a downstream client that consumes the *action* of a computation comparison. Hold its entire remaining support fixed, including the old section and any retained instance data. Seek two legal continuations agreeing on that support and on both endpoints but separated by a registered dependent result. First check whether ordinary substitution, the already authenticated transport or a permitted restriction resolves the case. A universal consumer remains an extra premise until derived.

A successful separation would identify a use for comparison data beyond the returned value. Turning that use into path debt still requires [natural dependent substitution](Reconciliation.md#5-does-this-require-paths) and certified underivability. Activating connection debt later would additionally require the [fixed-jet test](../../../papers/paper_1_constructive_idealism_and_the_m10_horizon.tex#L323). Blind activation through $M_{10}$ remains open.

[The comparison investigation](Action.md) executes that test. It constructs a client needing no chosen value in the moving family, proves when the old data hide the difference, and checks the application against the companion verifier.
