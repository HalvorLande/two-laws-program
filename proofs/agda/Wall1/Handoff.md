# What must survive when the issuer disappears?

**The public rule must remain usable at its admissible inputs. A new function object need not be handed over.** In the Unit experiment a new process can answer a query chosen after the issuer exits. When the issuer already committed to a particular seed, the receiver must also retain a way to recover *that seed*. The rule by itself does not select it.

There is an important limit. The original $B_3$ use port requests a **section**. The pre-Functions contextual interface lets a receiver supply an argument and obtain a **value**. The two interfaces can agree on the latter task while granting different public rights. This study continues [the composition investigation](Composition.md#next-priority) and tests both contracts separately.

| What the recipient is promised | What the evidence supports |
|---|---|
| Fresh instances of the registered contextual Unit rule | The public record and a local verifier suffice for the tested instances. |
| The same earlier choice of motive and seed at future inputs | Retain the choice or an equivalent recovery. A different well-typed choice can break the promise. |
| All typed backend uses of the *specified* section $r(P,b)$ | Reconstructing it locally yields exactly the earlier substitution in both terms and types. |
| One public type representing every admissible open response | Section 4 gives an exact criterion and two obstructions to this stronger obligation. |

## 1. What retirement can remove

[Paper 0](../../../papers/foundations_reality.tex#L365) makes realized history cumulative while allowing local forms to disappear. The current formal texts give this a precise scope.

* The public boundary, origin, exported declarations and their equations survive. A client may use an opaque contract after the original private derivation is gone.
* Weakening preserves prior derivations along admissible extensions. A registered family commits to total specialization at every kernel-admissible assignment in its scope, with the same section at each shared premise key. Its parameter values need not have been known at registration.
* Changing the family, enlarging the domain, losing the public origin or requiring an arbitrary recipient to execute with no verifier changes the problem. Nothing here authorizes those changes.

Consequently a legal fresh parameter can arrive tomorrow. The public commitment is to its already registered use. The receiver still needs the public means of checking the instance. The self-containment clause separately asks whether *those means* rely essentially on an operation whose public representation is owed. Operational success cannot settle that question by itself.

## 2. A receiver in a different process

[The native experiment](../../../verification/paper1_two_regimes/companion/handoff.rs#L28) has four sequential processes. The issuer writes the published state and exits. A client creates later inputs. A receiver reopens the saved state and reconstructs each proof. A fourth process compares the results with independent direct execution. The driver uses the original CRP-1 public rules and their support checks. The saved state matches the archived state before Functions byte for byte.

The receiver has the pinned local verifier, the three founding acts and the means to reconstruct the Unit admission and free-seal origin. It does not retain a running issuer, an in-memory proof token, or a table of later answers. The stages share a build directory. Process separation tests reconstruction from declared files, without proving isolation against a malicious process.

### Fresh calls

The later context contains two contextual motives $P,Q$, two seeds $b_0,b_1:P(*)$, a seed $c:Q(*)$, and two fresh variables $x,y:\mathrm{Unit}$. The [requests](../../../verification/paper1_two_regimes/companion/handoff.rs#L76) are
$(P,b_0,x)$, $(P,b_1,x)$, $(P,b_0,y)$ and $(Q,c,x)$.

For each request [the receiver checks](../../../verification/paper1_two_regimes/companion/handoff.rs#L179) the use $r(P,b,x):P(x)$, the computation $r(P,b,*)=b$ at the constructor and its dependent predicate transport. A neutral $x$ produces a typed term. The computation rule applies at $*$.

* All twelve judgments and their full evidence agree with direct execution. Twelve typed images and twelve contractions replay. Changing only $x$ to $y$ changes the open application and preserves the computation and transport records exactly.
* [All 17 coherent public grant sets](../../../verification/paper1_two_regimes/companion/handoff.rs#L419) were tested. Exactly four support all twelve judgments. These are precisely those containing Unit elimination. The smallest also contains Universe, Unit formation and Unit introduction. Neither Functions nor Sums is needed for these requests.
* [Fourteen controls](../../../verification/paper1_two_regimes/companion/handoff.rs#L336) cover missing or altered authority, grant forgery, absent elimination, changed arity, crossed claims and unauthorized function use. Making the contextual family an object function leaves the backend equation and its transport literally unchanged. The public checker still refuses the reified requests before Functions.

The original CRP world records its grants and publications. Successful reopening checks the entire serialized state. The read-only operations inspect the grants, extract the Unit packet and call the same verifier with the new schema. Thus at a fixed deterministic verifier and resource policy the same reopened state yields the same outcome for each terminating request. Induction extends this agreement to finite adaptive read-only sessions. This argument does not show that every well-typed request terminates or is supported.

### A prior commitment

In a separate [fixed-input trial](../../../verification/paper1_two_regimes/companion/handoff.rs#L236), the issuer also records a checked contextual premise with $(P,b_0,b_1)$ and selects $b_0$. This additional client record is pinned independently. It contains neither later input. It grants no new public operation.

When $x,y$ arrive, the receiver compares direct specialization with specialization in two stages. All six triangles of typed substitutions agree, covering use, computation and transport for each input. The [exchange control](../../../verification/paper1_two_regimes/companion/handoff.rs#L296) selects $b_1$ instead. The generic rule accepts it. A typed exchange of the earlier seed positions explains the result. The weakening that preserves **each earlier position** fails to reproduce it. This is why preserving the law and preserving its particular earlier application require different evidence.

## 3. What has to cross the boundary?

### An exact test for erasing private variables

Let $X$ contain the shared parameters and open input slots, $H$ the retiring variables and $t$ the promised template over $X+H$. Substitute two fresh, independent copies of $H$ over the same $X$. Compare the two results in the promised observation relation.

[HandoffSyntax](HandoffSyntax.agda#L67) proves a necessary condition even for a receiver that need not commute with substitution. The receiver sees the same shared assignment in both trials. Its one output must agree with both. Conversely, suppose the observation relation is stable under substitution and an erasing substitution $\delta:H\to\mathrm{Tm}(X)$ is available. Keep the first private copy arbitrary and replace the second by $\delta$. Agreement gives a public template
$u=t[\mathrm{id},\delta]$ that works for *every* future assignment. It is [unique up to the stated observation](HandoffSyntax.agda#L129). Every correct reader agrees with using $u$.

The raw production syntax always admits a dummy term. Typed erasure needs admissible images or an independent strengthening argument. [A discarded beta argument](HandoffSyntax.agda#L282) also shows why a difference in literal syntax can disappear on computation. The [adaptive theorem](HandoffSyntax.agda#L159) treats exact replies and any finite number of requests in changing contexts.

For the [Unit packet](HandoffSyntax.agda#L212), keep the global head fixed. A receiver obligated to reproduce the linked computation, including its right side, can recover a prior seed from any sufficient storage. Even one query in the fresh context $\Gamma,z:\mathrm{Unit}$ suffices by contracting $z$ to $*$. Conversely, at a fixed motive, storing the seed and retaining the public rule suffices for every later substitution and input. [Storage](HandoffSyntax.agda#L298) allows arbitrary additional private state. Minimality here is by recoverable information, with no byte or time optimality claim.

### Returning a section at the actual source

The registered source has two linked ports. In $\Omega=(P,b)$ supply $f:\prod_{z:\mathrm{Unit}}P(z)$. In $(P,b,f)$ supply $f(*)=b$ for that very filler. The admitted head supplies $f=r(P,b)$. Any argument replacing the first request by a family of value queries must account for this section port.

[HandoffClient](../../../verification/paper1_two_regimes/companion/HandoffClient.agda#L101) checks the following result against the pinned literal LambdaUnit calculus. Keep the head declaration and typed images of $P,b$ available. For every typed $\sigma:\Delta\to\Omega$, and any old client judgment $(P,b,f)\vdash t:A$, the receiver constructs the section $r(P[\sigma],b[\sigma])$ locally. For $w=t$ and $w=A$ it proves

$$
 (w[f:=r(P,b)])[\sigma]
   = w[P:=P[\sigma],\, b:=b[\sigma],\, f:=r(P[\sigma],b[\sigma])].
$$

Both routes are typed. [Fresh](../../../verification/paper1_two_regimes/companion/HandoffClient.agda#L171) checks the same calculation under another binder whose type can itself depend on the section. It includes a later $z:\mathrm{Unit}$ and the client $f(z)$. [Project](../../../verification/paper1_two_regimes/companion/HandoffClient.agda#L82) checks the converse reader $s\mapsto s(*)$ without the seed. [Retrieve](../../../verification/paper1_two_regimes/companion/HandoffClient.agda#L242) checks the typed contraction used above.

The backend already has products and application. Its declaration by itself gives no computation equality for an opaque head. [WithEquation](../../../verification/paper1_two_regimes/companion/HandoffClient.agda#L217) makes the extra premise for replacement explicit. No proof here turns an arbitrary contextual CRP program into a deliverable public section or equates the two public interfaces. The operational saving is to reconstruct a **specified** filler from its parameters under a retained signature.

## 4. When is a public object forced?

A fixed rule plus its retained parameters can suffice even when no public object classifies its possible actions. The distinction can be tested by **one operation on the old parameter context**. It requires an independently specified scope of responses and observations.

Work over a fixed public base. For each allowed parameter context $X$, let $R(X)$ consist of responses with the later argument still open, compared by the adopted equality. Earlier parameters may be reindexed, so $r\in R(X)$ and $a:Y\to X$ give $r[a]\in R(Y)$. Require identity and composition. The [formalization](HandoffRepresentation.agda#L11) treats these as sets and maps of the metatheory. It marks separately which contexts can serve as a single public type. It assumes no higher coherence or internal code for $R$.

Let $H$ be the old parameter context and $u\in R(H)$ the public program. Assume **coverage**. For every $X$ and $r\in R(X)$ we can exhibit some preparation $a:X\to H$ with $u[a]=r$. Neither uniqueness nor naturality of the witnesses is assumed. Taking $R$ to be the uses of $u$ gives this by construction. Extending that conclusion to arbitrary producers is a substantive extra claim.

### The criterion

A representation by an eligible $Q$ is an evaluator $e\in R(Q)$ for which every $r\in R(X)$ is $e[f]$ for a unique $f:X\to Q$. Uniqueness forces these encodings to commute with substitution. With the above coverage, the following are equivalent.

1. Such a representation exists.
2. There is an allowed map $n:H\to H$ satisfying both tests below, and its idempotent splits through an eligible $Q$.

$$
 u[n]=u,\qquad
 u[a]=u[b]\ \Longrightarrow\ n\circ a=n\circ b
 \quad(a,b:X\to H).
$$

The first test preserves the original open response. The second requires identical prepared data after normalization whenever the responses agree, in every admitted context. Comparing $n$ with the identity gives $n^2=n$. Splitting means there are public maps $p:H\to Q$, $i:Q\to H$ with $ip=n$ and $pi=1_Q$.

**Proof.** Given a representation, encode $u$ by $p$. Use coverage at the generic evaluator $e$ to choose $i$ with $u[i]=e$. Then $u[ip]=u$. Uniqueness forces $pi=1_Q$ and $pa=pb$ for equal responses. In the other direction take $e=u[i]$. For $r=u[a]$ the map $pa$ works since $u[ipa]=u[a]$. If $e[f]=e[g]$, normalization gives $nif=nig$. Composing with $p$ gives $f=g$. Agda checks [necessity](HandoffRepresentation.agda#L161), [sufficiency](HandoffRepresentation.agda#L173) and [the splitting calculation](HandoffRepresentation.agda#L94).

There is a precise intermediate result. Even without a split, the two tests on $n$ are equivalent under coverage to a [substitution-stable choice of old presentations](HandoffRepresentation.agda#L126). For each $r$ normalize any supplied preparation $a$ to $na$. Independence of $a$ and stability follow from the second test. Conversely, a stable choice $s$ gives $n=s(u)$. This separates three questions about replay, consistent choice and classification by a public type.

If $R(X)$ consists of **all** admitted dependent outputs over $X.A$ into a fixed family $B$, a representation gives the right universal property at that family. A general dependent product rule still requires the corresponding scope and stability across families and bases. The theorem does not grant a classification of all functions from the existence of one reusable operation. It gives no left polarity. The result refines the fixed-idempotent question of the companion v17 study by deriving the idempotent test from the actual equivalence of responses.

### Strict separations

[HandoffControls](HandoffControls.agda#L45) gives small substitution systems. Each has a single allowed parameter context. The later answer is a bit $b$ exclusive-or the query bit. Changing the parameters can flip $b$ and can also act on an invisible tag.

* [Flip](HandoffControls.agda#L96) lets a hidden flip act without changing the behavior. Every response has an implementation. A consistent choice of representatives would have to be fixed by that flip. Neither tag is fixed.
* [Erase](HandoffControls.agda#L114) allows keeping or resetting the tag. Reset supplies a consistent choice. In this scope two maps composing to identity must both keep the tag, so their reverse composite cannot perform the reset. No public object represents these actions.
* [Single](HandoffControls.agda#L153) removes the hidden distinction. The old context already represents.

These controls deliberately restrict permissible maps and objects. A second example separates the issue of **code eligibility** even with all ordinary set maps. Permit individual public carriers of sizes 1, 2 and 8 and arbitrary finite parameter telescopes of them. A Boolean query returning a Boolean has four actions. Use an eight-element carrier with two copies of each truth table. Setting the spare bit to zero gives a stable producer for every parameterized action, equivariant under renaming of queries and answers with the spare bit fixed. Any representing carrier must have four elements by testing over the singleton. A telescope of two bits works as storage. No individual permitted carrier has that size. Granting a code for that telescope changes the answer. This example concerns the stated code policy.

### How much can invertible recoding miss?

[The independent census](../../../verification/paper1_two_regimes/handoff.mjs) takes one context of three labeled states. It enumerates the 699 sets of self-maps containing the identity and closed under composition, and all five partitions into classes of equal late behavior. For each observation $u$ and allowed set $M$, use exactly the responses $u\circ g$ for $g\in M$. Thus coverage holds in all 3,495 cases.

| Strongest successful requirement | Cases |
|---|---:|
| Preparations exist, no choice stable even under the invertible changes | 59 |
| A choice respects invertible changes only | 699 |
| A choice respects every change, but no representation in the declared scope | 1,839 |
| The available object represents the responses | 898 |

The program counts natural choices by propagating each proposed representative along allowed changes. Independently it enumerates normalizers, checks idempotence, and compares splittings with direct testing of every possible evaluator. It also verifies invariance of the classification under all six relabelings. These counts apply to the specified finite systems. They do not estimate the frequency of any outcome in a generative history.

## 5. A decisive test at the point

Suppose one public observation $d$ can recover every earlier preparation, so $d(u[a])=a$. For Unit this can be the right side of the linked computation. When comparison is by certified output equality, evaluation at $*$ with the original computation evidence is another possible reader. A raw term containing the opaque head does not reduce to the seed by syntax alone.

[Anchor](HandoffRepresentation.agda#L192) proves

$$
 \text{coverage by } u
 \quad\Longleftrightarrow\quad
 \big(d(r)=d(s)\ \Longrightarrow\ r=s\big)
 \text{ for all admitted responses in every context.}
$$

Indeed, coverage reconstructs $r$ as $u[d(r)]$. Conversely, this reconstruction has the same reading as $r$, so separation proves it correct. If $H$ is eligible it already represents this scope. Over a fixed motive, the generated Unit responses can reuse the seed fiber $P(*)$. This result says nothing about whether $P(*)$ classifies **other** implementations.

### A real test of the larger scope

Give the receiver a fresh variable $x:\mathrm{Unit}$. For the constant Unit motive and seed $*$ the [extra native challenge](../../../verification/paper1_two_regimes/companion/handoff.rs#L556) checks three contextual programs before Functions.

| Open output | At $x=*$ | Justification there |
|---|---|---|
| $x$ | $*$ | Native equality |
| $*$ | $*$ | Native equality |
| $r(\Delta\mathrm{Unit},*,x)$ | $*$ | Authenticated Unit computation |

All three outputs are well typed. The receiver verifies the restriction to the point and the corresponding equation for each. At open $x$ the stock checker reports `TypeMismatch` on all three comparisons. CRP-1 reports the same for $x$ versus $*$ and requires a constructor scrutinee for the other two. The direct process agrees with the reopened one.

This gives a concrete boundary to the seed argument. Literal open syntax distinguishes the three programs. Their observations at the point coincide. The three comparisons lack certificates at the tested entry points. There is no resulting proof of internal inequality, of unavailable paths or of separation by a registered downstream client. Only the third program was the registered eliminator application. The other two are well-typed control programs for the specialized motive.

Under the stronger hypothesis of a response on all external small families, [the earlier pointwise proof](ReceiverSection.agda#L49) uses equality families to recover every section. [SectionProbe](SectionProbe.agda#L102) isolates the constant and variable tests for the same operator with a smaller menu. Assuming these equalities or importing unrestricted paths here would preempt the question of how they become public.

## 6. Consequence for Wall 1

The live issuer can disappear while the public rule survives. A client can even introduce a later argument. This justifies retaining the rule and any already binding parameter choices. It supplies no independent activation of a new function layer at the founding owner. An internalization obligation would still require a public use, indispensable structure, an appropriate universal problem and a certified gap in the existing basis. The current tests establish neither blind activation nor a halt. They leave the fixed-jet and full-spine questions open.

### Next priority

**Determine whether the public contract requires the two open Unit comparisons** $r(\Delta\mathrm{Unit},*,x)=*$ and $r(\Delta\mathrm{Unit},*,x)=x$. Together they identify $x$ with $*$. Work before Functions with the three programs in section 5. Freeze the actual consumer grammar and its equality standard. Try to find a licensed dependent continuation that makes the distinction between $x$ and $*$ essential after every commitment at the point has been met. Separately test a translation that eliminates the distinction in every registered client, including linked equations and substitution into fresh contexts.

If the translation succeeds, it rules out the proposed debt for that observation class. If it fails, identify the precise binding comparison that is missing. Test whether a contextual uniqueness rule suffices before introducing an identity type or choosing paths. This puts a concrete public use ahead of any proposed constructor.

[The follow-up on open Unit comparisons](Point.md) tests both equations, the change of dependent result type and the weaker requirement of returning an independent input to the point.

### Evidence and sources

[Reproduce the proofs and experiments](../../../verification/paper1_two_regimes/README.md#delayed-use). The Rust experiment, the literal backend theorem, the raw syntax theorem and the representation theorem have distinct scopes. A general Rust-to-Agda adequacy proof remains open.

* In `../book/chapters/ch03_constitutive_law.tex` see lines 120–124, 152–157 and 174–213. In `ch04_selective_law.tex` see lines 89–101, 189–211 and 226–237. The current `../book/appendices/app_a_two_laws_formal_axioms.tex` gives the public record at 53–81, essentiality and polarity at 176–236, weakening and total specialization at 300–346 and free instances at 400–432.
* In `../atomic-m1-integrated/docs/open_s0/` see `source_adequacy/RESULT.md` lines 17–36 for the exact section and computation, `pen_contextual_rules/RESULT.md` lines 16–41 and 61–93 for the public distinction, and `pen_unit_audit/contract.md` lines 8–39 for the underlying authority. In the same checkout `experiments/pen-contextual-rules/src/main.rs` lines 81–100, 185–249 and 311–400 implement the clauses and reopening. `experiments/pen-unit-audit/src/proof.rs` lines 95–116 and `crates/pen-beta-transport/src/lib.rs` lines 41–71 reconstruct the origin.
* Earlier comparison work under that documentation directory includes `guarded_domains_v17/result.md` lines 16–35, `public_use_v24/result.md` lines 10–34, `action_capture_v25/result.md` lines 10–34 and `extension_coverage_v26/result.md` lines 11–22. These address splitting, retained parameters, Boolean action capture and coverage. They are separate from the Unit authority and the new native experiment.
