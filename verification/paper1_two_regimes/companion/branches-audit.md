# Who can choose the earlier program?

**The archived Functions client checks an equation for an arbitrary contextual body at a fresh argument.** In one CRP-1 publication order it runs before Unit is public. Its equation protects the result of the body supplied in any given assignment, up to ordinary conversion. The B3 obligation has a different shape. Its verifier fixes one section for the Use key. I found no earlier assignment in these records that selects one of two Unit sections for that key and binds a later reader to the selection.

Write $U$ for Unit, $*$ for its constructor and $E$ for the published eliminator. For $P:U\to\mathcal U_0$, $m:P(*)$ and $z:U$, consider

$$
a(z)=E\,P\,m\,z,\qquad
b(z)=E\,(\lambda u.P(z))\,a(z)\,z .
$$

Three questions have different answers. Can a caller specify one of two bodies before $E$ exists? Can a verifier check their applications once $E$ is supplied? Did the predecessor already require a choice between these two discharges?

## 1. The registration fixes the answer slot

The maintained `C:/DEV/book/appendices/app_a_two_laws_formal_axioms.tex` lines 309–346 require a motive before candidate enumeration, total specialization of a registered family and one filler per key across all required maps. Hypothetical premises and their later assignments supply no provenance anchor. Lines 400–407 count two substitutions into one schema as instances of the same family. A selector can vary if it has a parameter slot. Those rules give no right to insert a missing slot after seeing the candidates.

* In the pinned companion, `crates/pen-demand/src/gsc/compiler.rs` lines 26–81 generate the motive and one method per constructor, then a section. Lines 189–230 link Compute to the Use key by the identity map. The [earlier audit](consumer-audit.md) traces the actual one-nullary source. There is no callback parameter choosing the implementation of Use.
* `crates/pen-gf2/src/operational.rs` lines 2333–2358 compare the derived filler literally with the authenticated substitution. The [native registration check](branches.rs#L27) counts one candidate, one response and one class under this grammar. The filler is $E\,P\,m$. Even $\lambda z.a(z)$ changes that syntax. A fresh call of $b$ cannot replace it by specializing $P,m$ while retaining their prescribed images.
* There is a genuine two-branch **compiler test**. `crates/pen-demand/src/gsc/manifest.rs` lines 371–391 freeze a two-nullary reference case. `reference.rs` in that directory, lines 1–5, 381–409 and 651–659, builds a synthetic owner, one Use and a Compute per constructor. `docs/open_s0/source_adequacy/RESULT.md` lines 59–71 explicitly exclude it from B3. Even that case selects between two given methods of one eliminator.

## 2. The first checked callback in the compared publication orders

Use the companion's `experiments/pen-contextual-rules/src/main.rs` and `docs/open_s0/pen_contextual_rules/result.json`. The executable registers the following ordinary function computation at lines 42–51 and 102–119.

$$
 A:\mathcal U_0,\quad D:[A]\mathcal U_0,\quad K:[x:A]D(x),\quad t:A
 \quad\vdash\quad (\lambda x.K(x))\,t=K(t):D(t).
$$

Here $K$ is a contextual body. It may use its argument or ignore it. The archive at lines 33989–33998, 34732–34969 and 35614–35618 records this execution with Universe and Functions alone. The predicate transport is also checked. On another path, lines 41037–41046, 42017, 42799 and 43544–43548 record both projection equations with Universe and Sums alone. With a constant second family the projections select between two given values of one type. At that stage a section-valued pair would need separate support for its type.

Two timing distinctions matter.

1. The original driver loads the Unit authority and builds all candidate module packets **before** simulating the different public orders (lines 415–423). Certification and execution of the generic schemas occur at lines 296–309 and 452–491. The Functions-first path documents public permission. Its archived execution leaves $K$ open. The [separate selector test](branches.rs#L135) checks actual projection terms against the B3 kernel before loading the eliminator protocol. These are new test inputs.
2. The world records grants and publication bundles. Its read-only execution path checks each submitted schema (lines 311–401). Reopening repeats the generic executions. Neither the recorded state nor that loop chooses an earlier private body and later retrieves it. The archived `assessment.json` records PEN selection as unrun.

## 3. A permitted early choice and its exact limit

The [new callback test](branches.rs#L346) first replaces $U,*,E$ by a type $A$, a term $c:A$ and an independent hypothetical operation

$$
 H:\prod_{P:A\to\mathcal U_0}P(c)\to\prod_{z:A}P(z).
$$

Both body expressions then use only Universe and Functions. Each instantiates the same registered function equation at a still-open $z$. Its predicate transport checks too. The old kernel separately checks these judgments at the B3 boundary. **Neither assignment proves $H$ computes at $c$.** The operation has a type and no such law. Choosing a body and authenticating the common constructor result are independent steps.

After admission, substitute $A,c,H:=U,*,E$. The two checked maps to the generic equation differ in $K$. Ordinary function beta fixes its specialized right side up to definitional equality. Changing only the right side to the other answer would require the two open results to normalize identically. Their normalized motive arguments differ at the same opaque $E$. The kernel preserves a neutral motive and a lambda as distinct forms (`crates/pen-kernel/src/checker.rs` lines 420–432 and 688–735). With the customary CRP wrapper around the inner motive, the two outer motives become $\lambda t.P(t)$ and $\lambda u.P(z)$. The test keeps both versions separate.

Three checks should remain separate in any reuse claim.

* **Typed images.** `crates/pen-semantic-audit/src/substitution_metatheory.rs` lines 1–9, 61–93 and 248–298 check individual maps, apply them to terms and recheck composites. The probe separately submits the substituted judgment to the stock kernel. A raw substitution theorem alone gives no blanket authority for an arbitrary dependent substitution.
* **Public execution of the substituted expression.** The CRP driver at lines 187–202 and 233–249 redirects any equation whose support includes Unit elimination to the Unit-beta checker. An ordinary outer function application then fails that profile, even when the resulting equation passes the stock kernel. This is a dispatch limitation. It does not establish that the assigned body is ill-typed.
* **The constructor.** The [two-step check](branches.rs#L240) uses the authenticated outer instance $b(*)=a(*)$ followed by the inner $a(*)=m$. In `experiments/pen-unit-audit/src/proof.rs` lines 259–290 and 377–438 an instance must match the exact images and the predicate consequence is checked against that instance. Matching intermediate judgments permits a chain. A single outer receipt cannot simply replace its right side by $m$.

## 4. What an extra input buys

The [new contextual tests](branches.rs#L500) supply two independent ways to choose. In `chosen`, the binary projection acts at $P(z)$. Its arguments are the two actual answers. A smaller input is a unary body $k:[U]U$. Form the single expression

$$
 E\,(\lambda u.P(z))\,a(z)\,(k(z)).
$$

The constant body $k(x)=*$ gives $a(z)$ by an authenticated computation. The identity gives $b(z)$. At $z=*$ even the two outer calls coincide. Both unary bodies and the two projections check in the three-grant world before public elimination. The four-grant world checks the contextual request after publishing elimination. Turning the parameter into an ordinary function value there would additionally need Functions. The lifted maps in `observers` preserve the evidence for a fresh predicate on the linked answer. Crossing the two maps fails in both directions. This demonstrates what a prior input can enforce if a consumer already requires it.

The [separate linkage test](branches.rs#L670) also checks function beta and transport with a hypothetical $K$ after publishing Unit formation and introduction, with elimination still absent. Substituting a concrete eliminator body later is possible by retaining the old equation and supplying a typed map. The `guarded` check demands a literal image of that equation, verifies grants and rechecks the result. This extra check belongs to the test driver. The historical public dispatcher alone does not provide it.

## 5. Later evidence and the remaining boundary

RCS-1 compares the referenced schema with an independently stored expectation before continuing from the authenticated right side (`experiments/pen-replacement-sharing/src/main.rs` lines 64–108 and 180–214). Its three clients use identity and pair data (`docs/open_s0/pen_replacement_sharing/RESULT.md` lines 7–17). None selects between $a$ and $b$. The explicit action-selection experiment in `docs/open_s0/action_capture_v25/result.md` lines 3–28 acts on a supplied Boolean domain and already has a product representation there.

The separate `C:/DEV/atomic/docs/ambient_former_closure_adjudication.md` lines 3–37 and `crates/pen-type/src/ambient_former_internality.rs` in that checkout, lines 1–10, 47–55 and 418–485, allow later application with replayable internal premises and exclude candidate-fresh application heads. `C:/DEV/pen/1_coherence_depth.tex` lines 192–210 allow currying for counting when the same sealed judgment is preserved. Neither provision adds an earlier selector to Use.

The remaining test is to find an independently activated consumer that fixes $K$ under a specific old map, then asks for that same choice at a fresh argument after the supplying context changes. The Function equation already rules out an unrelated reply when its chosen right side remains available. Establishing a need for new storage or a new public operation would additionally require showing why the map or an equivalent contextual application cannot serve that client.

### Source scope

The [driver](branches.ps1#L8) pins the core and experiment sources under `C:/DEV/old atomic folders/atomic-m1-integrated`. Paths without a drive refer there unless otherwise indicated. The CRP-1 registration at lines 730–731 and 738 pins the three Rust sources. Its SHA-256 begins `5A226B78C7B750DD` and the archived result begins `DEDB2CFA2694A6A8`. The maintained Appendix A matches the [previous hash](retention-audit.md). The cited atomic Rust file and pen text begin `B7CA14D9F1F2E7FF` and `23F5BF309EF22B19`. The negative findings concern the cited records and their verification paths.
