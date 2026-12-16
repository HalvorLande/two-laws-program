# Checking a later answer against a fixed transport goal

The [one-argument experiment](unary.md) found two well-typed receipts that could trade places. Here a later checker receives a separate expected equation and transport claim. On this input the existing four-grant checker rejects both exchanges when the late operation constantly returns a fresh variable. If the proposed answer supplies both the equation and its own transport claim, every tested pair of that form passes.

## Reproduce the check

Use PowerShell, Git, tar, Rust 1.88.0 and the locked crates and sparse-index records already cached locally. From the repository root run

~~~powershell
./verification/paper1_two_regimes/companion/link.ps1 -Repository 'C:/DEV/old atomic folders/atomic-m1-integrated'
~~~

[The runner](link.ps1) extracts the kernel tree at `2f7145be3ce89fa282378fb5fd59014fc309363a`, pins five companion files, and builds the [driver](link.rs) offline alongside the original CRP-1 source. A wrapper around the [substitution checks](selector.rs#L71) in the private build verifies changes to both equation and evidence contexts. The separate companion checkout stays unchanged. Each run checks the following SHA-256 values under a new `_build/paper1/link-*` directory.

| File | SHA-256 |
|---|---|
| `four.json` | `CEFCA9FE271840F841B801378D98D200F6C12CF321C270748172029FACED173A` |
| `anchors.json` | `633D857C60419E6907AB6DF6B0DD51E4359CBC202AA98C91DFA05850F1E255B0` |
| `offers.json` | `0DE96E27B8F8FAFB32E8E3876F8FF30A0F97921380CFDC12E07202F2A19E14BC` |
| `erasure.json` | `A0DA285E567D45B0AB364C8D61EDAF1125BA8241575B2F6EF37EE9D59CFCCCDE` |
| `link.json` | `562DA0658B4B17AE605F3410593CDA86C40A3D1F44D98D3B83CFFFC0775C578F` |
| `tie.json` | `3F0069F86643FF26094A356F631096841B560A18530D7EAEC9F1AC456ED598EA` |

## What is held fixed?

In $(z:U,S:[U,U]U)$, let $R(a,b)$ eliminate $b$ into constant Unit with base $a$. Use the five sources $\star,z,u=S(\star,\star),v=S(u,u),R(\star,\star)$ in that order. The [issuer](link.rs#L91) obtains the equations $R(t,\star)=t$ and their predicate transports. It sends $z$ to $\star$, keeps $S$ open and verifies the images of the equation and transport. It records the resulting **raw** equation and its transport schema in `anchors.json`. It separately supplies the same unary encoding as in the previous experiment in `offers.json`. The original grants, with no record of individual executions, are in `four.json`. The extra check log `erasure.json` stays with the issuer.

A [fresh process](link.rs#L214) reopens those grants and the two files of schemas and receipts. It rechecks the saved schemas and their transports. The external reader decodes each offered body to a residual with the old mark erased. Its decoder is limited to this panel and performs the one needed constructor contraction. The checker verifies changes of context, including those keeping the predicate and its evidence variable, for the expected and proposed equations. The late context has an independent variable $y:U$. The late operation is first projection, second projection, constant $y$, or the fresh test of [MovingNeutral.Simple](../../../proofs/agda/Wall1/MovingNeutral.agda) with $w=R(\star,y)$ and $S(a,b)=R(y,R(y,R(a,R(b,w))))$.

The experiment assumes the expected schema can be trusted independently of the proposed body. The verifier has no evidence for that assumption in its saved grants. The issuer and the verifier use the same world before and after the tests. Hash checks establish replay consistency.

## What does the public checker reject?

For expected term $e$ and proposed term $c$, the [driver](link.rs#L180) compares four judgments. Their outcomes agree on these 40 trials. The rejection mechanisms differ.

| What is supplied | Result when $e$ and $c$ differ on this panel |
|---|---|
| $y,Q:[U]\mathcal U_0,d:Q(e)\vdash d:Q(c)$ with the term fixed | Stock typing returns `TypeMismatch`. |
| Fixed equation $R(e,\star)=e$ with $d:Q(R(e,\star))$ and the target changed to $Q(c)$ | The new claim differs from the prescribed consequence. |
| Candidate equation $R(c,\star)=c$ paired with the entire original transport goal | The original claim differs from the prescribed consequence of this equation. |
| Equation $R(e,\star)=c$ with its own exact transport claim | The schema comparison passes, then the presentation bridge from $c$ to $e$ returns `TypeMismatch`. |

The last check isolates the failure after literal goal matching. See `experiments/pen-contextual-rules/src/main.rs` lines 187–258 in the pinned companion. In every trial an independently reissued $R(c,\star)=c$ with **its own** consequence passes.

| Expected source and offered receipt | First | Second | Constant $y$ | Fresh test |
|---|---|---|---|---|
| $\star$ with itself, $u$ with itself | pass | pass | pass | pass |
| $\star$ and $z$ exchanged both ways | pass | pass | pass | pass |
| $\star$ and $u$ exchanged both ways | pass | pass | reject | reject |
| $u$ and $v$ exchanged both ways | pass | pass | pass | reject |
| $R(\star,\star)$ with either its own normalized receipt or the point receipt | reject | reject | reject | reject |

The last row explains the scope of the minimum in [ContextualReceipt.Verification](../../../proofs/agda/Wall1/ContextualReceipt.agda). Both receipts decode to $\star$. The saved equation for $t=R(\star,\star)$ asks for $R(R(\star,\star),\star)=R(\star,\star)$. A separate authenticated step verifies $R(\star,\star)=\star$ and its predicate transport even though stock retyping fails. This second step starts from a different evidence type. Submitting it as the original transport fails. Checking a normalized residual suffices for the modeled answer up to Unit conversion. A fixed original public schema can distinguish two sources with that same residual.

## Why the witness matters

[Two controls](link.rs#L139) keep the target and telescope fixed while changing the witness in an ordinary typing request. In $y:U,Q:[U]\mathcal U_0,d:Q(\star)$, the term $d$ fails at $Q(y)$. Dependent Unit elimination with motive $Q$ and base $d$ succeeds under all four original grants.

In the reverse direction start with $d:Q(y)$ and ask for $Q(\star)$. The term $d$ fails both before and after adding Functions. The witness obtained by eliminating $y$ with motive $t\mapsto Q(t)\to Q(\star)$ and identity base, then applying the result to $d$, is refused under four grants for missing Functions. A separate five-grant world accepts it. This tests a particular witness. It leaves open whether another four-grant construction could serve that target. Neither change of witness is an allowed edit to a fixed CRP-1 transport claim.

## When two indices become equal

In the separate [four-grant control](link.rs#L307), take $u=S(\star,\star)$ and $v=S(u,u)$ with $S$ still open. For $d:Q(u)$, direct use of $d$ at $Q(v)$ fails. The checker accepts the dependent Unit eliminator

$$
\operatorname{elim}\bigl(t\mapsto Q(S(t,t)),d,u\bigr):Q(v).
$$

The driver verifies one simultaneous substitution into the context $y:U,Q:[U]\mathcal U_0,d:Q(y)$. It sends $S$ to the constant operation returning $y$ and leaves $Q,d$ as variables. The two indices now coincide. The checker verifies that the actual compiled image has type $Q(y)$ and agrees with $\operatorname{elim}(t\mapsto Q(y),d,y)$. The variable $d$ also checks at $Q(y)$. Stock equality between the two witnesses returns `TypeMismatch`. Since $y$ is neutral, the constructor equation does not contract the eliminator here.

This is a test of one open program and its specialization. [TiedEvidence](../../../proofs/agda/Wall1/TiedEvidence.agda) treats the quantified claim in its specified positive fragment. The native test does not establish that every program admitted by the checker lies in that fragment.
