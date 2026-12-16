# What survives the issuer's exit?

The four-grant checker can replay a chosen answer from its exact transport goal, even after the issuer exits. Its saved public world alone cannot identify the answer. The histories also coincide when the driver keeps the endpoints and an independently successful replacement for the original answer. The registered replay uses a caller-supplied request. I found no requirement that the caller discard it while still reproducing the original answer.

## Commit before issuing

Let $R(a,t)$ eliminate $t$ into constant Unit $U$. Fix $S,T:[U,U]U$, $u=S(\star,\star)$, $x=T(\star,\star)$, $b=T(u,u)$, a predicate $Q:[U]\mathcal U_0$ and $d:Q(x)$. Use the [two-operation program](observe.md#can-both-endpoints-stay-fixed)

$$
M=\operatorname{elim}(t\mapsto Q(T(t,t)),d,u):Q(b).
$$

A [caller process](retention.rs#L134) obtains the public constructor equation $\operatorname{elim}(\Delta Q(b),M,\star)=M$ and its predicate transport. It also stores three independent terminal requests, their exact consequences and proof digests before any issuer starts. Write $s_0=w$ for a fresh Unit variable, $s_{i+1}=R(\star,s_i)$ and $W_i=R(\star,s_i)$. Request $i$ is $R(W_i,\star)=W_i$ for $i=0,1,2$.

[Three issuers](retention.rs#L188) independently check the original program and request. Each first sets $T$ constantly to $\star$. The new indices are both $\star$. A new choice of $d$ is already legal there, although directly typing $d:Q(b)$ failed at the original open problem. In branch $i$ set $S$ constantly to $s_i$, $Q$ constantly to $U$, and $d=\star$. The carried answer is $W_i$. The replacement yields $\star$. The kernel verifies each substitution and equality of the staged and direct maps on both the original equation and its evidence context.

## Where records coincide

* `world.json` contains the profile, compiler identity, publications and grants. It is already identical before $S$ is chosen and remains unchanged. `before.json` records the common proof and first change of context, including the replacement proof.
* The maps first differ when the issuer supplies the image of $S$. Their normalized witness terms, typing proofs, constructor instances, exact transport goals and completed transports differ too.
* `endpoints.json` records the final context, the checked images of both indices, predicate, seed, target type and the entire reissued transport for $\star$. All three copies are identical. Dropping the map **and** the chosen witness or any independent record of it loses the distinction. This projection is a policy of the experiment.

The [launcher](retention.ps1#L90) waits for each issuer to exit, then starts a separate process for each of nine policies. Each reader gets the same protocol, the world and at most one payload. Its command identifies only the policy. The [reader](retention.rs#L259) opens files in its own working directory. This is a data-flow check, with no claim of filesystem isolation.

| Additional payload | Exact replays of chosen typing and transport | What the reader does |
|---|---:|---|
| None | 0/3 | Reissue the identity at the intermediate tie. |
| Endpoint record | 0/3 | Verify the endpoint checks and replacement proof. |
| Full substitution images and digests | 3/3 | Reconstruct the typed map and apply it to the chosen program. |
| One hidden Unit term $s_i$ | 3/3 | Form $R(\star,s_i)$. |
| One Unit answer $W_i$ | 3/3 | Check the supplied expression. |
| Native typing proof | 3/3 | Recover its schema and recompute the full proof. |
| UPA-1 constructor instance | 3/3 | Read its right side and reconstruct the entire instance. |
| Exact public transport goal | 3/3 | Read the target argument and reproduce the entire schema. |
| One public yes/no result | 2/3 | Decode using a table for the first pair only. |

The [map decoder](retention.rs#L162) verifies the substitution from its images and checks the compiled readback. Only that policy reconstructs the original substitution. Other successful readers reproduce the terminal result and its complete evidence without requiring the original map. Serialized receipts are data for rechecking. They give no extra grants. The decoder covers the displayed family.

The yes/no observation $R(s_i,\star)=w$ returns true, false, false. A single bit is sufficient and necessary for the first pair given the shared protocol and known pair. With zero bits the two outputs would be indistinguishable to a deterministic reader. The third history gives an actual collision. Its reader returns the second answer and passes the second caller's test while failing the third. A single Unit term here has unbounded potential syntax size.

## Keep the expectation fixed or move it too?

The [independent auditor](retention.rs#L315) compares each replay against the issuing proof and all three precommitted expectations. Supplied with answer $W_j$, the constructor request $R(W_j,\star)=W_i$ succeeds exactly for $i=j$. A mismatch gives `TypeMismatch`, and pairing that changed equation with the old exact transport goal fails the claim check. The identity replacement passes its own request and none of the three chosen requests.

Under $w\mapsto R(\star,w)$, moving the entire request sends $i$ to $i+1$. Both adjacent changes pass. Each composite substitution equals the next issuer's direct map on the equation and its evidence context. The fresh public proof of the moved claim is identical to the next issuer's complete proof. Holding the old right side fixed while moving the result gives a different question that fails.

In the companion's `experiments/pen-contextual-rules/src/main.rs` lines 371–402, execution reads an immutable world and reopening reconstructs the publications. Lines 469–489 test equality of proofs by resupplying the same schemas. The transport comparison at lines 251–264 requires the exact consequence of that supplied equation. The [sharing client](downstream.md) also transmits expected schemas. The caller's prior commitment in this experiment is an independent input. The world does not authenticate its connection to a particular lost history. Requiring the loss of all distinguishing inputs while still enforcing that link would need an additional public rule.

## Reproduce

With PowerShell, Git, tar, Rust 1.88.0 and the locked crates and sparse-index records cached locally, run from the project root

~~~powershell
./verification/paper1_two_regimes/companion/retention.ps1 -Repository 'C:/DEV/old atomic folders/atomic-m1-integrated'
~~~

The runner exports commit `2f7145be3ce89fa282378fb5fd59014fc309363a`, pins five companion files and builds [the driver](retention.rs) offline using [the existing typed substitution checks](selector.rs#L71). The separate checkout remains unchanged. The new `_build/paper1/retention-*` directory contains all receipts. The summary binds the individual files and 27 replay outputs by digest.

| Output | SHA-256 |
|---|---|
| `issuer-0/world.json` | `CEFCA9FE271840F841B801378D98D200F6C12CF321C270748172029FACED173A` |
| `commit.json` | `157FEBF033CCCEFCDA3EB8832EDC201199D80FBA9F00AAD154196544E0A851F9` |
| `retention.json` | `97001466D1888B687B26371A170607689D28722041C4CD3B40999BBA3465409C` |
