# Can a local client tell when the witness changed?

Yes. A public Unit equation with a fixed expected answer separates the two witnesses in the [tie experiment](link.md#when-two-indices-become-equal). The client works with just Universe, Unit formation, introduction and elimination. The contracts examined here do not require an arbitrary program to pass this particular comparison whenever two indices coincide.

## One verified transport and two maps

Let $R(a,t)$ eliminate $t$ into constant Unit $U$ with base $a$. The [driver](observe.rs#L231) authenticates $R(\star,\star)=\star$ and its public transport

$$
P:[U]\mathcal U_0,\ k:P(R(\star,\star))\ \vdash\ k:P(\star).
$$

In the telescope $S:[U,U]U,\ Q:[U]\mathcal U_0,\ d:Q(u)$ put $u=S(\star,\star)$ and $v=S(u,u)$. Before choosing $S$, [two checked maps](observe.rs#L70) instantiate this very same transport.

| Image of $P$ | Image of $k$ | Result type |
|---|---|---|
| Constant $Q(u)$ | $d$ | $Q(u)$ |
| Constant $Q(v)$ | $T=\operatorname{elim}(t\mapsto Q(S(t,t)),d,u)$ | $Q(v)$ |

Each evidence image is already independently typed. The transport passes that image through. The open $d$ fails directly at $Q(v)$. Reifying $S$ as an object function preserves the compiled judgment and requires an extra Functions grant.

Now send $Q$ to constant $U$, $S$ to the constant $b$, and $d$ to $a$. The target context contains separate variables $y,x:U$. The [four cases](observe.rs#L156) take $b=y$ or $\star$ and $a=x$ or $\star$. In each, $u$ and $v$ become $b$. The first map returns $a$, the second $R(a,b)$. The kernel checks the substitutions and the corresponding term and type images. The composition checker verifies that all eight composites equal the respective direct maps. The final images for $P$ agree and the evidence images differ in stock syntax.

## The separating observation

For a result $w$, [ask the public checker](observe.rs#L107) for $R(w,\star)=a$ and its predicate transport. The expected answer $a$ stays fixed.

* With $w=a$, both requests pass. With $w=R(a,y)$ the right-side bridge fails with `TypeMismatch`. Changing the expectation as well to $w$ gives a successful new equation and transport.
* An ordinary typing check gives a second observation. With arbitrary $H:[U]\mathcal U_0$ and $e:H(a)$ the same $e$ checks at $H(a)$ and fails at $H(R(a,y))$. The fixed witness matters.
* Directly submitting $R(a,y)=a$ fails because $y$ is neutral. For $b=\star$, the direct authenticated constructor equation $R(a,\star)=a$ and transport pass. Stock equality still fails. An outer $R(R(a,\star),\star)=a$ asks the bridge for a stock conversion that the separate constructor proof does not supply automatically.

[Changing the parameter](observe.rs#L197) from $y$ to $R(\star,y)$ gives an independent control. Hold $Q$ constant at $U$ and $d=\star$. The composed map is the direct map with $S$ constant at $R(\star,y)$. Both requests have the same final telescope, predicate, seed and result type. Their outputs $R(\star,y)$ and $R(\star,R(\star,y))$ are distinguished by the same fixed observation with the first output as expectation. Dropping the index from the request loses this distinction. The full requests retain different images for $S$.

## Can both endpoints stay fixed?

Yes. The [independent-operation test](observe.rs#L339) starts with two separate binary contextual premises $S,T$, an arbitrary small predicate $Q$, and $d:Q(x)$. Set $u=S(\star,\star)$, $x=T(\star,\star)$ and $b=T(u,u)$. With four grants the program

$$
M=\operatorname{elim}(t\mapsto Q(T(t,t)),d,u)
$$

checks at $Q(b)$ while directly returning $d$ fails. First fix $T$ at the constant $c$, with $c=\star$ or $c$ a fresh variable independent of $y$. Now $d$ itself also works, even before $S$ is chosen. Fix $S$ at either $y$ or $R(\star,y)$. The checker verifies that each composite substitution equals the corresponding direct map, and checks each index separately against $c$. The final telescope still has an arbitrary $Q$ and $d:Q(c)$. Only the image of $S$ differs. The programs obtained from $M$ are stock-distinct despite identical indices, predicate and evidence.

Specialize further to constant $Q=U$ and $d=\star$. The two results are $R(\star,y)$ and $R(\star,R(\star,y))$. The fixed local observation above distinguishes them for both choices of $c$. Thus retaining both indices can still lose the result of a chosen program. The complete maps differ.

### A function-valued alternative

The [second program](observe.rs#L277) implements [DefaultControl](../../../proofs/agda/Wall1/DefaultControl.agda). Eliminate $x$ with motive $t\mapsto Q(t)\to Q(\star)$ and identity base. Eliminate $b$ with motive $t\mapsto Q(x)\to Q(t)$ using that first function as base, then apply to $d$. Four grants refuse this term. Adding Functions admits it. Its two specializations agree in stock comparison for each $c$, since the term uses the two endpoints. Neither specializes to the literal witness $d$ in stock comparison.

At $Q=U,d=\star,c=\star$, both function-valued constructor equations and the final identity application check separately with transport. Direct submission of the combined application equation falls outside the public Unit equation profile. At a fresh neutral $c$ neither constructor step applies. The native checker does not implement the semantic default operation. The test distinguishes path independence, stock equality with $d$, and the availability of individual constructor proofs.

## Which comparison is mandatory?

In the companion checkout, `docs/open_s0/beta_transport/contract.md` lines 7–12 and 20–24 fix a witness for the registered equation. `experiments/pen-unit-audit/src/proof.rs` lines 367–390 enforce that exact transport and replay its reflexive source. `experiments/pen-contextual-rules/src/main.rs` lines 187–286 check a supplied constructor equation, the right-side conversion and the prescribed transport. `docs/open_s0/pen_replacement_sharing/contract.md` lines 5–9 require matching evidence when a duplicate instance is replaced by a reference to that same instance.

The present two maps preserve their respective evidence inputs through substitution. Having the same original transport and later predicate does not identify those inputs. The external driver chose the fixed client. Using it to require an identity on all ties would need a rule identifying the two evidence maps or obliging the program to preserve the fixed observation across them.

## Reproduction

Run from the repository root with PowerShell, Git, tar, Rust 1.88.0 and the locked crates and sparse-index records cached locally.

~~~powershell
./verification/paper1_two_regimes/companion/observe.ps1 -Repository 'C:/DEV/old atomic folders/atomic-m1-integrated'
~~~

[The runner](observe.ps1) extracts commit `2f7145be3ce89fa282378fb5fd59014fc309363a`, verifies five companion files by hash and builds the driver offline without changing the companion checkout. It checks three SHA-256 outputs in a fresh `_build/paper1/observe-*` directory.

| File | SHA-256 |
|---|---|
| `four.json` | `CEFCA9FE271840F841B801378D98D200F6C12CF321C270748172029FACED173A` |
| `observe.json` | `F44913CC95156D5FBC4D9D9E4DBD59C719CD1CA610442D4B637AF973BD97DBC5` |
| `two.json` | `A5478ED05129AE82165C6CBD7C40AAC315D0AB35DC43D439F1787426B77EFAEF` |
