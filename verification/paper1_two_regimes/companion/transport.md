# Using a certified Unit step inside a dependent application

**The two authenticated steps have matching predicate types.** A client given the two implications explicitly can compose them. In this interface, applying the recorded proof terms as ordinary stock functions fails. The difference is observable even with the original evidence and both published rules available.

## Reproduce

Run [transport.ps1](transport.ps1) from the repository root in PowerShell.

~~~powershell
& .\verification\paper1_two_regimes\companion\transport.ps1 -Repository 'C:\DEV\old atomic folders\atomic-m1-integrated'
~~~

The launcher extracts core commit `2f7145be3ce89fa282378fb5fd59014fc309363a` and builds the pinned experiment sources with Rust 1.88.0 offline and locked. It uses [generic.rs](generic.rs#L94) to reconstruct the same archived authority as the [generic access test](generic.md). [Two processes](transport.rs#L7) issue and replay the original request. Replay reopens UPA-1 and two CRP-1 worlds. The first world has Universe and the three Unit rules. The second world adds the archived Functions module. No new rule is published during either query.

| Artifact | SHA-256 |
|---|---|
| `source.json` | `B4C1E45B6F14BF660475EB85D12C28334213B1FCDF417D9E34648AB329BF608B` |
| `graph.json` | `5839B69034251F2C1E1659A34864A7C15ED9BF4CD89C1BCA8E6B85130C29BE39` |
| `retraction.json` | `2F9CFA921164DD9A7E22EB1740F25BCBCB98C82601B6422207ED1377E522B0AE` |

## Four public rules

Use $r=E\,(\lambda x.U)\,\star\,\star$, a family $P$ over $U$, methods $v,w:P(\star)$ and $m:P(r)$. The [graph experiment](transport.rs#L302) uses the contextual presentation $B(x)=E\,(\lambda t.P(t))\,v\,x$. The lambda here matters because $E$ is opaque to stock conversion. Use a fresh small predicate $D(x,z)$ for $x:U$ and $z:P(x)$, and evidence $q:D(r,B(r))$.

| Authenticated computation | Predicate used to specialize its evidence context | Required input type | Resulting target type |
|---|---|---|---|
| $r\to\star$ | $x\mapsto D(x,B(x))$ | $D(r,B(r))$ | $D(\star,B(\star))$ |
| $B(\star)\to v$ | $z\mapsto D(\star,z)$ | $D(\star,B(\star))$ | $D(\star,v)$ |

Each [issued transport](transport.rs#L79) uses the exact contextual computation and matches a separately replayed UPA instance. The [specialization](transport.rs#L100) checks a typed simultaneous substitution from the receipt's evidence context, then checks both displayed endpoint types against the images. The first map uses the original $q$. For the second map the driver extends the context by a fresh variable at the intermediate type. The driver checks the shared type in both links. It has no native operation that cuts the first authenticated conclusion directly into the second.

* **Evidence.** The original $q$ fails stock typing at the intermediate and final types. It also fails when $v$ is replaced by $w$ or $B(r)$ by $m$. [Maps using the wrong evidence](transport.rs#L212) return `Unknown(KernelCouldNotCertify)`. The driver separately checks `TypeMismatch` on the corresponding stock judgment. An unknown map result alone would be inconclusive.
* **Method.** Set $A(y)=E\,(\lambda x.P(E\,(\lambda t.U)\,\star\,x))\,y\,\star$. Its step to $y$ and the specialized predicate $D(r,-)$ work for $y=B(r)$ and independently for $y=m$. These two choices still require different evidence. Even asking for $B(r)=m$ with both sides typed in $P(r)$ fails the public constructor test because the scrutinee remains $r$.
* **Public support.** The first row's graph is a substitution into the backend evidence context. Submitting that graph as a standalone object lambda to the four-rule world requires Functions. The contextual predicate declaration already permits dependency on both variables.

## Five public rules

The [second experiment](transport.rs#L416) asks for the function-valued section

$$
h(x)=E\,(\lambda t.P(t)\to P(\star))\,(\lambda z:P(\star).z)\,x.
$$

The four-rule world refuses its constructor transport because Functions is missing. The five-rule world accepts the instance and its transport. With a fresh $J:P(\star)\to\mathcal U_0$, the same checks give three successive type changes.

| Computation | Target type after specialization |
|---|---|
| Start | $J(h(r)(B(r)))$ |
| $r\to\star$ at the graph $x\mapsto J(h(x)(B(x)))$ | $J(h(\star)(B(\star)))$ |
| $B(\star)\to v$ | $J(h(\star)(v))$ |
| $h(\star)\to\mathrm{id}$ | $J(v)$ by stock beta |

Here $h(r)(m)$ also has type $P(\star)$. Its predicate evidence fails at $J(h(r)(B(r)))$. Neither stock equality nor the registered single-step equation profile accepts $h(r)(B(r))=v$ directly.

## What composition actually uses

The [composition checks](transport.rs#L230) supply each link as a contextual premise with the input and output types in its row. CRP accepts the composite in both panels. For a separate test the stock kernel receives fresh variables at the full universal transport types. The iterated application checks in both panels. Replacing any nonempty subset of those variables by the actual receipt lambdas fails stock typing, all three replacements in the graph experiment and all seven in the function experiment. The JSON field `mask` gives the replaced positions, starting with the first step at bit zero.

[Direct application at the family](transport.rs#L165) isolates the issue. For a supplied comparison $e:\prod_{F:U\to\mathcal U_0}F(r)\to F(\star)$, the terms $e(P,B(r))$ and $e(P,m)$ check in $P(\star)$. Neither is stock equal to $v$ or to $h(r)$ applied to the same input. Applying the exported proof lambda at $P$ to either input gives that input back at $P(r)$ by stock conversion. At $P(\star)$ it fails. The UPA and CRP dispatchers authenticate their specific universal and contextual consequences and reject the directly substituted judgments. The tests establish which premises and typed maps work in these public interfaces. They leave general admissibility of dependent cuts and identification of a supplied comparison with the chosen $h$ to separate arguments.
