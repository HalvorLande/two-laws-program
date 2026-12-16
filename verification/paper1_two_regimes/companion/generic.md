# Two ways to reach the same open query

**The archived Unit interface gives access to the generic query $P(u)$.** A later restriction and an earlier change of family can yield the same requested type. The checked terms, methods and full substitutions still distinguish the two paths. The native interface checks the supplied judgment. It does not require an implementation that receives only the normalized type and has to honor both paths from that type alone.

## Reproduce

Run [generic.ps1](generic.ps1) from the repository root in PowerShell.

~~~powershell
& .\verification\paper1_two_regimes\companion\generic.ps1 -Repository 'C:\DEV\old atomic folders\atomic-m1-integrated'
~~~

The launcher builds an isolated copy of core commit `2f7145be3ce89fa282378fb5fd59014fc309363a` with Rust 1.88.0, offline and locked. It pins the additional checker sources and four archived files under `docs/open_s0`. One process [reconstructs the original request](generic.rs#L94). A second independently checks that record, reopens both worlds and executes the new tests.

| Output | SHA-256 |
|---|---|
| `source.json` | `B4C1E45B6F14BF660475EB85D12C28334213B1FCDF417D9E34648AB329BF608B` |
| `generic.json` | `7263E1245690E89AF1A94AFE08403815E021011ECB455F317AE0BD26C0F99C5C` |
| `independent.json` | `9AE3B1CE8C9E3B23F704914C2E601D3598F2416886D63CDB37865F9F2665E5CA` |

## Original request and available evidence

The UPA-1 record `pen_unit_audit/result.json` gives the open judgment $E\,P\,m\,u:P(u)$ with $m:P(\star)$ and fresh $u:U$. The driver checks its term against application of the registered GF2 filler. The old B3 boundary returns `UnknownGlobal`. The empty UPA world refuses the call. Reopening the archived `public_state.json` with the reconstructed `package.json` accepts the original query literally. The eight archived constructor equations and transports also replay.

The first four CRP-1 publications in `pen_contextual_rules/result.json` reproduce the registered computations and transport under Universe and the three Unit rules. The contextual use expands $P$ to $\lambda x.P(x)$. This distinction is visible at the opaque head $E$. Reifying the family as an ordinary function leaves the backend judgment unchanged but requires a fifth public rule, Functions.

## Which path is visible?

Write $R(a,b)=E\,(\lambda x.U)\,a\,b$, $t(u)=R(\star,u)$, $s(u)=R(u,u)$ and $r=R(\star,\star)$. Both indices take the value $r$ at $\star$. Use a single target context with $P:U\to\mathcal U_0$, $m:P(r)$, $v:P(\star)$ and $u:U$. For $h=t,s$, let $H_h=\lambda x.P(h(x))$.

| [Path](generic.rs#L263) | Before restricting the argument | Argument | Result |
|---|---|---|---|
| A changes the family | $E\,H_h\,m\,u:P(h(u))$ | $u$ | $P(h(u))$ |
| B keeps the family | $E\,P\,v\,u:P(u)$ | $h(u)$ | $P(h(u))$ |

The driver verifies the prefix map, its lift under $u$, the argument substitution and their composite. Applying the retained section gives exactly the term obtained by substituting into the original open judgment. Each public CRP typing request independently checks as well, with the contextual motive wrapper.

* [Fixed index](generic.rs#L449). The two normalized types agree. Lifting a fresh $D:\mathcal U_0\to\mathcal U_0$ and evidence $d:D(\mathrm{type})$ gives identical checked judgments with different substitution digests. Stock equality of the two applications fails. With a predicate on the **term**, both attempts to reuse fixed evidence for the other reply fail.
* [Changing assignments](generic.rs#L678). Replacing $t$ by $s$ on A alone changes the type and breaks both crossed type observations. Updating B's argument restores agreement of types. B retains the same generic judgment, method and complete constructor transport. Its old constructor claim remains valid. A changes its motive, and its previous map rejects the new constructor claim and transport.
* **Constructor boundary.** Closing $u$ at $\star$ gives a constructor step on A. On B the scrutinee is still $r$. The checker authenticates $r\to\star$ separately. Stock equality $r=\star$ fails, as do both attempts to interchange $m$ and $v$ by stock conversion. UPA rejects the proposed outer step with the unreduced argument. CRP reports `Unit beta scrutinee is not the constructor`.
* **Shared method.** The controls $h(u)=u$ and $h(u)=\star$ both preserve the point, allowing one common $m:P(\star)$. Closing $u$ fires both paths. At the identity index UPA still distinguishes the bare and expanded motives. Both CRP paths now produce the very same contextual request. At the constant point the paths remain distinct under both presentations.

## What if the family changes again?

The [future assignments](generic.rs#L557) use one context with $Q$, $n_1:Q(r)$, $n_2:Q(R(r,\star))$, $v':Q(\star)$ and $u:U$. Each assignment keeps its selected methods fixed between $t$ and $s$.

| $P$ becomes | Method on A | Method on B | Class on A at both indices |
|---|---|---|---|
| $Q$ | $n_1$ | $v'$ | 1 |
| $\lambda x.Q(x)$ | $n_1$ | $v'$ | 1 |
| $\lambda x.Q(R(x,\star))$ | $n_2$ | $n_1$ | 2 |
| $\lambda x.Q(r)$ | $n_1$ | $n_1$ | 3 |

All 16 ordered comparisons give the same three classes for A at $t$ and at $s$. This holds for the normalized types, complete composed maps, checked terms, UPA constructor transports and [lifted type observations](generic.rs#L510). Consequently A's first image in this panel determines A's second image even though it cannot identify whether the supplied family was $Q$ or its expansion. B's direct UPA terms and constructor transports distinguish all four assignments.

There is a contrasting pair. Take the first index constantly $\star$, the second the identity, and assign $P$ either $Q$ or $\lambda x.Q(\star)$ with the same $m:Q(\star)$. The first A images coincide even with their complete composed maps. The second A images differ. Keeping the supplied future map resolves this ambiguity.

## Changing the family and the fresh argument independently

The [independent assignments](generic.rs#L784) change $P$ to $g$, supply a method at $g(r)$ and send $u$ to $a$. They vary six families over seven arguments. In file order the families are $Q$, $\lambda x.Q(t(r))$, $\lambda x.Q(x)$, $\lambda x.Q(r)$, $\lambda x.Q(R(x,\star))$ and $\lambda x.Q(t(x))$. The arguments are $\star$, $r$, $u$, $t(u)$, $s(u)$, $R(u,\star)$ and $(\lambda x.x)\,r$. Each reducible last argument gives exactly the checked map for $r$.

For every assignment both A applications typecheck and the underlying constructor claims reissue. The 42 cases give 16 distinct normalized input types $g(t(a))$. Two inputs require different output types $g(s(a))$. The table shows one conflicting pair per input.

| $g$ | $a$ | Method type | Input | Required output |
|---|---|---|---|---|
| $Q$ | $r$ | $Q(r)$ | $Q(t(r))$ | $Q(s(r))$ |
| $\lambda x.Q(t(r))$ | $r$ | $Q(t(r))$ | $Q(t(r))$ | $Q(t(r))$ |
| $Q$ | $t(u)$ | $Q(r)$ | $Q(t(t(u)))$ | $Q(s(t(u)))$ |
| $\lambda x.Q(t(x))$ | $u$ | $Q(t(r))$ | $Q(t(t(u)))$ | $Q(t(s(u)))$ |

For both pairs, fixed predicate evidence crosses at the input and fails at the output and at the method type. The second conflict uses two dependent families. Retaining the normalized method type along with the input gives 18 distinct pairs. Each determines a single output in this finite panel. The separate [Agda theorem](../../../proofs/agda/Wall1/GenericObservation.agda) gives the exact criterion for raw terms admitting both normal observations.

## Scope

The [fixed-map comparison](generic.rs#L249) reruns the source and compares its normalized image with an expected reply. It is an experimental check. Neither world acquires a new publication during these queries. The experiment demonstrates access to both paths and identifies what distinguishes them. Deriving a requirement for one reader to commute on the generic query, as in [ForkExtension](../../../proofs/agda/Wall1/ForkExtension.agda), still needs a separate argument. The [application](../../../proofs/agda/Wall1/GenericService.agda) and [two-type](../../../proofs/agda/Wall1/GenericPair.agda) proofs characterize exactly when a generic extension could succeed.
