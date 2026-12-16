# Do calls to a delayed reader agree with the constant?

The [driver](behave.rs) repeats the [representative experiment](represent.md) with a function slot and a separately supplied argument. The archived checker treats the reader as an opaque declaration. We test this checker, then supply explicit old terms for the declaration by typed substitution. These runs leave native correspondence with the proposed reader rule open.

## Eight calls

Write $A=P(\star)$ and $E_X(x,i)=E(\lambda t:U.X,x,i)$. Share $P:[U]\mathcal U_0$, $v,w:A$, $Q:[A]\mathcal U_0$, $k:[A]U$ and $z:U$. For each $x$ in $v,w$ the two assignments to $g:U\to A$ in the [mixed context](behave.rs#L103) with $R_A:[U,A]A$ are

$$
D_x=\lambda t:U.R_A(t,x),\qquad K_x=\lambda t:U.x.
$$

Supply a second slot $i:U$ with $\star$, $(\lambda t:U.\star)(z)$, $c=E_U(\star,\star)$ or $z$. The first two assignments for $i$ normalize identically. The closed composite $c$ stays distinct from $\star$ under stock conversion.

[Each trial](behave.rs#L217) checks the specialized judgments for $g(i)$ and $Q(g(i))$ against the expressions written directly. The delayed call normalizes to the bare contextual occurrence $R_A(i,x)$. An identity beta expansion around that occurrence under the binder preserves the checked function, map and applied result. The public spelling of $D_x$ requires Functions. The bare occurrence already checks with the previous four modules for $\star,c,z$. The discard expression in the second index itself requires Functions.

| Assignment to $R_A$ | Stock agreements of $D_x(i)$ with $x$ |
|---|---:|
| Opaque | 0/8 |
| $\lambda t.\lambda a.a$ | 8/8 |
| $\lambda t.\lambda a.y$ with $y$ the other payload | 0/8 |
| $\lambda t.\lambda a.E_A(a,t)$ | 0/8 |

The identity implementation ignores the index, so it succeeds even at free $z$. The opaque functions themselves differ for both payloads, and their result fibres differ in all eight calls. The [comparisons](generic.rs#L415) check stock equality and transfer of fresh predicate evidence in both directions.

## Dependent substitution

[Supply](behave.rs#L160) $g\mapsto D_x$ first, leaving the index open, then specialize the index. Compare this composite with the simultaneous assignment. Also compare the delayed assignment followed by the identity implementation with the direct assignment $g\mapsto K_x$ in the old target. Extend both comparisons successively by

$$
e:Q(g(i)),\qquad B:[Q(g(i))]\mathcal U_0,\qquad b:B(e).
$$

Both comparisons agree on normalized assignments and digests at all 24 lifts. At the deepest point they also agree on the checked judgment for $b:B(e)$. With $R_A$ opaque, identity images between the delayed and constant targets give `Unknown(KernelCouldNotCertify)` at all 24 lifts in both directions. This checks only those identity images.

## What the registered Unit rule supplies

With the eliminator implementation, [two separate transports](behave.rs#L359) have matching endpoints for each $x$.

$$
Q(E_A(x,c))\longrightarrow Q(E_A(x,\star))\longrightarrow Q(x).
$$

The first uses the registered equation for $c$ under $\lambda t.Q(E_A(x,t))$. The second uses the equation for $E_A(x,\star)$ under $Q$. Each [specialization](behave.rs#L312) requires its own source evidence, which fails stock checking at the target. The driver checks the common middle expression and makes no claim of a composed native transport. Both public worlds refuse the direct equation $E_A(x,i)=x$ when $i=c$ or $i=z$, giving `Unit beta scrutinee is not the constructor`.

## What disappears with a constant tag

Instantiate the [fresh-function test](../../../proofs/agda/Wall1/RepresentProbe.agda) on $F=U\to A$ with a second opaque declaration $R_U:[U,U]U$. Write $C_U(i,x,y)$ for the [function-valued code](fun-index.md) $C_i(x,y)$ at payload type $U$. Form

$$
T(t,u)=\lambda f:F\to U.R_U(f(t),C_U(f(u),\star,\star)),\qquad
Y=\lambda f:F\to U.\star.
$$

For each payload, [compare](behave.rs#L411) $T(D_x,D_x)$, $T(D_x,K_x)$ and $T(K_x,K_x)$ pairwise. Keep the binder, apply to a free tag, apply to $\lambda g.\star$, or apply to $\lambda g.k(g(i))$ for each of the four indices. Specializing a free tag in the checked mixed test gives the same result as direct application.

In the two constant-tag cases all three replies agree. In the other twelve cases all three differ. With $R_U$ opaque, **none of the 42 replies agrees with the corresponding $Y$**, including the diagonal tests. Replacing $R_A$ by the identity implementation makes each triple agree. Independently, replacing $R_U$ by the constant point makes every reply agree with $Y$. Thus equality after a particular tag and success of the reader test are separate observations.

## Reproduction

Run [behave.ps1](behave.ps1) from the workspace root.

```powershell
& .\verification\paper1_two_regimes\companion\behave.ps1 -Repository 'C:\DEV\old atomic folders\atomic-m1-integrated'
```

The launcher builds core commit `2f7145be3ce89fa282378fb5fd59014fc309363a` with Rust 1.88.0 offline and locked dependencies. It checks the companion sources against pinned hashes. The [driver](behave.rs#L5) issues and replays in separate processes and checks that the public worlds stay unchanged. Two clean builds produced matching hashes.

| Artifact | SHA-256 |
|---|---|
| `source.json` | `B4C1E45B6F14BF660475EB85D12C28334213B1FCDF417D9E34648AB329BF608B` |
| `behave.json` | `9149BB67B4E51F7C83A542416D055FEF57126E2D70BF242AFABF41DF10BB33EE` |
