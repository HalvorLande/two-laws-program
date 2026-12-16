# Can Unit transport extract a payload?

[Native driver](readout.rs) · [Pinned launcher](readout.ps1) · [Earlier selector tests](coverage.md) · [Transport authority](transport-audit.md)

**The receipt remembers the method. The reusable Unit value is exactly the supplied seed.** The native test distinguishes what was authenticated, what a constant predicate returns and what an independent transport operand could do.

## The archived calculation

Work under $P:[U]\mathcal U_0$, $x,y:A$ with $A=P(\star)$. [Issue](readout.rs#L108) an authenticated Unit constructor comparison $L_m=E(M,m,\star)\to m$ at $M(\star)$, which is stock-convertible to $A$. Choose $m=x$ or $y$ and one of three motives.

| Motive $M$ | UPA-1 instance | Same instance from contextual CRP-1 |
|---|---|---|
| $\lambda t.P(\star)$ | Checked | Checked |
| $P$ | Checked | CRP wraps its motive |
| $\lambda t.P(t)$ | Checked | Checked |

The six transport records are distinct. Each records the original comparison and evidence context, including the method. For a fresh small predicate $Q$ the evidence slot is $q:Q(L_m)$. The stored transport goal has term

$$
 R_m=\lambda Q:(M(\star)\to\mathcal U_0).\lambda q:Q(L_m).q
 \qquad\text{at}\qquad
 \prod_{Q:M(\star)\to\mathcal U_0}Q(L_m)\to Q(m).
$$

The authenticated rule checks the converted conclusion. The stock kernel refuses that universal type for this lambda, and ordinary typing of $q$ fails at $Q(m)$. The stock check at $Q(L_m)$ succeeds.

For the [direct and wrapped routes](readout.rs#L433), stock equality of the left endpoints and both fresh predicate transfers fail before replacing $P$. Compose the typed maps with $P:=\lambda t.P(t)$ and reissue both instances. The normalized maps, endpoints and full transport records now agree. The constant motive route keeps its own map under the same substitution.

## The constant predicate

[Specialize](readout.rs#L164) at $Q=\lambda a:A.U$ and independently choose $d=\star$ or $d=E(\lambda t.U,\star,\star)$. The six receipts give twelve cases. The proof rule itself still expects its registered goal. Asking UPA-1 to certify the individual result as a new transport claim fails. CRP-1 also rejects a specialized claim in place of the exact contextual schema.

Two ordinary checks explain what can nevertheless be reused.

1. [Instantiate the actual evidence context](readout.rs#L198) with $Q,d$. Both substituted endpoint types check equal to $U$, and the substituted evidence is $d$. Introducing a fresh Unit premise first and then substituting $d$ gives the same map as directly choosing $d$. The map digests across the six authority contexts remain pairwise distinct at seed $\star$.
2. [Check the lambda directly](readout.rs#L188) at the constant predicate. In all twelve cases the partial application is stock-equal to $\lambda u:U.u$ at $U\to U$, and the full application is stock-equal to $d$ at $U$. Both comparisons also pass fresh dependent predicate tests in both directions. This uses only ordinary typing and beta of lambdas. It needs no stock typing of the converted universal judgment.

The displayed application written with public object lambdas requires Functions. The four grants accept its reduced expression $d$. That check is independent of the availability of object functions.

## Can the result retain two inputs?

[Abstract](readout.rs#L57) the actual application into a candidate $K:[x:A,y:A]U$ over $P$ alone. The typed substitution checker normalizes its image to $\lambda x.\lambda y.d$. [Holding $x$ fixed](readout.rs#L89) gives the unary image $\lambda y.d$. Composing the first assignment into the selector $S(x,y)=E(\lambda t.A,x,K[x,y])$ gives precisely the map obtained by abstracting the whole selector directly.

For a fixed seed the six cases yield identical normalized images and digests for these output maps. The public four-grant expression is $E(\lambda t.A,x,d)$. The occurrence of $y$ in a receipt for $m=y$ has disappeared. The two seeds give stock-distinct values and stock-distinct selectors. The second seed has its own authenticated constructor equation to $\star$. Its presence as a scrutinee still fails the literal outer constructor check.

## Two positive controls with additional premises

* [Supply $d_0:[A]U$](readout.rs#L275). The selectors using $d_0[x]$ and $d_0[y]$ check publicly and remain stock-distinct. Starting the constant-predicate transport with $d_0[y]$ returns $d_0[y]$. The readout was already supplied. With the dependent predicate $a\mapsto P(d_0[a])$ and a fresh premise at the source, the receipt lambda applied to that premise checks at the old type and fails at the target under stock typing. Adding a fresh operand at the full comparison type permits the target application.
* [Supply an operation](readout.rs#L354) taking $a:A$ to a transport witness for $E(\lambda t.A,a,\star)\to a$. Leave its body opaque. Its applications at $x,y$ with the same constant predicate and point seed give stock-distinct selector expressions, separated by both fresh predicate tests. This experiment uses the Functions grant. Substituting the actual receipt lambda abstracted over $a$ for that operation fails the typed substitution check at the universal type.

These are concrete judgments in the pinned implementation. Stock distinction of two open terms does not establish that their values differ in every interpretation of Unit. The probe supplies no general rule for cutting an authenticated conclusion into an arbitrary new public request.

## Reproduction

Run [readout.ps1](readout.ps1) from the project root in PowerShell.

~~~powershell
& .\verification\paper1_two_regimes\companion\readout.ps1 -Repository 'C:\DEV\old atomic folders\atomic-m1-integrated'
~~~

The launcher extracts core commit `2f7145be3ce89fa282378fb5fd59014fc309363a`, checks companion file hashes and uses Rust 1.88.0 with locked dependencies offline. [Separate processes](readout.rs#L7) issue and replay the [archive](generic.rs#L94). The driver checks that the reopened public worlds remain unchanged.

| Artifact | SHA-256 |
|---|---|
| `source.json` | `B4C1E45B6F14BF660475EB85D12C28334213B1FCDF417D9E34648AB329BF608B` |
| `readout.json` | `B79DE888703ABA100736CC9141E5CE8A31095D3F8744224EDBBD707F84B02B8F` |
