# Can a free input be returned to the point?

**The distinction is visible in the native checker.** CRP-1 accepts an application of a supplied contextual premise even before Unit elimination is published. The backend can fill that premise using a function-valued motive. Exposing this implementation at the public gate requires the Functions grant.

Work over $P:[z:U]\mathcal U_0$, $x:U$ and $m:P(x)$. There is no supplied element of $P(\star)$ or comparison of $x$ with $\star$. Put

$$
h(z)=E\,(\lambda t.P(t)\to P(\star))\,(\lambda b:P(\star).b)\,z.
$$

## Public queries

The four grants are Universe, Unit formation, introduction and elimination. The five-grant world adds Functions. The three-grant control stops just before Unit elimination.

| Query | CRP-1 result |
|---|---|
| $m:P(x)$ | Accepted with four grants |
| $m:P(\star)$ and $x=\star:U$ at free $x$ | Each fails with `TypeMismatch` under four grants |
| Restrict $x$ to $\star$ and $m$ to fresh $v:P(\star)$ | The image $v:P(\star)$ checks with four grants |
| Add $K:[z:U,b:P(z)]P(\star)$ before $x,m$, then request $K[x,m]:P(\star)$ | Identical certificates with three and four grants |
| Give $K$ just its first argument | Wrong contextual arity under four grants |
| Present $K$ as an object function and apply it twice | Four grants refuse, five accept |
| Supply $\lambda z.h(z)$ over $P$ alone | Four grants refuse, five accept |
| Request $h(x)(m):P(\star)$ over the original context | Four grants refuse, five accept |

Each grant refusal names exactly `Functions`. The [reified call](point-return.rs#L83) compiles to the same backend judgment as the contextual call, including the telescope. The [restriction to the constructor](point-return.rs#L68) substitutes into a proposed judgment that fails at free $x$. Success of the image supplies no proof of the original proposal.

## Which substitutions are available?

The [driver](point-return.rs#L98) asks for a [typed backend assignment](generic.rs#L21) from the declarations $(P,K)$ into the context $(P)$, preserving $P$ and assigning $K$ the compiled $\lambda z.h(z)$. The backend checks the assignment before the choice of $x$ or $m$. Two [lifts](generic.rs#L75) extend it over $x:U$ and $m:P(x)$. The source and target telescopes of the lifted assignment must equal the compiled contexts of the supplied and direct calls respectively. UPA-1 checks the [image](generic.rs#L49) of the supplied call, and its normal judgment equals that of the direct call $h(x)(m)$.

For the [projection control](point-return.rs#L123) try $\lambda z.\lambda b:P(z).b$ at the same return type. The assignment checker reports `Unknown(KernelCouldNotCertify)`. A separate stock check of the proposed image at that type gives `TypeMismatch`.

The backend assignment checker takes a kernel and signature. It receives no CRP grant set. Admitting all such assignments after checking only the source schema would already permit this implementation. A separation theorem for the public fragment must specify which images its substitutions allow. These tests cover particular native requests and do not establish general correspondence with a formal calculus.

## Reproduce

Run [point-return.ps1](point-return.ps1) from the repository root.

~~~powershell
& .\verification\paper1_two_regimes\companion\point-return.ps1 -Repository 'C:\DEV\old atomic folders\atomic-m1-integrated'
~~~

The launcher extracts commit `2f7145be3ce89fa282378fb5fd59014fc309363a`, checks the pinned archive and experiment sources and builds with Rust 1.88.0 offline and locked. The [first process](point-return.rs#L5) reconstructs the [archived request](generic.rs#L94). The second checks reconstruction, reopens the public states and verifies that queries leave the states unchanged. Both artifacts are checked against SHA-256.

| Artifact | SHA-256 |
|---|---|
| `source.json` | `B4C1E45B6F14BF660475EB85D12C28334213B1FCDF417D9E34648AB329BF608B` |
| `point-return.json` | `133C70C6352C2E9C03501BF85A75796B1771499EA3CDDF4221DEDC98D97FDE28` |
