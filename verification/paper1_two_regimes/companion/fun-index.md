# A function result at three Unit indices

This [native probe](fun-index.rs) continues the [constant predicate experiment](readout.md). Keep the open declarations $P:[U]\mathcal U_0$ and $x,y:A$, where $U$ denotes Unit and $A=P(\star)$. Set

$$
k=\lambda a:A.\star,\quad F_i=E(\lambda t.A\to U,k,i),\quad
d_i(y)=F_i(y),\quad C_i(x,y)=E(\lambda t.A,x,d_i(y)).
$$

The three choices of $i$ are $\star$, $r=E(\lambda t.U,\star,\star)$ and a fresh $z:U$. The last choice adds one declaration. Every comparison reported as a stock distinction includes the ordinary equality check and the [two fresh predicate tests](generic.rs#L415), one in each direction. Both individual terms check.

## Which occurrences survive stock checking?

[Each of the three terms](fun-index.rs#L168) $F_i,d_i(y),C_i(x,y)$ needs the Functions grant as written. The four original grants reject all nine requests. The fifth grant checks all nine, with the same normal forms as the stock kernel. Each retains the function type in the motive. Changing $y$ from $y$ to $x$ changes the normalized readout and selector. Changing the first argument from $x$ to $y$ changes the selector. The selector differs from $x$ and the readout differs from $\star$ even at the constructor index.

| Index | Registered head comparison $F_i\to k$ | Stock equality $d_i(y)=\star$ | Stock sensitivity of $C_i$ |
|---|---|---|---|
| $\star$ | Accepted with Functions | Fails | Both inputs |
| $r$ | Scrutinee is a composite | Fails | Both inputs |
| Free $z$ | Scrutinee is a variable | Fails | Both inputs |

A direct contextual equation for $d_i(y)$ is outside the registered profile because its head is application. For $C_i$ the outer scrutinee is never literally the constructor. Replacing the function head with $k$ gives $k(y)$, which the stock kernel reduces to $\star$. Its reduced expression checks under the original four grants. This separate calculation supplies no rule for changing a head under application.

## How far does the authenticated comparison go?

The [three-step experiment](fun-index.rs#L416) fixes an additional $Q:[A]\mathcal U_0$. At each link the driver obtains the registered contextual equation and transport, recovers the UPA-1 evidence context, and checks an assignment to its predicate and evidence slots. Stock equality identifies the resulting **types** with the two displayed types of that row.

| Registered step | Predicate at the step | Evidence source | Requested target |
|---|---|---|---|
| $r\to\star$ | $i\mapsto Q(C_i(x,y))$ | $Q(C_r(x,y))$ | $Q(C_\star(x,y))$ |
| $F_\star\to k$ | $f\mapsto Q(E(\lambda t.A,x,f(y)))$ | $Q(C_\star(x,y))$ | $Q(E(\lambda t.A,x,\star))$ |
| $E(\lambda t.A,x,\star)\to x$ | $a\mapsto Q(a)$ | $Q(E(\lambda t.A,x,\star))$ | $Q(x)$ |

The first and third **registered** equations work with the original four grants. The middle equation needs Functions. The driver uses backend functions to write the predicate assignments. Each row uses a fresh premise at that row's source. The ordinary check at the requested target fails. UPA-1 and CRP-1 also refuse the specialized conclusion as a replacement for their exact transport goal. Trying the first row's evidence directly at either later link gives `Unknown(KernelCouldNotCertify)` from the typed substitution checker. This tests specific maps and supplies no native proof of the composite.

## The arity of a contextual selector

Start with $S:[A,A]A$ after $P,x,y$. The typed backend [assignment](fun-index.rs#L234) sends $S$ to $\lambda a:A.\lambda b:A.C_i(a,b)$. [Specializing](fun-index.rs#L517) $z$ in the assignment for the free index yields the same normalized maps and digests as assigning the corresponding bodies directly.

The [arity controls](fun-index.rs#L248) compare the bare $S$ with $\lambda a.\lambda b.S(a,b)$ and the partial $S\,x$ with $\lambda b.S(x,b)$. The same pairs are tested inside calls with a new free $j:U$. For instance, the partial case compares

$$
E(\lambda t.A\to A,S\,x,j)(y)
\qquad\text{and}\qquad
E(\lambda t.A\to A,\lambda b:A.S(x,b),j)(y).
$$

With the contextual declaration unchanged, the left-hand presentation fails the arity check even with Functions. Reifying the declaration as $S:[]\,A\to A\to A$ preserves the compiled context and makes the short use available with Functions. The expansion already works with the contextual declaration. The [shape check](fun-index.rs#L83) finds one occurrence short of its declared arity in the original normal form, and none under the reified declaration.

The two forms differ under stock checking before the assignment. For each of the three indices, both arities and both placements, they agree after assignment. In all twelve cases a separately written expression checks publicly with Functions and compiles to that result. Retaining both payloads thus coexists with losing the distinction between a function and its expansion.

## A separate test for an unavailable type former

Once Functions is granted, the old hidden leaf from the [selector experiment](coverage.md) uses available rules. The [new control](fun-index.rs#L353) uses the further Sums grant and an independent free $j:U$. Define

$$
H=\mathrm{fst}\bigl(E(\lambda t.\Sigma a:A.A,(x,y),j)\bigr),
\qquad W(b)=S(x,S(b,y)).
$$

Before and after each of the three assignments, $W(x)$ checks with five grants. $W(H)$ needs Sums and its stock normal form retains sum syntax. Publishing the sixth grant checks both expressions. The stock kernel distinguishes the two assigned results. Replacing $S$ by the first projection instead sends both to $x$. This control concerns these terms and these grants. It gives no completeness theorem for the shape parser.

## Reproduction

Run [fun-index.ps1](fun-index.ps1) from the project root with the pinned companion checkout.

~~~powershell
& .\verification\paper1_two_regimes\companion\fun-index.ps1 -Repository 'C:\DEV\old atomic folders\atomic-m1-integrated'
~~~

The launcher checks the companion file hashes, extracts core commit `2f7145be3ce89fa282378fb5fd59014fc309363a` and builds offline using Rust 1.88.0 and locked dependencies. [Separate processes](fun-index.rs#L6) issue and replay the [archived inputs](generic.rs#L94). The driver compares each reopened public state with its original wire representation.

| Artifact | SHA-256 |
|---|---|
| `source.json` | `B4C1E45B6F14BF660475EB85D12C28334213B1FCDF417D9E34648AB329BF608B` |
| `fun-index.json` | `252CD8AEFDB0DD6D6C01EA49978040F31CDE77E14E1ACA61D470B0C572D6CC91` |
