# Does retaining every input preserve public shape?

[Previous native tests](reflect.md) · [Driver](coverage.rs) · [Launcher](coverage.ps1) · [Coverage theorems](../../../proofs/agda/Wall1/Coverage.md) · [Reconstruction theorem](../../../proofs/agda/Wall1/Reflection.md)

**The answer depends on where the operation occurs.** A binary call can retain a hidden argument through permutation and duplication. A partially applied family can acquire public shape under a replacement that uses both arguments exactly once. The latter effect occurs even for the unary family of the archived Unit call.

## How the comparisons work

The [replay](coverage.rs#L5) reopens the original UPA-1 authority for Unit, the CRP-1 context with four grants and the extension with Functions. The four grants are Universe and the three Unit rules. CRP compiles a contextual slot by applying it to its entire parameter list. It wraps the motive of the Unit eliminator $E$ in a lambda over Unit. The backend can also accept a function variable or a partial application in that position.

We check three observations separately.

* The [shape test](coverage.rs#L43) reads the normalized kernel term against the arities in the declaration list. It consumes one place per complete argument and admits a lambda only as the explicit motive of $E$. This driver calculation reads syntax. The [public execution test](coverage.rs#L251) separately submits the actual expression to CRP.
* The [observer](generic.rs#L415) checks both endpoints at the same type and asks the kernel for stock equality. It then introduces a fresh dependent predicate and tries to transfer evidence both ways. Stock conversion leaves $E$ opaque.
* The [typed maps](generic.rs#L20) allow comparison of normalized images, source and target contexts, and digests. A match of digests alone is insufficient for the equality checks here.

## The archived call and a two-parameter family

[These experiments](coverage.rs#L109) start with the recorded UPA call $E(P,b,z)$ and the CRP call $E(\lambda u.P(u),b,z)$ with $b:P(\star)$ and $z:U$. The first experiment uses exactly these terms. The second first assigns $P:=H(t)$ for $H:[x:U,y:U]\mathcal U_0$ and $t:U$. The method now has type $H(t,\star)$. The direct motive $H(t)$ has one argument remaining.

| Direct motive | Compiled motive | Replacement of the earlier slot |
|---|---|---|
| $P$ | $\lambda u.P(u)$ | $P\mapsto\lambda x.P(x)$ |
| $H(t)$ | $\lambda u.H(t,u)$ | $H\mapsto\lambda x.\lambda y.H(x,y)$ |

The names on the right refer to slots in the target context. Each replacement is one simultaneous substitution. We lift it through the remaining declarations, including the dependent method, before comparing the open calls.

* Before the replacement, both calls check at the backend. Only the wrapped call passes the shape test. The calls fail stock equality and both evidence transfers. Submitting a short contextual call to CRP fails with `wrong contextual metavariable arity`.
* After the replacement, the direct and wrapped calls normalize to the identical compiled expression, which executes publicly with four grants. Equality and both evidence transfers succeed.

At the point the original direct and wrapped constructor instances issue different authenticated transport records. [Composing the typed maps](coverage.rs#L179) first recovers the exact wrapped map on both routes. Reissuing the instance yields the complete original CRP transport record. The authority for that equation comes from the registered Unit computation.

The change occurs because applying the replacement to the already supplied arguments leaves precisely the lambda required at the motive. No formal input has disappeared. A family $H$ in this test returns a type and its partial application is used as a motive. The selector below returns a value of $P(\star)$ and is fully applied at each occurrence.

## Complete binary calls

The [selector experiment](coverage.rs#L276) uses independent $v,w:P(\star)$ and independent operations $D,S:[P(\star),P(\star)]P(\star)$. It assigns a body for $K:[z:U,b:P(z)]P(\star)$ before $z,b$ are supplied. Put

$$
 h(z)=E(\lambda t.P(t)\to P(\star),\mathrm{id}_{P(\star)},z),\qquad
 A=S(v,w),\qquad B=S(v,S(h(z)b,w)).
$$

With $S$ free, $A$ executes with four grants. The displayed $B$ requires Functions and its normalized term fails the shape test. For each row replace both occurrences of $S$ by $\lambda x.\lambda y.T(x,y)$. Keep $D$ free.

| $T(x,y)$ | $B$ has public shape and executes with four grants | $A$ and $B$ have equal composed maps, equal answers and both evidence transfers |
|---|---|---|
| $D(x,y)$ | No | No |
| $D(y,x)$ | No | No |
| $D(y,D(x,y))$ | No | No |
| $x$ | Yes | Yes |
| $y$ | Yes | Yes |
| $v$ | Yes | Yes |

For each negative row the displayed image of $B$ executes with Functions. The projection $x$ drops the outer right branch. The projection $y$ drops the inner left branch. For every row, composing before lifting over $z,b$ gives exactly the same map as lifting first and composing afterwards.

### Equality can still collapse

In each row compare $A$ with a third, public body $C=T(v,w)$ using $D$ directly where required. Before the assignment the kernel separates $A$ and $C$, including both evidence transfers. Afterward even their complete composed maps [agree](coverage.rs#L338). In the first row alone, two different public heads $S$ and $D$ become the same on complete calls. Both arguments survive. This illustrates why a theorem about existence of a public presentation would leave the identity of the source unresolved.

## Reproduce

From the project root in PowerShell run

~~~powershell
& .\verification\paper1_two_regimes\companion\coverage.ps1 -Repository 'C:\DEV\old atomic folders\atomic-m1-integrated'
~~~

The launcher extracts core commit `2f7145be3ce89fa282378fb5fd59014fc309363a`, checks the companion source hashes and builds offline with Rust 1.88.0 and the locked dependencies. Separate processes issue and reconstruct the [archive](generic.rs#L94). The replay checks that the three public worlds remain unchanged. The results cover these concrete judgments and assignments.

| Artifact | SHA-256 |
|---|---|
| `source.json` | `B4C1E45B6F14BF660475EB85D12C28334213B1FCDF417D9E34648AB329BF608B` |
| `coverage.json` | `A13F727D36711A2AEC7C1248231E621244B7F1FB8E41AF7EEBEC22C6FC49595C` |
