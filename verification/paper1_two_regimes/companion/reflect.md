# Which observations recover an assignment to a contextual premise?

[Previous native return test](point-return.md) · [Source](reflect.rs) · [Pinned replay](reflect.ps1)

**Fresh arguments distinguish two implementations that agree after either structural projection of an earlier selector.** In the other direction, the kernel can distinguish two functions whose applications to fresh arguments agree. The tests below separate equality of stored functions, equality of complete calls and equality only at the delivered inputs.

Use the original predicate $P:[z:U]\mathcal U_0$ and the supplied premise $K:[z:U,b:P(z)]P(\star)$. Make the assignment to $K$ before introducing $z,b$. Then [lift the checked assignment](reflect.rs#L75) first over $z:U$ and then over $b:P(z)$. CRP-1 with four grants has Universe and the three Unit rules. A fifth grant adds Functions. The separate backend substitution checker takes a kernel and a signature. It does not receive the CRP grant set.

## One exposed application can have two stored forms

[The first test](reflect.rs#L88) holds $P,K$ fixed and compares the neutral $K$ with $\lambda z.\lambda b.K[z,b]$. Their prefix assignments have different digests. At each arity the [observer](generic.rs#L415) checks both terms at the expected type and then asks for their stock equality. It also supplies a fresh predicate on that type and tries to use the evidence at one term for the other, in both directions.

| Terms compared | Stock equality | Both evidence transfers |
|---|---|---|
| The two functions | TypeMismatch | Rejected |
| After the first argument $z$ | TypeMismatch | Rejected |
| After both fresh arguments $z,b$ | Accepted | Accepted |

The partial application is a backend observation. CRP-1 refuses a contextual call with only $z$ for wrong arity. The complete call $K[z,b]$ checks publicly. The application of the expanded function gives the same normalized judgment.

### Replaying a dependent receipt

The [four-grant constructor check](reflect.rs#L136) issues the equation

$$
E(\lambda t.P(\star), K[z,b],\star)=K[z,b]
$$

and its transport receipt. Applying the expansion assignment to the raw equation inserts beta redexes at the method. Submitting the resulting equation with those substituted images fails the literal UPA-1 instance check. Composing the typed substitutions first normalizes the images. That route restores the original assignment digest, exact equation and full transport proof.

The [lift through the receipt](reflect.rs#L167) uses the predicate and evidence declarations from that proof. The predicate domain on the wire contains $(\lambda t.P(\star))(\star)$. The checked lift normalizes this entry. Its source and target contexts both agree with the independently checked normalization of the wire telescope. Each endpoint type is stock-equal to its own substituted image. The evidence checks at the source on both routes. At the target both ordinary stock typing requests fail. Transport still requires the original authority.

## A public answer at one endpoint

Write $h(z)=E(\lambda t.P(t)\to P(\star), \mathrm{id}_{P(\star)},z)$. [The second test](reflect.rs#L206) discharges $K$ over $P$ alone by $\lambda z.h(z)$. The direct application $h(z)b$ checks with five grants. Four grants refuse this presentation for missing Functions. The payload $b$ at $P(\star)$ fails at free $z$ and checks after restricting the entire context to $z=\star$.

There is a limit to what this restriction shows. Both $b$ and $h(\star)b$ have the required type there, but stock equality between them fails. The equation $h(\star)=\mathrm{id}$ and its transport check via the authenticated constructor rule with five grants. The stock normalizer treats the Unit head as opaque.

## Two exact delivered assignments can hide different programs

[The third test](reflect.rs#L253) uses an earlier prefix $P,v,w,S$, with independent $v,w:P(\star)$ and $S:[P(\star),P(\star)]P(\star)$. Compare bodies for $K$,

$$
 A(z,b)=S(v,w),\qquad B(z,b)=S(v,S(h(z)b,w)).
$$

The complete public call with body $A$ checks with four grants. The displayed body $B$ requires Functions. At a fresh $S$ both have type $P(\star)$, yet the stock equality test and both evidence transfers fail. Each test below replaces **both** occurrences of $S$ by the same projection.

| Assignment for $S$ | Common normalized image of $K$ | Public result with $z,b$ still free |
|---|---|---|
| First projection | $\lambda z.\lambda b.v$ | $v$ |
| Second projection | $\lambda z.\lambda b.w$ | $w$ |

For each row the complete composed assignments agree, including the normalized images, contexts and digests, before any later arguments arrive. Composition after lifting through $z,b$ agrees with lifting after composition. Applying the projected assignment to the two open answers independently gives the same public result. These two delivered substitutions therefore cannot determine the fresh answer. They are a specified panel. No claim is made about all possible assignments to $S$.

The native comparisons concern concrete judgments. Denial of one presentation by the grant checker alone does not exclude a different public expression with the same normalized term.

## Reproduce

Run [reflect.ps1](reflect.ps1) from the repository root in PowerShell.

~~~powershell
& .\verification\paper1_two_regimes\companion\reflect.ps1 -Repository 'C:\DEV\old atomic folders\atomic-m1-integrated'
~~~

The launcher extracts core commit `2f7145be3ce89fa282378fb5fd59014fc309363a`, checks the companion source hashes and uses Rust 1.88.0 offline with the locked dependencies. [Two processes](reflect.rs#L5) reconstruct and verify the [archived authority](generic.rs#L94). The replay checks that all three reopened public worlds remain unchanged.

| Artifact | SHA-256 |
|---|---|
| `source.json` | `B4C1E45B6F14BF660475EB85D12C28334213B1FCDF417D9E34648AB329BF608B` |
| `reflect.json` | `C1F25FF7A4C374DAA971EC120D941E0304BDC446DC785F3A7D2728ABCFEA5A53` |
