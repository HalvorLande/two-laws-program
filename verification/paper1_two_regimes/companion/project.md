# Does an extra observer recover the first input?

This [native probe](project.rs) continues the [function-valued elimination tests](fun-index.md). The pinned checker knows the registered Unit computation. It has no projection rule for the new encoding. The driver supplies hypotheses through ordinary contextual declarations and tests their consequences without changing the checker.

Take $P:[U]\mathcal U_0$, $v,w:A$ with $A=P(\star)$, and write

$$
k=\lambda a:A.\star,\quad F_i=E(\lambda t.A\to U,k,i),\quad
C_i(x,y)=E(\lambda t.A,x,F_i(y)).
$$

The [two declarations](project.rs#L111) are an indexed $R:[U,A]A$ and an unindexed $S:[A]A$. The enclosing index of $R(i,u)$ can be varied while $u$ stays fixed. Every reported comparison of values uses stock equality and [fresh predicate transfers in both directions](generic.rs#L415).

## What adding the declaration buys

The [opaque tests](project.rs#L153) use $\star$, the composite $r=E(\lambda t.U,\star,\star)$ and a free $z:U$.

- Calls $R(i,v)$ and $S(v)$ check with the four Unit grants. Reifying either operation as an object function gives the same backend judgment and needs Functions for the public spelling.
- Calls $R(i,C_i(v,w))$ and $S(C_i(v,w))$ check after granting Functions. For each index both remain stock-distinct from each of $v,w$. Both retain the distinction between the second letters $v,w$. The proposed projection equations and their corresponding transport claims are rejected. The requested equations with $C_i$ as input fall outside the registered Unit equation profile.
- Changing only the enclosing index from $\star$ to $z$ changes the indexed result, both at $v$ and at the fixed term $C_z(v,w)$. Unindexed calls have no enclosing index and give identical terms in this control.

The [typed substitution test](project.rs#L246) sends $R$ to $\lambda i:U.\lambda u:A.S(u)$. Closing $z$ to either $\star$ or $r$ before or after that assignment gives identical normalized maps and digests. The specialized calls check against the corresponding direct constructions.

The [implementation controls](project.rs#L290) replace each declaration by the identity on the payload, by constant $v$ or by constant $w$. At the bare point inputs $v,w$ the identity passes both tests. Each constant passes exactly one. With $C_i(x,y)$ as input, the eight trials per implementation use all ordered pairs of $v,w$ and both $i=\star,z$.

| Implementation for either declaration | Bare point law | Output stock-equal to first input | Output stock-equal to second input |
|---|---:|---:|---:|
| Identity on payload | 2/2 | 0/8 | 0/8 |
| Constant $v$ | 1/2 | 4/8 | 4/8 |
| Constant $w$ | 1/2 | 4/8 | 4/8 |

The point row of the encoded inputs is still opaque under stock conversion. This table tests three assignments per declaration. It cannot exclude every possible implementation.

## The two copies of a composite index

Let $Q:[A]\mathcal U_0$ be fresh. Fix $y=v$ or $w$ and put $T(a,b)=R(a,C_b(v,y))$. The [diagram](project.rs#L457) checks the four separate edges of

$$
\begin{aligned}
Q(T(r,r))&\longrightarrow Q(T(\star,r))\longrightarrow Q(T(\star,\star)),\\
Q(T(r,r))&\longrightarrow Q(T(r,\star))\longrightarrow Q(T(\star,\star)).
\end{aligned}
$$

Both routes end at the identical type expression. Two more edges for each $y$ use the registered computation for $F_\star$ and for the outer eliminator in that order.

$$
Q(T(\star,\star))
\longrightarrow Q\bigl(R(\star,E(\lambda t.A,v,\star))\bigr)
\longrightarrow Q(R(\star,v)).
$$

The middle type uses ordinary beta on $k(y)$. The [edge check](project.rs#L402) reconstructs a registered transport, then checks a typed assignment to its predicate and evidence slots. Stock conversion verifies that the instantiated source and destination **types** have the displayed forms. Only the registered head comparison for $F_\star$ requires Functions among the three registered equation forms. The predicate assignments use backend functions. All twelve edges have separate fresh evidence. In each case stock checking refuses the incoming evidence at the requested destination. No composition of these transports is certified here.

The two terms $T(\star,\star)$ for $y=v,w$ are stock-distinct. The two residual terms $R(\star,v)$ coincide. The remaining judgment $R(\star,v)=v$ fails in the checker. The names $v,w$ are stock-distinct. These controls exhibit why recovering a second letter at the closed index would clash with identifying all the stages while preserving distinct old names. The general confluence question for a new reduction belongs to the extended reference calculus.

## What if evidence is supplied?

For one source term $a$ and target $b$, [add](project.rs#L339) a premise $d:Q(a)$ and a contextual operation $h:[Q(a)]Q(b)$. The resulting $h(d)$ checks at $Q(b)$. The probe compares this with dropping $h$ by a typed map sending it to $\lambda d:Q(a).d$.

| Source $a$ | Target $b$ | Public support for the supplied call | Discharge by identity |
|---|---|---|---|
| $R(\star,v)$ | $v$ | Four grants | `Unknown(KernelCouldNotCertify)` |
| $R(z,C_z(v,w))$ | $v$ | Five grants | `Unknown(KernelCouldNotCertify)` |
| $R(z,C_z(v,w))$ | $w$ | Five grants | `Unknown(KernelCouldNotCertify)` |
| $v$ | $v$ | Four grants | Checked |

The extra premise is specific to the chosen $Q,a,b$. Reifying $h$ always needs Functions. The three `Unknown` results concern those particular maps. They provide no new law or proof of impossibility.

## Reproduction

Run [project.ps1](project.ps1) from the repository root in PowerShell.

~~~powershell
& .\verification\paper1_two_regimes\companion\project.ps1 -Repository 'C:\DEV\old atomic folders\atomic-m1-integrated'
~~~

The launcher extracts core commit `2f7145be3ce89fa282378fb5fd59014fc309363a`, checks companion file hashes and builds offline with Rust 1.88.0 and locked dependencies. [Separate invocations](project.rs#L6) issue and replay the [archived inputs](generic.rs#L94). The driver confirms the original public worlds remain unchanged. Two clean builds reproduced the following outputs.

| Artifact | SHA-256 |
|---|---|
| `source.json` | `B4C1E45B6F14BF660475EB85D12C28334213B1FCDF417D9E34648AB329BF608B` |
| `project.json` | `87DDB895F730A6168DD1698DB637F1A4A57FC9800F5B321CD376237B7696F0D6` |
