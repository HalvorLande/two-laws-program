# Does a choice of program survive a fresh call?

**The checker distinguishes two programs at a fresh argument.** Both compute to the same method at the constructor. The second takes two separately authenticated steps. An earlier caller can supply a choice in an extra parameter. The registered GF2 response has one candidate and no such parameter. The [source audit](branches-audit.md) traces the earlier obligations.

## Reproduce

Run [branches.ps1](branches.ps1) from the repository root in PowerShell. It builds a private copy of core commit `2f7145be3ce89fa282378fb5fd59014fc309363a` with Rust 1.88.0, offline and locked, and checks hashes of the additional experiment sources. A B3-only process saves `selection.json`. A second process reads those terms, reconstructs the registered slice, publishes and reopens the indicated CRP modules, and writes `branches.json`. The script pins both outputs. No companion code or saved history is modified.

~~~powershell
& .\verification\paper1_two_regimes\companion\branches.ps1 -Repository 'C:\DEV\old atomic folders\atomic-m1-integrated'
~~~

## 1. The constructor test

For $P:U\to\mathcal U_0$, $m:P(\star)$ and $z:U$, the [two calls](branches.rs#L206) are

$$
a(z)=E\,P\,m\,z,\qquad b(z)=E\,(\lambda u.P(z))\,a(z)\,z.
$$

[Registration](branches.rs#L27) checks the exhaustive GF2 carrier and quotient in the pinned one-nullary grammar. There is one candidate, one response and one class. The actual Use filler is $E\,P\,m$. Both displayed bodies already use this eliminator. Their abstractions typecheck after admission.

The [computation test](branches.rs#L240) runs twice. UPA can take $P$ literally. CRP's contextual compiler inserts $\lambda u.P(u)$ in the inner call. The [neutral comparison](consumer.md) explains why these variants are kept separate.

| Claim | Stock kernel | Exact authenticated UPA instance and transport | Public CRP with wrapped inner motive |
|---|---|---|---|
| $a(\star)=m$ | fails | passes | passes |
| $b(\star)=a(\star)$ | fails | passes | passes |
| $b(\star)=m$ requested directly | fails | refused | refused |

The stock signature gives $E$ no body. The two accepted receipts have matching intermediate terms and convertible types. The driver checks the intermediate predicate applications in their normalized contexts. This justifies adjoining the two steps externally. The checker issued no single transitive certificate. At fresh $z$ both expressions check at $P(z)$ and their stock equality fails.

## 2. How early can the choice be supplied?

The [first process](branches.rs#L151) checks two closed polymorphic projections of type $\prod_{A:\mathcal U_0} A\to A\to A$ at B3, before loading the eliminator authority. It also checks constant point and identity as unary Unit controls. These are supplied terms in the stock kernel, which already has Pi and lambda. The [three-grant control](branches.rs#L640) checks their open bodies in CRP.

The [second process](branches.rs#L552) lifts each saved choice across the same $P,m,z$. With Universe, Unit formation, introduction and elimination public, it checks two templates.

* $C(P(z),a(z),b(z))$ chooses the two wrapped bodies by ordinary beta. The [whole-section control](branches.rs#L849) uses the same projections at the backend Pi type and compares the selected section with both candidates.
* $E\,(\lambda u.P(z))\,a(z)\,K(z)$ gives $b(\star)$ at the point under **both** unary assignments. At fresh $z$, identity gives $b(z)$ and constant point gives a redex with authenticated result $a(z)$. A free $K$ alone fails $K(\star)=\star$.

For each template the [dependent observer](branches.rs#L517) supplies $D:P(z)\to\mathcal U_0$ and $d:D(\mathrm{reply})$. Lifting both bindings with the choice succeeds. Fixing $d$ and asking for the opposite target fails in either direction. This test is supplied by the driver.

## 3. The earlier Functions client and the public boundary

The [actual function beta](branches.rs#L367) checks under Universe and Functions alone. In that world one may abstract over a type $A$, point $c$ and operator $H$ of the eliminator type. Both analogues of $a,b$ pass function beta and transport. Neither has a constructor equation for arbitrary $H$. The function beta equations also pass directly at the stock B3 boundary. The public simulation uses a restricted grant set after the authority is loaded.

Substituting $A,c,H\mapsto U,\star,E$ and either body for the contextual function gives the same checked maps as direct specialization. The stock kernel verifies each specialized function beta. **Fresh CRP execution refuses both** even with Functions and Unit elimination public. In `experiments/pen-contextual-rules/src/main.rs` lines 187–203 and 233–249, any equation using Unit elimination enters the Unit profile. An outer function application fails that shape check.

* The [extra driver policy](branches.rs#L670) reruns the old certificate, guards the target's public support, requires the literal typed image, and checks the stock judgment and its lifted transport. It accepts both branches and rejects a crossed right side, a missing Unit elimination grant and a stale certificate. The original CRP dispatcher has no such replay route.
* An [opaque contextual body](branches.rs#L726) $K:[u:U]P(u)$ allows function beta and transport in existing CRP even before Unit elimination is public. Later typed assignments give both literal targets. The earlier receipt leaves $K$ open.
* A [four-grant Unit call](branches.rs#L781) uses motive $u\mapsto P(J(z,u))$ and method $D(z):P(J(z,\star))$. Choosing $J$ as second projection and $D$ constantly $m$ produces $a(z)$. Choosing first projection and $D(u)=a(u)$ produces $b(z)$. The checked images of the registered dependent use match independent public **typing** in each case. The computation still names the supplied method.

These controls separate the ability to express an early choice from an obligation to preserve a particular choice at the registered port.

## 4. Does the order of the two calls matter?

The [order test](branches.rs#L883) compares two programs in the same $P,m,z$. In $b$ the call using the constant motive comes last. In $c$ it comes first.

$$
\begin{aligned}
 b(z)&=E\,(\lambda u.P(z))\,(E\,P\,m\,z)\,z,\\
 c(z)&=E\,P\,(E\,(\lambda u.P(\star))\,m\,z)\,z.
\end{aligned}
$$

Each occurrence of the dependent motive $P$ is also tested with $\lambda u.P(u)$ in its place. The comparison uses the same convention on both sides. The driver supplies a reply slot $r:P(z)$, a predicate $D:P(z)\to\mathcal U_0$ and evidence $d:D(r)$. It checks the maps assigning each reply and lifting both binders.

| Family | Stock results at fresh $z$ | Reusing fixed $d$ for the opposite reply |
|---|---|---|
| Opaque $P$ | Both have type $P(z)$. Equality fails. | Fails both ways |
| Constant Unit, $m:U$ still free | Same normal form | Passes both ways |
| Constant arbitrary $A:\mathcal U_0$, $m:A$ still free | Same normal form | Passes both ways |

For opaque $P$ the stock kernel also distinguishes the two sections. At $\star$ it distinguishes their starting and intermediate terms. Each UPA chain has two checked steps with matching predicate interfaces, ending at $m$. CRP accepts both steps and transports of the wrapped $c$ chain, as it does for wrapped $b$. UPA and CRP both refuse a single direct step from $c(\star)$ to $m$.

For each constant family both answers reduce by ordinary beta alone to $E\,(\lambda u.A)\,(E\,(\lambda u.A)\,m\,z)\,z$, taking $A=U$ for Unit. Their images before normalization differ. The [constructor replay](branches.rs#L1054) checks exactly what survives.

* Applying the constant substitution directly to the old conclusion leaves redexes in the motives. This literal claim fails UPA's instance check for all four wrapped steps. Among the bare steps only the inner $b$ claim passes directly.
* Composing the checked maps normalizes their images before instantiation. The two orders now give identical conclusions and substitution digests at each stage. Reissuing with the original substituted inputs preserves the difference solely in the receipt's `images` field. Reissuing with the normalized inputs gives identical full receipts.

Thus a constant family can hide call order from a dependent observer of the resulting term. A client retaining the original supplied syntax has more information. The registered GF2 port supplies no requirement to retain these two alternatives.
