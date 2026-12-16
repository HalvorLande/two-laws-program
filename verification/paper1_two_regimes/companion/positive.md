# Which value does the registered computation fix?

**The constructor result is fixed.** At constant Unit and method $m=w$, replacing the section with the well-typed constant point makes the registered equation fail. The same call tells the section what $m$ is. At a neutral argument, two sections that agree at the constructor can give different results.

[Run the probe](positive.ps1) from the repository root in PowerShell. It builds offline under `_build/paper1` from core commit `2f7145be3ce89fa282378fb5fd59014fc309363a` with the extra CRP-1 and UPA-1 sources pinned by SHA-256. It compares both JSON records against the expected hashes. The companion checkout is read only.

~~~powershell
& .\verification\paper1_two_regimes\companion\positive.ps1 -Repository 'C:\DEV\old atomic folders\atomic-m1-integrated'
~~~

## Before the implementation

The [first process](positive.rs#L151) loads B3 without creating an eliminator authority. It obtains [the active inventory](positive.rs#L48) from the verified bootstrap. One Use port in $\Gamma=(P:U\to\mathcal U_0,m:P(\star))$ requests $r:\prod_{x:U}P(x)$. The single Compute premise names that same port with the identity map. Its equation code and two typing judgments in $\Gamma,r$ give

$$ r(\star)=m : P(\star). $$

The section occurs only on the left. The method occurs on the right and is already an argument of Use. The probe checks the port keys, telescope, both registered judgments and the rendered terms. It then specializes the three entries $(P,m,r)$ by typed simultaneous substitution into $w,z:U$, with $P$ constantly $U$. [Each test](positive.rs#L128) checks both sides individually before comparing them. The last column is an extra question by the driver.

| Method | Section | Stock equality at $\star$ with $m$ | Stock equality at $z$ with $m$ |
|---|---|---|---|
| $w$ | constant $w$ | yes | yes |
| $w$ | constant $\star$ | no | no |
| $w$ | identity | no | no |
| $\star$ | constant $\star$ | yes | yes |
| $\star$ | identity | yes | no |

The two constant recipes coincide for $m=\star$. All failed comparisons return `TypeMismatch`. The generic section $\lambda x.m$ also fails typing for arbitrary dependent $P$. The table therefore tests local specializations. GF2 admission of a generic filler is a separate check.

## After the implementation

The [second process](positive.rs#L342) reconstructs B3 and requires its source record to match the first. It reads the [actual generated substitution](positive.rs#L187) from the verified GF2 clause. Its filler is the fresh head applied to both $P$ and $m$. Substituting this section into the original equation produces exactly the admitted beta judgment. Now the method occurs on **both** sides.

Write $R(m,x)$ for this eliminator at constant Unit. The [three cases](positive.rs#L205) use $m=w,\star,H(w)$ with $H(w)=R(\star,w)$ from the earlier [two-selector example](observe.rs#L339). Checking this last expression at B3 returns `UnknownGlobal`. It becomes available in the extended signature. Supplying it as the method is a later choice by this probe.

* For every method, $R(m,\star)=m$ passes exact UPA-1 instantiation and predicate transport. Reopening the four public CRP-1 grants and executing the corresponding request returns the same instance and transport. The stock checker alone gives `TypeMismatch` because the fresh head is opaque.
* The [public comparison](positive.rs#L298) with only the base changed to $\star$ fails for both $w$ and $H(w)$. Replacing the method throughout gives the valid $R(\star,\star)=\star$. The former is a caller's fixed claim. The latter is a different instance.
* Both $R(m,z)$ and $m$ pass public typing at Unit. Stock equality fails, UPA-1 rejects changing the constructor argument to $z$, and CRP-1 reports `Unit beta scrutinee is not the constructor`. The constant section passes the specialized constructor comparison by ordinary function beta and returns $m$ at $z$. Its explicit lambda requires a further public Functions grant. These comparisons give no second GF2 admission.

## Who can see the method?

The [checked map](positive.rs#L219) sends the Use parameters to $(\lambda x.U,m)$. Reading the method variable through that map returns $m$ exactly. The same map factors through a fixed first stage with method $w$ followed by $w\mapsto m,\ z\mapsto z$. The checked composite has the direct map's images and digest, and sends the single recipe $\lambda x.w$ to $\lambda x.m$. The UPA instance also records the images. Omitting the method image returns `Unknown(MalformedInput)`, an incomplete map.

Thus the strict constructor comparison is real, while the independent input needed to meet it remains available. Applying the [positive replay lower bound](../../../proofs/agda/Wall1/PositiveReplay.agda#L75) would require a contract withholding that input from the receiver through delivery. The [source audit](positive-audit.md) discusses the scope of the registered rule.
