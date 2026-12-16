# What does a neutral Unit client need?

A generic open body answers the tested calls at two independent arguments. A single local answer fails at the second argument. The registered Use port asks for a section, and GF2 additionally binds the exact term filling that port. The two downstream audits agree on the result **type**. Their generic result **terms** differ under stock conversion.

## Reproduce

Run [consumer.ps1](consumer.ps1) from the repository root. It builds an offline private copy of core commit `2f7145be3ce89fa282378fb5fd59014fc309363a` with pinned experiment sources and Rust 1.88.0. The first two processes run the original UPA-1 and CRP-1 entry points. A third [reads their actual outputs](consumer.rs#L175), reruns GF2, and checks the comparisons. The script checks SHA-256 for `upatest/result.json`, `contextual/result.json` and `consumer.json` in the printed build directory.

~~~powershell
& .\verification\paper1_two_regimes\companion\consumer.ps1 -Repository 'C:\DEV\old atomic folders\atomic-m1-integrated'
~~~

## From the registration to the neutral goal

The [source audit](consumer-audit.md) examines the earlier search, continuation and wider client inventory.

Let $U$ be Unit, $\Gamma=(P:U\to\mathcal U_0,m:P(\star))$, and $E$ the generated, bodyless eliminator.

1. [The connected response](consumer.rs#L29) fills Use with $E\,P\,m:\prod_{u:U}P(u)$. The search considers two structural goals, including $P(x)$ in $\Gamma,x:U$. But the selected proof has just five nodes, all in $\Gamma$, for $E,m,P,E\,P,E\,P\,m$. Compute consumes this exact Use key at the constructor. See `crates/pen-gf2/src/operational.rs` lines 890–917 and 2333–2378. The [constructor comparison](positive.md) fixes the answer at $\star$.
2. The first explicit neutral application verified here comes from `experiments/pen-unit-audit/src/main.rs` lines 139–144, 187–199 and 238. [Weakening the registered section and applying it to $x$](consumer.rs#L212) gives exactly the saved judgment $\Gamma,x:U\vdash E\,P\,m\,x:P(x)$. At B3 this expression gives `UnknownGlobal`. The stock extended signature types it. UPA's own world requires the published package and rechecks it after reopening.
3. CRP-1 includes `unit_dependent_use` in the Unit elimination module (`experiments/pen-contextual-rules/src/main.rs` lines 81–102 and 296–330). It is checked during module certification. This is an actual requirement of that experimental publication. The GF2 discharge above has no further neutral application node.

## Same two calls, different inputs

The [three-way controls](consumer.rs#L375) use one target $\Gamma,x:U,d:P(x),y:U$. Two checked maps take the generic argument to $x$ and $y$ and restrict to exactly the same map on $\Gamma$.

| Supplied resource | At $x$ | At $y$ |
|---|---|---|
| Local $d:P(x)$ | Checks | `TypeMismatch` at $P(y)$ |
| Open expression in $\Gamma,u:U$ | Substitute $u\mapsto x$ | Substitute $u\mapsto y$ |
| Actual registered section in $\Gamma$ | Weaken and apply to $x$ | Weaken and apply to $y$ |

For the UPA expression read from disk, direct substitution gives the **literal** section application both times. The open invocation takes a term with a free variable, with no separate section input. Its syntax still contains the function-valued head and its partial application. The [public CRP call](consumer.rs#L424) also checks at both arguments under four grants. Its reported backend operations include Pi formation, lambda introduction and application. The original method $m$ alone checks at $P(\star)$ and fails at $P(x)$.

A separate [supplied contextual premise](consumer.rs#L452) $K:[u:U]P(u)$ permits $K(x)$. The public arity check rejects bare $K$. Its compiled binder has literally the registered Pi type. The application with $K$ assumed checks even at B3, but $K(\star)=m$ fails for arbitrary $K$. Substituting the actual filler gives the exact UPA client and constructor equation. Reifying $K$ as an object function, or [abstracting the CRP body](consumer.rs#L485) explicitly, requires the fifth Functions grant. Reification of $K$ then yields the same backend judgment as the contextual premise. These are driver controls. They install no new filler.

## The exact claim matters

CRP's compiler wraps the motive as $P'=\lambda u.P(u)$ (`experiments/pen-contextual-rules/src/syntax.rs` lines 203–212 and 240–248). The [native comparison](consumer.rs#L239) gives `TypeMismatch` for $P=P'$ and for $E\,P\,m\,x=E\,P'\,m\,x$ at the common type $P(x)$. A checked map sending $P$ to $P'$ and retaining $m$ commutes with weakening. Its lift carries the UPA judgment to the normalized CRP judgment.

* The [held evidence control](consumer.rs#L268) fixes $B:P(x)\to\mathcal U_0$ and $e:B(E\,P\,m\,x)$. Reusing $e$ at $B(E\,P'\,m\,x)$ fails. Lifting the map through $x,B,e$ and moving the whole demand succeeds. This observer is supplied by the driver.
* Both [constructor computations and transports](consumer.rs#L303) check at their exact respective images. Keeping the original claims while changing the instance fails. At constant Unit, a neutral comparison with two typed sides still fails the authenticated constructor profile.
* [Abstracting the original UPA body](consumer.rs#L350) yields a typed section $\lambda x.E\,P\,m\,x$. Applying it gives the original call by beta. The section itself differs from the selected filler literally and under stock conversion. The driver tested these equalities directly. The opaque GF2 verifier was never asked to admit a forged derivation.

**Can a public caller omit the wrapper?** The CRP expression inventory in `syntax.rs` lines 26–69 has no global or raw-term input. Its Unit elimination clause always adds the motive lambda. The inherited UPA packet carries the unwrapped declaration and constructor computation, but the expression language supplies no bare name for that head. A caller can assume a contextual premise such as $K$ and invoke it. Connecting that premise to the actual filler required a separate substitution in this test.

There is a useful [explicit motive control](consumer.rs#L517). Supply $P=\lambda u.Q(g(u))$ with arbitrary contextual $Q$ and $g$. The images of the two neutral terms still differ literally. Ordinary beta now makes them stock equal. Writing $Q(g(u))$ directly as the public motive body even produces the literal UPA term at that assignment. This leaves the original case with opaque $P$ unresolved by beta alone.

## What a whole-section client could distinguish

The driver additionally supplies [two counterfactual observers](consumer.rs#L560) on $S=\prod_{x:U}P(x)$, namely $K:S\to U$ and $D:S\to\mathcal U_0$. At the actual $s=E\,P\,m$, stock equality of $K(s)$ and $K(\lambda x.s(x))$ fails. A fixed $d:D(s)$ fails at $D(\lambda x.s(x))$. Lifting the alternative section assignment through $K,D,d$ gives the same requested term and type in a changed context, where the declaration of $d$ now matches. The check succeeds. This public observer uses Functions even to form the section domain. The four grants reject it.

The neutral calls test reuse under substitution. They establish neither a public object-function requirement for the caller nor an implementation independent of Pi. An alternative presentation of the registered port would still need a proof preserving its binding and exact computation.
