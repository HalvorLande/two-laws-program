# Passing a function as the receipt

In the pinned CRP-1 grammar, adding Functions to the four Unit grants suffices to pass a binary operation to a saved lambda. The mark $z:U$ stays open. The receiver needs no Sums grant.

The same runner also checks a [four-grant unary receipt](unary.md) after erasure of the old mark. That experiment allows an external reader to inspect a contextual response.

## Replay

From the project root, with PowerShell, Git, tar, Rust 1.88.0 and the locked crates cached locally, run

```powershell
./verification/paper1_two_regimes/companion/functional.ps1 -Repository 'C:/DEV/old atomic folders/atomic-m1-integrated'
```

[The runner](functional.ps1) extracts the kernel at `2f7145be3ce89fa282378fb5fd59014fc309363a` and checks SHA-256 hashes of five companion files. It builds the original checker with a separate experiment driver offline, leaving the companion untouched. It verifies six outputs under a new `_build/paper1/functional-*` directory. The final `functional.json` has SHA-256 `2E64788BF2F3E653BD359780172D18B64DD96511DFCEE91946F082D20AF2B493`.

## Three processes

1. [Issue](functional.rs#L104) checks ten open Unit terms with a contextual premise $S:[U,U]U$. Each becomes a lambda $\lambda B.p[B/S]$ of type $(U\to U\to U)\to U$, replacing $S(a,b)$ by $(B\ a)\ b$. The compiled body agrees with the original open term. The four grants admit the contextual source, but refuse the explicit lambda and even the reified free function variable. Publishing Functions admits both.
2. [Receive](functional.rs#L150) starts after the issuer exits. Its working directory contains only the serialized lambdas and the five-grant public world. It rechecks each lambda and applies it to two fixed object functions. It records the normalized Unit results and proof digests.
3. [Compare](functional.rs#L193) checks every result against direct substitution in the original grammar, independently verifies the application proof digests and tests conversion and transport. The [panel](functional.rs#L39) includes repeated calls, nested Unit eliminations and a constructor computation.

The probes implement [FixedNeutral](../../../proofs/agda/Wall1/FixedNeutral.agda) at the sole label zero. Let $R(a,b)$ eliminate $b$ into constant Unit with base $a$ and put $N(a,b)=R(a,R(b,z))$. The two functions send $(a,b)$ to $N(*,N(a,b))$ and $N(z,N(a,b))$. These are exactly the substitutions used here for the [higher-order receipt](../../../proofs/agda/Wall1/HigherReceipt.agda#L139).

## What passes

All 20 applications agree with their direct **raw** images $t$. For an application $e$, the stock kernel checks $e=t$. Public execution also checks $d:Q(t)$ from $d:Q(e)$, and all deliberately crossed predicate targets fail. The public constructor equation $R(t,*)=e$ authenticates with its predicate transport. Each result uses the registered bridge from the displayed right side to the constructor's base.

Directly submitting $e=t$ as a public equation gives `outside registered Unit equation profile`. In the companion's `experiments/pen-contextual-rules/src/main.rs` lines 187–249, equations mentioning Unit elimination route to the constructor checker, which expects an elimination on the left. Ordinary typing uses a different branch. The support checks in `syntax.rs` lines 154–180 charge explicit function constructors to Functions.

For $u=S(*,z)$, the two literal copies of its probe results each tie with $u$ under exactly one probe. Both probes separate $u$ from $S(u,u)$. Stock normalization also distinguishes $u$ from $R(u,*)$, giving ten distinct raw pairs in the panel. In the last case a separate authenticated constructor transport supplies the contraction. Counting raw pairs therefore cannot establish ten classes modulo Unit computation.

The exercise demonstrates a bounded implementation with object-language lambda receipts and a supplied serialization harness. It does not show that this storage policy is compulsory or that every equivalent implementation requires Functions.
