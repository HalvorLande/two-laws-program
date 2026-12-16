# What does the registered consumer retain?

RCS-1 reconstructs a checked Unit instance and passes it to two consumers. A caller supplies the authority packet, the ordered schemas and references with exact expected schemas. The caller has no input slot for a saved individual proof receipt. The [private decoder exercise](selector.md) retains different data.

## Reproduction

From the project root, with PowerShell, Git, tar, Rust 1.88.0 and the locked crates cached locally, run

```powershell
./verification/paper1_two_regimes/companion/downstream.ps1 -Repository 'C:/DEV/old atomic folders/atomic-m1-integrated'
```

[The runner](downstream.ps1) extracts the kernel at `2f7145be3ce89fa282378fb5fd59014fc309363a`, checks five companion source and manifest hashes, then builds the original RCS-1 interpreter with a [separate driver](downstream.rs) offline. The companion checkout is read only. The first process compares shared and duplicated execution and saves the shared program. A second process reopens it, checks that it is the registered program and executes the controls. The files under the new `_build/paper1/downstream-*` directory have these SHA-256 hashes.

| Output | SHA-256 |
|---|---|
| `downstream-wire.json` | `6B07FD72F25DBFF2DA9DB9C3CA27C55AF7B02AC55A414456A8B4CFDA24B9376C` |
| `downstream.json` | `F6A7788DC9DA190512BF19608A0C8BF3440319D093D894B7E7A17CD37F350A72` |

## Registered case

The companion contract `docs/open_s0/pen_replacement_sharing/contract.md` lines 5–13 specifies the mixed client. Use its specialization at Unit $U$, with $z:U$, $T=\Sigma_{x:U}(U\to U)$ and $b=(z,\mathrm{id})$. The constructor computation for the constant motive $T$ returns $b$. The continuation checks $(\pi_2 b)(\pi_1 b)=z$ and its predicate transport. A second consumer requests transport along the original constructor equation.

In `experiments/pen-replacement-sharing/src/main.rs`, lines 13–63 define the wire and client. Lines 173–214 check grants and exact references, reconstruct the Unit package and share the resulting instance. Lines 64–109 check conversion of the supplied answer to the instance's answer before choosing the continued computation. The full six grants suffice. The four-grant Unit world refuses this step. Both the raw instance alone and a program with an extra instance field fail program deserialization.

## Sensitivity to the representative

The remaining cases are driver controls. Let $I(b)=(\lambda t:T.t)\,b$. For each spelling the checker verifies the two sides individually at their stated type. Corresponding normal forms agree. Stock checking alone still rejects the opaque constructor equation.

| [Change](downstream.rs#L60) | Observed result |
|---|---|
| Change just a consumer's expected schema to either convertible spelling | All four crossed references are refused before reconstruction. |
| Change the step and both expectations, writing $I(b)$ on the right only | The authenticated instance is identical. The continuation uses first projection. The normalized computation and transport agree with the registered case. |
| Write $I(b)$ in both the eliminator base and the right side | RCS-1 constructs a raw claim that UPA-1 rejects as different from the authenticated instance. |
| Give UPA-1 the same expanded images with the canonical claim | Acceptance. The recorded images differ. Every other instance field, including the substitution digest, agrees. The exact transport goal and continued computation agree too. |
| Expand the type in that transport goal by identity application | Its type has the same checked normal form. UPA-1 refuses the changed literal claim. |

The distinction follows from `crates/pen-semantic-audit/src/substitution_metatheory.rs` lines 437–479, which normalize the images, and `experiments/pen-unit-audit/src/proof.rs` lines 259–290 and 377–380, which check literal claims. RCS-1 constructs its raw equation at lines 110–150 of its interpreter.

[A diagnostic variant](downstream.rs#L142) uses $b=(z,\lambda x.*)$, outside the registered mixed workload. The literal pair selects application, so the continuation asks for $*=z$ and fails. Displaying only the right side as $I(b)$ selects first projection and passes. Both have the same authenticated Unit instance and normalized constructor-transport target. The different outcomes concern different continuation equations. They give no contradiction in the kernel.

## Closing and weakening

[The substitution check](downstream.rs#L171) maps the original $z$ to $*$, once into the empty context and once into a context with a fresh $y:U$. It verifies the equation and transport maps for the Unit step and the original continuation, including the evidence binder. Normalizing each equation side before substitution gives the same term and type as normalizing afterwards in all eight comparisons. Both specialized continuations compute to $*=*$ and their predicate transports check.

The RCS-1 transport consumer runs in both targets. The computation consumer expects a final variable at line 78, so the empty target is outside its convention. In the weakened context, [reissuing the computation](downstream.rs#L279) selects the new final variable $y$. Its requirement $*=y$ fails with `TypeMismatch`.

## Two open substitutions

Write $R(a,b)$ for elimination into constant Unit with base $a$ and scrutinee $b$. The target still contains $z:U$. Each substitution $z\mapsto w$ gives the pair $(w,\mathrm{id})$ and the carried continuation computes to $w=w$. The mapped continuation and its predicate transport pass in both cases. The eight additional normalization comparisons also agree. Reissuing the step instead asks for the result $z$. Stock comparison and its stock predicate transport both give `TypeMismatch`.

| Substituted value | [Additional equation test](downstream.rs#L237) for $w=z$ |
|---|---|
| $R(*,z)$ | The registered constructor test reports `wrong constructor boundary`. |
| $R(z,*)$ | The four-grant Unit transport consumer authenticates $R(z,*)=z$. |

For the constructor case the driver passes this verified instance to the existing RCS-1 transport helper with the retargeted continuation. Its left side computes to $R(z,*)$, and the predicate transport checks after normalization. Submitting the retargeted continuation itself as a new Unit step still gives `not Unit beta` because its head is an application. The driver supplies the link between these two checks. This does not add a general conversion to the stock checker or a public operation on saved private receipts.
