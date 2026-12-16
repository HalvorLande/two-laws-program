# What survives a Unit computation?

The pinned CRP-1 checker accepts open Unit computations whose results distinguish every Boolean table in the tested range. Reopening the public world alone loses even the distinction between two constant answers.

## Replay

From the project root, use PowerShell 7, the companion checkout, Git, tar, Rust 1.88.0 and the locked crates already in the Cargo cache. Include `-Replay` for the separate receiver processes.

```powershell
$repo = 'C:/DEV/old atomic folders/atomic-m1-integrated'
./verification/paper1_two_regimes/companion/selector.ps1 -Repository $repo -Replay
```

[The runner](selector.ps1) extracts the kernel tree at `2f7145be3ce89fa282378fb5fd59014fc309363a`, pins five companion files by SHA-256 and builds [the driver](selector.rs) offline alongside the original checker. Only the experiment entry point changes. The checker identity uses the original source. The companion remains unchanged. Each run writes a new directory under `_build/paper1/` and checks the applicable hashes.

| Output | SHA-256 |
|---|---|
| `selector-boundary.json` | `CEFCA9FE271840F841B801378D98D200F6C12CF321C270748172029FACED173A` |
| `selector.json` | `4EC78F5B96DE61AEAF2F6D148DFE053DE80255E553389871DC27197AFA08CC49` |
| `selector-replay.jsonl` with `-Replay` | `A9FEF66E26B7CBCD43810470F038D13E99C749F66C5E6238A60BBFC8ED9659E7` |

## Positive cases

Publish Universe, Unit formation, Unit introduction and Unit elimination. Reopen this world. In a context with a neutral $z:U$ and binary contextual premises $S_i:[U,U]U$ for Unit $U$, build a binary tree from the premises in order. Its leaves are $*$ or $z$. For its seed $b$, request the actual constructor equation $R(\Delta U,b,*)=b$ and its generic predicate transport from $Q(R(\Delta U,b,*))$ to $Q(b)$.

The driver chooses a projection for each premise. It checks a simultaneous substitution on the equation context and another on the extended transport context, preserving the evidence variable. It compares corresponding normalized sides and targets with independently authenticated calls at the two leaves. Distinct answers come from successful computations. The stock checker also distinguishes $Q(*)$ from $Q(z)$ in the common context $(z,Q)$.

| Premises | Distinct response rows | Bindings checked across those rows |
|---:|---:|---:|
| 0 | 2 | 2 |
| 1 | 4 | 8 |
| 2 | 16 | 64 |

For each of the 64 bindings with two selectors, [the staged check](selector.rs#L154) binds the first selector to one of the two projections and leaves the other selector open. It then specializes the remaining premise. The backend's `compose_typed_substitutions_v1` verifies that the composite equals the direct typed map on both the equation and the extended evidence context. All 128 comparisons pass. The one-selector intermediate judgments also occur in the public panel.

## Which substitutions matter?

[Two controls](selector.rs#L184) test the limits of these response rows. The first compares $u=*$ and $v=S(*,*)$ in the same telescope $(z,S)$. The second substitutes the Unit point for $z$ after observing the two distinct open answers.

| Substitution | First answer | Second answer | Transport targets |
|---|---|---|---|
| Either projection for $S$ | $*$ | $*$ | $Q(*)$ and $Q(*)$ |
| Constant binary body $z$ for $S$ | $*$ | $z$ | $Q(*)$ and $Q(z)$ |
| Close $z$ at $*$ in the answers $*,z$ | $*$ | $*$ | $Q(*)$ and $Q(*)$ |

Thus the projection responses can identify terms that another typed assignment separates. Closing the Unit parameter also erases a difference visible on open answers. The last equation has empty context, while its transport retains the generic predicate and evidence.

## Can Unit elimination distinguish more?

For $u=S(*,z)$ and $v=S(u,u)$, both projections and both constants $*,z$ give identical answers and transport targets for the two terms. [A stronger control](selector.rs#L278) substitutes one binary body built from Unit elimination. Write $R(a,b)$ for elimination into constant Unit with base $a$ and scrutinee $b$. Define

$$
N(a,b)=R(a,R(b,z)), \qquad
t_0=*, \quad t_1=N(*,t_0), \qquad
S_i(a,b)=N(t_i,N(a,b)).
$$

Each of $S_0$ and $S_1$ separates the same pair by itself. The checker types the body in $(z,a,b)$, and its compilation agrees with the body under two local binders over $z$. Both the equation substitution and its weakening through the predicate and evidence are checked. Fresh public calls at the resulting seeds have only $z$ left as an input. In the common context $(z,Q)$ the [two targets](selector.rs#L254) check as normal types, and comparing them gives `TypeMismatch`. Thus even all four elementary bodies miss a distinction already visible with Unit elimination. This control alone establishes no general injectivity theorem for these encodings.

There is also a direct test using only acceptance of the registered equation. For each tag [the driver](selector.rs#L333) submits the two matched constructor equations, then exchanges their right sides while keeping the left sides unchanged. The four matched queries pass. All four crossed queries return `TypeMismatch` from `World.execute`. This test needs no inspection of the returned seed.

## Reconstructing an earlier private receipt

With `-Replay`, the issuer exits before [the receiver](selector.rs#L398) starts. The outer script prepares a working directory containing only the saved public world and one raw UPA-1 instance from the earlier equation proof. The caller supplies one sequence of left and right projections. The receiver reads neither a row number nor an original public schema, answer table or earlier specialization result. This isolation describes the driver's data flow, with no claim of operating-system confinement.

The receiver decodes the seed from the instance's open conclusion in the tested tree grammar. It reconstructs the public equation and accepts the record only if fresh authentication yields the exact same instance. It then applies the checked substitution, normalizes the seed, authenticates the resulting endpoint and verifies the extended transport map. The outer script compares the returned term and its predicate argument with the expected bit computed from the enumerated table number.

All 74 fresh processes returned the expected endpoint and predicate argument. The resulting stream matched the original panel byte for byte when each direct case was projected to its two normalized answers and two substitution digests. The order is increasing arity, table number, then assignment, with the first selector taking the low bit.

This is one way to retain information privately and replay it using the same grants. It depends on the retained syntax, the driver and the backend checker. The reconstruction here covers the projection panel through arity two.

## Where the permissions stop

The companion's `docs/open_s0/pen_contextual_rules/contract.md` lines 10–31 license structural instantiation. Under `experiments/pen-contextual-rules/src/`, `syntax.rs` lines 154–211 and 310–341 distinguish it from object application. The driver's projection images are backend lambdas checked by `verify_typed_simultaneous_substitution_v1`. Reifying a selector as an object function produces the identical compiled judgment and fails public execution without Functions. The driver supplies the maps and runs the comparisons. CRP-1 receives whole schemas. No public rule for late specialization of a saved private proof was assumed or established.

In `main.rs` lines 311–314 and 371–401, execution and transport leave the public world immutable. Its wire records the identity, publications and grants. Both constant calls therefore leave the same world. No deterministic receiver given only that world and identical later inputs can recover which answer was produced. A separate proof receipt includes the earlier images and conclusion (`experiments/pen-unit-audit/src/proof.rs` lines 282–290). Keeping it changes the information available.

These are bounded checks. For an unrestricted tree grammar the truth-table construction generalizes by induction. The native checker has resource limits. The founding inventory links the Use port and its constructor equation through the same context (`docs/open_s0/source_adequacy/source.json` lines 245–339). It does not register this additional delivery protocol.
