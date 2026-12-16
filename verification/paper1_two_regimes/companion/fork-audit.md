# One earlier commitment, two later assignments

**The Unit archive reuses one authenticated rule under different assignments. It never asks a second client to recover a privately chosen earlier assignment.** This distinction matters even when the first application keeps the original variables in scope. Two of the archived maps already give a separating example.

The relevant question is which datum both clients must respect. Suppose the supplier commits to $h$, and two later clients ask for its images under $\sigma$ and $\tau$. If two eligible choices have the same first image but different second images, no reader of that first image alone can always answer the second client. That argument needs both choices to be eligible under the same prior contract, both requests to concern that choice, and the reader's other available inputs to be identical.

## What the law and the implementation share

The maintained `C:/DEV/book/appendices/app_a_two_laws_formal_axioms.tex` lines 300–305 require transport of earlier activations and replay under weakening. Lines 311–346 fix motives in advance, require total specialization and give each premise key one section across all required reindexings. Lines 400–406 count each specialization as an instance of the original family.

The pinned `docs/LAW_V2_GENESIS_SCHEME_CALCULUS_V1.md` distinguishes three conditions.

* Lines 425–444 and 469–473 assign each premise occurrence a compiler-determined context map. The map is outside the filler key. Repeating a key under two maps still denotes one section. A caller cannot insert extra premise maps by choosing a key.
* Lines 855–873 require common family identity to descend from a single derivation or a checked quotient witness. Matching conclusions alone give no such identity.
* Lines 1119–1148 distinguish formation under every assignment from specialization of one coherent discharge. When the latter is available, the same discharge can serve different admissible parameter assignments even with a single premise edge. Neither condition prescribes disposal of the open section after a first answer.

In the installed fragment `crates/pen-demand/src/gsc/manifest.rs` lines 598, 613–616 and 653–654 select Use then Compute, the head applied to all parameters, and identity premise maps. In that directory `family.rs` lines 97–100, 154–162 and 202–205 separate the key and map. `compiler.rs` lines 189–216 emit the identity. Even the synthetic two-constructor case in `reference.rs` lines 381–409 changes the argument to the section while retaining the same parameter map. `crates/pen-gf2/src/operational.rs` lines 2333–2358 check the exact section and key. The installed premise language cannot by itself demand a pair of different maps.

## Which reference does each client use?

| Profile | Shared datum | Later requests | What remains available |
|---|---|---|---|
| RCS-1 shared program | One verified Unit instance | Computation and transport at that instance | Full step, both expected schemas and authority |
| RCS-1 expanded program | One generating schema | Two separately constructed instances of it | Two step indices and both expected schemas |
| UPA-1 | One published beta rule | Eight checked substitutions with transport | Open rule and separately supplied case inputs |
| Contextual internality v1 | One declaration-bound candidate | Two registered closed assignments | Candidate, declaration, arguments and both derivations |
| AC-25 | One returned pure action | Applications at 0 and 1 | The action value itself |

For RCS-1 see `docs/open_s0/pen_replacement_sharing/contract.md` lines 5–11 and `experiments/pen-replacement-sharing/src/main.rs` lines 173–242 and 285–300. The two shared consumers refer to step 0. Lifting its transport through a predicate and evidence extends the same instance. The three choices of the type $A$ generate separate programs. The second consumer has no field for an independent substitution into an earlier private choice. The [earlier audit](specialize-audit.md) traces the subsequent scoring clients.

## A collision using only the eight recorded Unit inputs

`docs/open_s0/pen_unit_audit/contract.md` lines 22–41 explicitly require the open, wrapped, weakened and closed cases. In `experiments/pen-unit-audit/src/proof.rs` lines 259–315 one published package checks each assignment. Lines 324–346 distinguish the saved public packet from a verified instance. In `src/main.rs` of the same experiment, lines 13–81 and 187–247, the driver preserves the case list across reopening and resubmits each context and its images. All eight records share one beta digest. Each has a distinct substitution digest, and its transport carries the corresponding beta receipt.

Let $E$ denote the published eliminator of Unit $U$ with constructor $*$. The context $\Gamma=(P:U\to\mathcal U_0,m:P(*))$ admits the actual `generic_dependent` and `beta_wrapped_motive` maps

$$
G=(P,m),\qquad W=(\lambda t.P(t),m).
$$

Write $h;\sigma$ for substituting $\sigma$ into the images of $h$ and checking the result. In the stock grammar the two left sides $E\,P\,m\,*$ and $E\,(\lambda t.P(t))\,m\,*$ are distinct. Both have right side $m$. Now ask first for the image under $W$ and then independently under $G$.

$$
G;W=W;W=W,\qquad G;G=G\ne W=W;G
$$

These equalities compare **normalized images**. The first request retains the same context and even an occurrence of $P$. What disappears is whether the wrapper came from the original assignment. No further substitution on the common first image alone separates the histories. A client retaining the original choice can immediately answer the second request. A client required only to return the constructor method already has the same answer in either case.

I checked the following derived comparison on `docs/open_s0/pen_unit_audit/result.json` using capture-avoiding substitution and ordinary lambda beta reduction of these expressions. For each row I substituted its two images into $G$ and $W$, checked the normalized $G$ result against the archived typed sides and type, then compared the other path.

| Later assignment | Case line | Normalized starts agree |
|---|---:|---|
| `generic_dependent` | 1478 | No |
| `dependent_context_weakening` | 3086 | No |
| `beta_wrapped_motive` | 4922 | Yes |
| `arbitrary_constant_type` | 6760 | Yes |
| `closed_unit` | 8166 | Yes |
| `closed_function` | 9545 | Yes |
| `closed_sum` | 11353 | Yes |
| `nested_dependent_function_motive` | 13501 | Yes |

Raw substituted images differ in all eight cases. The normalized starts agree exactly in the six rows where the supplied motive is a lambda. A client can also use `dependent_context_weakening` for the second request if it needs a larger context. Right sides and normalized types agree in all eight. `crates/pen-semantic-audit/src/substitution_metatheory.rs` lines 273–298 and 430–479 explain the normalization at composition. UPA's receipt also retains the submitted images, so equality of checked images need not imply identical receipt bytes.

The archive executed eight direct assignments. The sixteen paths above are a new comparison using those assignments. The archived driver never binds a private $h\in\{G,W\}$ to a single earlier reference and then calls that reference twice. At B3 the fixed Use section is $E\,P\,m$. Wrapping its input in a later assignment does not give the supplier a second filler for that same key.

## Two positive controls outside the Unit contract

**A registered pair of assignments.** In `crates/pen-type/src/contextual_internality.rs` lines 1033–1047, 1084–1161 and 1228–1315 the earlier contextual checker substitutes two fixed probe rows into a common candidate and requires both closed replays. `docs/schema2_contextual_internality_v1.json` lines 1198–1252, 1579–1589, 1616–1626 and 1989–2028 record a shared candidate, the arguments $\lambda\_.\mathrm{Univ}$ and $\lambda\_.\mathrm{Lib}(15)$, and two distinct normal forms. The checker keeps the source. The adopted successor in `docs/motive_parametric_coherence_adjudication.md` lines 22–41 makes the probes regression checks and requires a parametric substitution theorem.

**A second request that separates the choices.** `docs/open_s0/action_capture_v25/candidate.md` lines 10–31 and 42–67 explicitly grant a provisional pure Boolean consumer. `controls.md` lines 31–60 in that directory query the same returned $k$ at both inputs. Take $q$ to be identity, $x=r=0$ and $p$ either constant zero or identity. In both runs $y=z=0$, the final reference bit is zero and $k=p$. The first answer $k(0)=0$ is identical. The second $k(1)$ distinguishes the choices. I reproduced the 256 runs and 512 returned-action queries from the displayed equations. Retaining the two-entry table suffices, or one additional bit given the first answer. The table uses an already supplied product. This contract specifies exactly the two reads that would matter, with the action still available to the reader.

## Source checks

Paths without a drive refer to `C:/DEV/old atomic folders/atomic-m1-integrated` at core commit `2f7145be3ce89fa282378fb5fd59014fc309363a`. I checked the separate UPA and RCS registration digests, all 755 and 775 registered input hashes respectively, the recorded artifact and log hashes and the recorded exit statuses. This was a source and data audit. I did not rerun the Rust suites.

| Source | SHA-256 prefix |
|---|---|
| Maintained Appendix A | `c2e77b77234b1c8a` |
| Pinned GSC document | `2717b39ab3368f74` |
| UPA registration and result | `8e46fb582f47c346`, `d50f43e251ebe00b` |
| RCS registration and result | `a5209553e31d4e00`, `a6d20b71d3dd8e8b` |
| Contextual artifact and successor | `a5500473f7a8a46e`, `814afac86be070e3` |
| AC-25 candidate and controls | `7d6705d84369ebc8`, `b7cc2b8f03fcfb20` |
