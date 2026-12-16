# What does a later client verify?

**RCS-1 genuinely consumes a specialized Unit computation twice.** It keeps enough information to reconstruct the instance. Two later scoring profiles retain the continuation after dropping the Unit step from the query. Their continuation already contains the value it uses. I found no requirement in this chain to recover the original assignment from its result or to select a particular path of substitutions leading to it.

This follows up [the branch audit](branches-audit.md#5-later-evidence-and-the-remaining-boundary). Here “separately stored” means a second field on the wire. The step and its consumer expectations have **one source** in the registered program generator.

## The original obligation and the experiment

Paths below are relative to `C:/DEV/old atomic folders/atomic-m1-integrated`. The core is at `2f7145be3ce89fa282378fb5fd59014fc309363a`. The experimental files are separate snapshots bound by the registrations below.

* The original continuation in `crates/pen-gf2/src/continuation.rs` lines 475–511 and 533–579 checks the single-candidate inventory, rederives Use, reconnects Compute and compares the old response digest. Lines 681–714 record two derived ports and zero live orbits. This verifier never takes a consumer-supplied application body. The scope experiment in `scripts/consumer_scope.py` lines 26–61 checks this particular source and explicitly returns an empty activation for CS-A. It does not search for clients in a larger language.
* The later contract `docs/open_s0/pen_replacement_sharing/contract.md` lines 3–13 **does** require continuation. It fixes the identity, the pair $(x,x)$ and the pair $(x,\mathrm{id})$ before the evidence run. In particular it records the strengthening from an earlier smoke test with arbitrary bases. Computation and transport together count as one observation per generic client. The contract takes Unit elimination as already public.

## Where the reference ends

In `experiments/pen-replacement-sharing/src/main.rs` the following checks are distinct.

1. Lines 13–62 and 216–242 build each schema once, then clone it into the instance step and both expectations. The expanded program constructs two instances. In the shared program both consumers refer to the first. Lines 173–202 check the reference index, structural schema equality and public support before reconstructing authority. A different spelling of the schema in only one expectation can fail here even if convertible.
2. Lines 110–151 reconstruct the constructor equation from the displayed context, motive and base. The left side must match exactly. The displayed right side and type are checked by conversion against the authenticated instance. Lines 64–108 compile the right side **from the expectation**, check it against the verified value and use it in application or projection. The resulting equation with right side $x$ and its predicate transport are independently kernel-checked. Lines 152–171 and 203–214 also check the original Unit transport through the same verified instance. These are two related transports. There is no single transitivity receipt from the opaque Unit call all the way to $x$.
3. Lines 285–309 construct each of the three schemas afresh for generic $A$, Unit and Unit-to-Unit. Reopening deserializes the entire shared program and re-executes it. The concrete cases test specialization without receiving a prior generic receipt and a later map. Lines 310–328 test a bad index, one changed expectation, changed authority, a coordinated change to a wrong right side, and an unrelated transport request. The coordinated control violates the computation itself. It gives no comparison between two different valid programs.

The first generic record in `docs/open_s0/pen_replacement_sharing/result.json` shows expanded consumers at lines 1065–1223, continuation at 1393–1596, substitution images and contexts at 1690–1744 and 2134–2188, the reopening flags at 3140–3141 and shared consumers at 4135–4293.

## What survives specialization and reopening

The important distinction is between the arguments submitted to the checker, the checked map and the resulting judgment.

* `crates/pen-semantic-audit/src/substitution_metatheory.rs` lines 430–479 normalize contexts and images. Lines 61–100 apply and hash this checked representation. Lines 273–298 compose by substituting through the images and checking again. The resulting map need not identify its factorization.
* `experiments/pen-unit-audit/src/proof.rs` lines 259–290 apply that map to the authenticated clause, demand the **literal resulting judgment**, and record both the caller's images and the checked substitution digest. Two convertible inputs can therefore share a map and differ in recorded inputs. Lines 377–438 require the instance's transport goal, lift through predicate and evidence binders and include the beta instance in the proof. In `src/main.rs` of that experiment, lines 13–81 and 202–247, the driver keeps the case contexts and images and submits them again after reopening. The public state need not recover them.
* The integrated open-substitution audit offers a different representation. In `crates/pen-generative-audit/src/particular_open_typed_substitution.rs` lines 2056–2111 the composite certificate retains **both factors** and the checked composite. Lines 2113–2155 retain the original judgment, derived image and both normalizations after kernel verification. These are useful controls for [the specialization experiment](specialize.rs). They neither establish general substitution closure nor supply the missing public rule for an opaque Unit computation.

## What clients do after specialization

**Closed computation.** The test in `crates/pen-demand/src/scheme.rs` lines 615–647 specializes identity application at Unit and checks the closed judgment $*=*$. Lines 223–248 and 356–420 retain a nonserializable capability plus scheme and assignment digests. In `crates/pen-kernel/src/certificate.rs` lines 394–437 the verifier first demands the expected open judgment and assignments, then recomputes the closed normal form. The returned capability contains the result and digests. The test reads that endpoint without recovering the earlier map.

**FSC-1 and THN-1.** In `docs/open_s0/pen_five_schema/contract.md` lines 9–13 and `scripts/run_pen_five_schema.py` lines 59–79 the original experiments are replayed, then only the native continuation is extracted from each RCS client. In `docs/open_s0/pen_token_history/contract.md` lines 7–11 and `scripts/verify_pen_token_history.py` lines 23–37, the three generic continuations supply three of eighteen queries. Their IDs are 0, 12 and 3 in client order. The panel also contains separate generic Unit use and beta queries, recorded in `docs/open_s0/pen_token_history/result.json` at lines 838 and 1006. No continuation row refers back to a particular Unit instance. The full replay files still exist. Only the observation has dropped the upstream step.

**A later filler check in another profile.** In `crates/pen-eval/src/future_hole_hypothesis_v2.rs` lines 2052–2105, 2225–2229 and 2270–2347 the structural client checks a later provider, verifies that a previously live constructor is absent after filling, and specializes a prior closure with a closed Type assignment. The specialized expression and relation must identify the designated library reference. `crates/pen-search/src/branch_invariance.rs` lines 1325–1357 use those replay and identity checks. The realization retains its specialization at lines 2376–2395 of the first file. `crates/pen-type/src/motive_parametric_coherence_v2.rs` lines 283–294 and 2054–2078 retain and reissue the source derivation and assignment.

**Reindexing without passing the previous map.** A separate working test in `C:/DEV/atomic/crates/pen-generative-audit/tests/jg2b2b2_jg2b2b3_classifier_and_naturality.rs` lines 437–567 uses the first square's reindexed classification to certify the next source. It compares the final classification and equation-provenance digests with the direct composite on an aggregation example with equation $x=x$. The assertions do not compare full histories. In that checkout's `src/generic_naturality_certificate.rs` under the same crate, lines 484–573, the square binds the source and map digests and retains the new classification. Images containing pinned globals are refused. A concrete global eliminator therefore falls outside this test. This is evidence for using a verified endpoint as the next input, with no requirement to reconstruct the earlier factorization.

## Verification and limit

I checked the registration hashes against each execution record, all listed input and artifact hashes, and recorded exit codes and log hashes. The table gives SHA-256 prefixes for `registration.json` and `result.json` under `docs/open_s0/`.

| Directory | Input files | Registration | Result |
|---|---:|---|---|
| `pen_replacement_sharing` | 775 | `a5209553e31d4e00` | `a6d20b71d3dd8e8b` |
| `pen_five_schema` | 784 | `d3e4ad0c0a74dac0` | `e517c4890c490bde` |
| `pen_token_history` | 790 | `6b934ff04dd3ff6f` | `5c5141fcf9b28d09` |

All 36 expectation fields across both programs for nine cases match their referenced steps. Both downstream copies of the RCS result match the original byte for byte. All nine FSC continuations match the original evidence and all three THN rows match their generic equations and transport claims. The separate sibling test and source have SHA-256 prefixes `20F8FD0D678F2A4B` and `3FBB7574C6F59CE7`. This audit checked source and archived data. It did not rerun those Rust suites.

The missing discriminator is a client with an independently fixed demand on the **earlier assignment** that survives removal of its explicit record and cannot be answered from the certified image. An obligation to deliver a chosen result while its schema remains available is already exhibited by RCS-1.
