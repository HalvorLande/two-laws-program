# Research agenda, 23 December 2026

A ranked list of open targets, built from the repository, Halvor's commits up to 22 December and the grokking addendum. The first five have a folder here. Results are added to the status column only after they have been checked.

**Already taken.** Another session is working on *which rule does the optimizer reach* in `verification/paper4_grokking/reach/`
(predictor, digits, modular timing, phase diagram, theory). Nothing below overlaps with it.

## Active targets

| # | Target | Why it matters | What would settle it | Status |
|---|---|---|---|---|
| 1 | [Wikipedia compression](wiki_compression/) | The one place where gain and cost are both counted exactly. | Total bytes against a standard adaptive mixture at the same compute and memory budget, with exact decompression | **Parked, 23 December. No result.** No compressor exists and nothing has been measured. The test text and a literature note (citations unchecked) are ready if someone supplies a codec |
| 2 | [Early rank signal in MLPs](early_rank/) | The only forecasting lead that survived the audit, but chosen after seeing the data | A registered test on fresh networks, with elapsed time in the baseline | **Closed, checked.** The lead was an artifact: once the baseline knows the architecture, rank makes MLP forecasts worse (−0.015). No study needed |
| 3 | [Which turn orders give the right to replay?](turn_orders/) | Follows Halvor's result of 22 December: alternating turns work, runs of four fail. Everything between is open | An exact criterion on the order of turns, proved and checked by exhaustive search | **Settled, checked.** Timing against the audits decides, not run length. Both labs learn every event iff the other lab moves at t = n+1 or at some later t with t+n+3 a power of two. Lean proof and two separate brute-force checks agree |
| 4 | [How many directions does the cost scale select?](direction_count/) | "Three is a range of sizes" rests on estimates for where a fourth direction appears | Exact or certified computation of the crossover sizes | **Done, checked.** Both estimates hold for commuting calls (3.1–3.2 × 10⁵ and 3.6–3.9 × 10⁴). Three lasts about two decades in size. Ties do not agree near the crossover, and at prime sizes with separate hops an order-sensitive call beats the fourth direction |
| 5 | [Transfer probes from proposal v1.4](transfer_probes/) | Two tests Halvor proposed that nobody has run | Whether each is well posed, then a controlled run | **Done, checked.** Both were ill posed as written and were repaired. Networks never complete a half-shown swap. Width follows the number of frames to tell apart, not group size, and there is no sudden jump. 9 of 10 registered predictions passed |

## Next in line

| # | Target | Note |
|---|---|---|
| 6 | Bring Paper 4 up to date | The abstract still calls the forecast pilot prospective. It has been run, the advantage did not replicate, and hidden rank fell only after unseen accuracy had started to rise. Best done once the reach session reports |
| 7 | Does compression *cause* generalization? | Untested in the addendum. Needs an intervention on rank with loss and norm matched. Recent work (arXiv 2610.35112) reports that capping rank did not speed grokking, so check it first |
| 8 | Policy identification with a real learner | Paper 4 proves that three fixed trials plus a price trial separate gain-per-cost from its rivals. No learner has been put through them. The compressor in target 1 is a natural subject |
| 9 | Neuron removal with proper controls | The earlier control shared 79% of its units with the selected set, so the test had little power |
| 10 | Transformer timing noise | Three of nine retrained Transformers moved. Measure the spread over repeated runs of one seed before any more Transformer forecasts |
| 11 | Uniform rules instead of finite tables | Halvor's open part of Wall 1. The strengthened Law 0 gives products and sums only as finite tables. Needs Agda, which is not installed here |
| 12 | A law that chooses the order of turns | Law 0 and Law 2 leave it open. Target 3 says which orders would need to be chosen |

## Corrections to pass on

Nothing outside this folder has been edited.

| Where | What to change | Source |
|---|---|---|
| `record_scale.md` §4 (`main`) | "All tied histories agree" is true for the five listed primes, not near a crossover. At n = 300,007 one tied history stops at three and another reaches four | [direction_count](direction_count/README.md) |
| `record_scale.md` §4 (`main`) | With separate hops, the fourth step at the tested primes goes to an order-sensitive call x → ux, not a direction. At most multiples of 4 a one-bit call also beats the third shift | [direction_count](direction_count/README.md) |
| `LawZeroReplay.md` (`main`) | Runs of four lose three calls per run, not only two, and only because of where the runs start. No schedule of audits fixed in advance supplies the missing clause | [turn_orders](turn_orders/README.md) |
| Paper 2, line 924, and `DERIVATION.md`, line 358 | The fitted dimension 4.171 is not converged: 4.147 | [repairs](repairs/README.md) |
| Grokking `ADDENDUM.md` §5 and reviewer question 2 | The MLP lead is an artifact of fitting two architectures together | [early_rank](early_rank/README.md) |
| Proposal v1.4, note on the two transfer probes | Both are ill posed as written; replacement wording exists | [transfer_probes](transfer_probes/README.md) |

## Small repairs

- **Paper 2's fitted dimension 4.171 is not converged.** The optimizer hit its evaluation limit. The converged value is 4.147 at the same
  sizes and 4.088 at larger ones, so the conclusion stands but the number should change. [Details](repairs/README.md)
- The other changes in `verification/paper2_parity_and_continuum/*.json` after a rerun on this Mac are rounding.
- One grokking test demands exact equality and fails on Linux by about 1e-20.
- `liam/paper4-grokking` lacks Halvor's last two commits on `main`.

[Shared rules](RULES.md)
