# Plan: does function-preserving rescaling choose a transformer's sorting algorithm?

*Frozen 27 December 2026, before any seed at or above 100000 was run. Hashes are in `FROZEN.sha256`. The pilot used seeds 99000 to 99007, and its raw output will be published with the results.*

## What the pilot showed (exploratory, 8 seeds per arm)

| Two-stage networks, of 8 | update 400 | update 4,000 |
|---|---:|---:|
| Baseline | 3 | 2 |
| Layer 1 rescaled, c = 2.5 | 1 | 1 |
| Layer 2 rescaled, c = 2.5 | 5 (6 in a separate run) | 5 |
| Rescaled by 4 and compensated: layer 1, layer 2, both | 3, 3, 3, on the baseline's own seeds | not run |
| Layer 2 started 1.3 times larger (published control) | 7 | not run |

- **The rescaling is exact.** In float64 the starting outputs are identical and a compensated run ends at the same outputs after 300 updates (`check.py`). On the GPU, rounding
  makes compensated runs drift by up to .08 in sequence accuracy, with no change of type at update 400.
- **The type is settled early.** 23 of 24 networks keep it from update 400 to 4,000, where they sort about 99% of sequences correctly.
- **It matters for the outcome.** On lists of 64, four times the training length, two-stage networks get 95.5% of tokens right and one-stage networks 88%.
- **Direction seems not to matter.** At c = 4, multiplying or dividing either pair in layer 2 gave 6 or 7 of 8. In layer 1 it gave 1 to 3 of 8. These arms did not share training data, so
  they are not matched seed by seed.
- **What did not work.** Widths 48 and 64 gave only one-stage networks at 128 values. The other published control, layer 1 started 1.2 times larger, left the share at 3 of 8 where the paper reports 0%.

## Question

Gatmiry et al. (arXiv 2610.26974) show that a two-layer transformer learns one of two sorting algorithms, and that starting one layer about 1.3 times larger
picks between them. Their change also alters the starting function. We ask whether rescaling that leaves the function **exactly** unchanged picks the algorithm too,
and whether an exactly compensated optimizer removes the effect.

**Prediction.** Multiplying one matrix of a pair by c and dividing the other by c changes AdamW's relative step on them by 1/c and c. Whichever way it goes, one of
the two moves faster, so the pair's product can grow faster. The layer that gets this head start should win:
rescaling layer 1 favours the one-stage solution, rescaling layer 2 the two-stage solution, and rescaling both should do little.

## Setup

| | Here | Gatmiry et al. |
|---|---|---|
| Task | 16 of 128 values without repeats, then SEP and the sorted list | same |
| Model | two layers, one head, no positions, LayerNorm, MLP | same. Width not stated for this experiment |
| Width | 32 (GELU MLP of 128, no biases, untied output) | MLP and biases not stated |
| Training | AdamW .03, batch **256**, cosine, 200 warm-up updates, decay .1 on matrices | AdamW .03, batch **4,096**, 60,000 updates. Decay not stated |

The published size would take about 90 minutes per network on this Mac. Ours takes seconds.

**Rescaling.** In the named layer, query × c, key ÷ c, value × c, output ÷ c. **Compensation:** each matrix with factor s gets rate × s, decay ÷ s and epsilon ÷ s (Kim, arXiv
2610.18085). Kim reports query and key norms drifting up to 6.4 times apart in Pythia 410M, which corresponds to c = 2.5.

**Measure.** Sequence accuracy with and without the second attention layer. A network is *two-stage* if removing it loses more than half of the accuracy. All arms of a seed share
starting weights (before rescaling) and training data.

## Arms

All runs use one 4,000-update cosine schedule and are stopped where stated. The script is `confirm.py`.

| Part | Arms | Seeds | Measured at update |
|---|---|---:|---:|
| A. Choice | baseline; layer 1, layer 2, both at c = 2.5; the first two compensated; layer 2 started 1.3 times larger (published control); layer 1 and layer 2 at c = 1.5 | 100000 to 100063 | 400 |
| B. Full training | baseline, layer 1, layer 2 at c = 2.5 | 100000 to 100023 | 400 and 4,000 |
| C. Another vocabulary, 256 values | baseline, layer 1, layer 2 at c = 2.5 | 101000 to 101031 | 800 |

## Tests

| | Claim | Pass |
|---|---|---|
| 1, primary | Two-stage share, layer 2 rescaled minus layer 1 rescaled, c = 2.5 | at least .30, lower 95% limit above .10 |
| 2 | Each side differs from the baseline in the predicted direction | both intervals exclude zero |
| 3 | Compensation removes it | at most 10% of seeds change type in each compensated arm |
| 4 | Rescaling both layers does less than either alone | share within .15 of the baseline |
| 5 | The early type lasts (B) | at least 90% of networks keep it to update 4,000 |
| 6 | It holds with 256 values (C) | test 1's difference has a lower limit above 0 |
| 7 | It changes what is learned, not only how (B) | token accuracy on lists of 64: two-stage above one-stage, lower limit above 0 |
| Control | The published control works here | larger layer 2 raises the share, interval above zero |

Intervals are 95%, from a paired bootstrap over seeds with 10,000 draws. If the control fails, the model is not a fair stand-in for the published one, and nothing here speaks to it.
Every network is kept. Networks with sequence accuracy below .2 when measured stay in and are counted.
The c = 1.5 arms are reported without a threshold: most public models in Kim's survey are closer to balance than Pythia 410M.

## Not planned

- **SGD.** Whether it trains this model at all is untested, so the same-ratio claim stays on the small task.
- **The published batch size.** If tests 1 to 3 pass, two or three networks per arm at batch 4,096 are the natural next step.

## Changes from the draft, all made before freezing

- The limit in test 3 went from 5% to 10%. In float64 compensation is exact, but training runs in float32 on a GPU, where rounding makes paired runs drift, and networks near the
  threshold can flip.
- The c = 1.5 arms were added, without a threshold.
- Part C is measured at update 800 in place of 400, because accuracy with 256 values was still only .1 to .2 at update 400 in the pilot.
- Test 7 compares networks pooled over the three arms of B and resamples seeds. The rehearsal of `confirm.py` used pilot seeds only.
