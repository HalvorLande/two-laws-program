# Does output rank give an earlier warning of generalization?

**We did not find a reliable earlier warning.** Adding output rank helped most at the two shortest deadlines in the original comparison. Across the 2,000- and 3,000-update horizons it increased average Brier loss by 0.00483. The uncertainty intervals span both zero and the preselected thresholds, so the result is unresolved. Fixing inconsistencies between deadlines in a separate analysis also left the average long-horizon benefit below the 0.005 benchmark.

We trained 36 development and 120 evaluation networks. Of the evaluation networks, 71 generalized with a delay of at least 1,000 steps after training fit, nine crossed earlier and 40 had no confirmed event by update 8,000. All fitted the training set eventually. Five transformers fit too late for full follow-up and one generalized at the moment fit was confirmed. The remaining 114 networks contributed 3,338 common forecast windows across 12 settings.

### Main comparison

A positive benefit means a lower forecast error with output rank. The horizon counts updates from the same forecast origin, and each deadline has its own fitted pair of models. The numbers of positive outcomes were 287, 581, 1,075 and 1,442 in order of increasing horizon.

![Forecast error and simultaneous intervals](results/horizons.png)

| Updates ahead | Loss baseline | With rank | Benefit | Simultaneous interval |
|---:|---:|---:|---:|---:|
| 500 | 0.03343 | 0.02926 | +0.00416 | -0.00504 to +0.01447 |
| 1,000 | 0.04199 | 0.03777 | +0.00422 | -0.00423 to +0.01267 |
| 2,000 | 0.05669 | 0.05611 | +0.00059 | -0.00077 to +0.00234 |
| 3,000 | 0.07338 | 0.08363 | -0.01025 | -0.06585 to +0.01155 |

- Long-horizon mean benefit was -0.00483 with interval -0.03258 to +0.00672.
- Long minus short benefit was -0.00902 with interval -0.03654 to +0.00625.

### Sensitivity checks

| Benefit by subset | Runs | 500 | 1,000 | 2,000 | 3,000 |
|---|---:|---:|---:|---:|---:|
| MLP | 60 | -0.00338 | -0.00214 | +0.00293 | +0.01361 |
| Transformer | 54 | +0.01334 | +0.01181 | -0.00251 | -0.04245 |
| Complete pairs only | 108 | +0.00534 | +0.00603 | +0.00023 | -0.01391 |

Leaving out one setting at a time put the mean long-horizon benefit between -0.00682 and +0.00249.

### First alerts

![Correct and premature first alerts](results/alerts.png)

| Updates ahead | Model | Correct | Premature or false | No alert |
|---:|---|---:|---:|---:|
| 500 | Loss | 33 | 30 | 51 |
| 500 | Loss + rank | 37 | 26 | 51 |
| 1,000 | Loss | 40 | 27 | 47 |
| 1,000 | Loss + rank | 41 | 26 | 47 |
| 2,000 | Loss | 56 | 20 | 38 |
| 2,000 | Loss + rank | 57 | 19 | 38 |
| 3,000 | Loss | 68 | 28 | 18 |
| 3,000 | Loss + rank | 65 | 30 | 19 |

Among runs with two correct first alerts, how often did adding rank give more warning?

| Updates ahead | Both correct | Earlier | Tied | Later | Median extra updates |
|---:|---:|---:|---:|---:|---:|
| 500 | 25 | 7 | 7 | 11 | 0 |
| 1,000 | 39 | 14 | 21 | 4 | 0 |
| 2,000 | 56 | 4 | 47 | 5 | 0 |
| 3,000 | 65 | 24 | 39 | 2 | 0 |

The median extra warning was zero at every deadline among runs with two correct alerts. At 3,000 updates, rank alerted earlier on 24 of the 65 shared successes and later on two. Yet it gave three fewer correct first alerts overall. Restricting attention to shared successes hides those misses.

## What went wrong at 3,000 updates?

Adding rank reduced error in nine of twelve settings at 3,000 updates. The average went the other way. One setting, T06 (width 48, 52.5% training data, decay 0.88), had a benefit of −0.17069. Leaving out this setting would change the 3,000-step benefit from −0.01025 to +0.00433. Even then, the long-horizon mean would trail the short-horizon mean. We retained T06.

**A contradiction in the forecasts.** A model that generalizes within 500 steps necessarily generalizes within 3,000. At step 3,100 of T06-0-transformer, the rank forecasts gave that event almost 100% probability within 500 steps but only 5.1% within 3,000. The actual event came at 3,300. Each horizon had a different fitted coefficient for a decrease in log rank. In order from short to long, the coefficients were +1.99, +1.55, −0.38 and −1.19 per development standard deviation. The example's log rank decrease (0.718) was outside the development range (−0.234 to +0.694). The independent fits could extrapolate in opposite directions.

**Exploratory check after scoring.** In 32 windows from 15 networks, a longer rank forecast was more than one percentage point lower than a shorter one. The baseline had zero such windows. We applied the same [isotonic regression adjustment](coherence.py) to each forecaster's four probabilities at each checkpoint, choosing the nearest nondecreasing sequence in squared distance. The adjustment uses no outcomes, but we chose it after observing the contradiction. The [adjusted results](results/coherence.json) are separate from the primary scores.

| Benefit | 500 | 1,000 | 2,000 | 3,000 | Long mean | Long minus short |
|---|---:|---:|---:|---:|---:|---:|
| Original | +0.00416 | +0.00422 | +0.00059 | −0.01025 | −0.00483 | −0.00902 |
| Adjusted | +0.00318 | +0.00323 | −0.00040 | +0.00443 | +0.00202 | −0.00119 |

The sign at 3,000 is sensitive to how we fit the forecast. Neither analysis supports rank as a stronger early warning at long deadlines. Given these results, a future comparison could fit a single distribution for time to generalization, with and without rank, so that cumulative probabilities agree across deadlines by construction. This test concerns predictive value on modular addition. It cannot identify the cause of grokking or establish a general selection law.

## Why try four deadlines?

In the [previous replication](../replication/README.md), the most influential miss came from a transformer that reached the target 700 updates after the forecast deadline. We selected that example after seeing the scores. That example motivated a direct test of whether output rank helps at longer deadlines. Here we test the idea on an entirely new panel, with all four deadlines chosen in advance. The [local plan](PLAN.md) was fixed before training. We did not register it externally.

A **forecast** estimates the probability that the model will first reach sustained 90% accuracy on reserved sums within a specified number of updates. A forecast made at update 4,000 has deadlines at 4,500, 5,000, 6,000 and 7,000. If the model first confirms at 5,700, the first two targets are zero and the last two are one. We fit a separate pair of logistic models per deadline. Their probabilities are not constrained to rise across horizons.

The **baseline** knows the current diagnostic loss in bits and how it changed in the last 500 updates. The diagnostic inputs form a separate set of sums. The **augmented model** also knows how much the distribution of relative output scores has concentrated over those same updates. This is the decrease in log [output effective rank](../functional/README.md). The measurement depends only on the probabilities assigned to the diagnostic examples. It cannot tell us how the network internally computes them.

## What counts as evidence?

We score the squared gap between each predicted probability and its zero-or-one target. This is Brier loss. We subtract augmented loss from baseline loss, so positive differences favor adding output rank. We set two requirements for the earlier-warning hypothesis.

1. The average improvement at 2,000 and 3,000 updates must exceed the preselected 0.005 benchmark.
2. This long-horizon improvement must exceed the average improvement at 500 and 1,000 updates.

We require the lower bounds of both intervals to clear their respective thresholds. An upper bound below either threshold counts against this specific hypothesis. Otherwise the result remains unresolved. We use Bonferroni-adjusted percentile intervals across the four benefits and both comparisons for a nominal family confidence level of 95%. These estimates condition on the development data and the fitted models.

## How the experiment works

- All 156 networks learn addition modulo 97. Six development settings have three matched seeds each. Twelve evaluation settings have five matched seeds each. Each seed supplies one MLP and one transformer with the same data split and batch order. The [grid](design.py) avoids prior seeds and combinations of width, training fraction and weight decay.
- We followed the [pilot training recipe](../protocol.md) for 8,000 updates. We checked fit and generalization every 100 steps, recording confirmation on the third consecutive observation meeting the 99% training or 90% outcome threshold. Delayed events occur at least 1,000 steps after confirmed fit. The forecast also covers earlier crossings.
- The earliest possible forecast is update 500. We start once training fit is confirmed and stop before the first outcome event or after update 5,000, whichever comes first. Every forecast used for scoring has the same full 3,000 updates of available follow-up at all four horizons. An event after the forecast deadline is a negative for that window. A run without a confirmed event by the budget can still contribute valid negative windows.
- Only development outcomes enter fitting. We save and hash every evaluation forecast before scoring any reserved evaluation examples. The forecast procedure generates predictions even after an event it cannot yet observe. Scoring removes those predictions to avoid forecasting an event that already happened.
- We average windows within runs, then runs within settings, then settings equally. We retain scorable runs with unscorable partners in the primary analysis. We resample whole settings and then seeds within each selected setting 10,000 times. Each seed keeps all available runs, horizons and both forecasters together. Overlapping windows are correlated.
- Alert counts are a separate descriptive check. Only the first probability at or above 50% per run and horizon counts. An alert is premature or false if the event fails to arrive within its deadline. We compare lead times only where both first alerts were correct. Runs with no alert remain in the counts.

## Replay

From the Paper 4 pilot directory, use the [existing dependencies](../requirements.txt). The saved packet supports scoring and refitting without raw weights. Tests recompute probabilities without test outcomes and independently reconstruct the main comparison.

```sh
python3 -m horizons.pipeline replay horizons/results
python3 smoke.py
```

To reproduce from scratch, allow about 2.5 GB of temporary local space and use a fresh directory. The training command excludes all outcome examples, the freeze command evaluates development examples only and the evaluation command checks forecast hashes first.

```sh
export VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
dest=$(mktemp -d)
python3 -m horizons.train "$dest/runs" --jobs 5
python3 -m horizons.pipeline freeze "$dest/results" --runs "$dest/runs"
python3 -m horizons.pipeline evaluate "$dest/results" --runs "$dest/runs"
python3 -m horizons.figure "$dest/results"
# Separate post hoc adjustment
python3 -m horizons.coherence "$dest/results"
```

[Per-run scores](results/summary.json) · [Forecast coefficients](results/models.json) · [Frozen file hashes](results/freeze.json) · [Training and analysis hashes](results/plan.json)
