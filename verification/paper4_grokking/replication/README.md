# Can output rank improve on watching the error fall?

**The earlier advantage did not replicate.** On 50 complete pairs across all 12 fresh settings, adding the change in output rank increased mean Brier loss from 0.04029 to 0.04702. The estimated benefit was −0.00673, with a paired 95% interval from −0.04091 to +0.01303. This spans zero and the +0.005 benchmark. We cannot establish either useful improvement or reliable harm.

![Matched forecast comparisons by architecture and setting](results/matched.png)

| Matched runs | Loss alone and its change | With output rank | Benefit | Paired 95% interval |
|---|---:|---:|---:|---:|
| MLP | 0.04731 | 0.05813 | −0.01083 | −0.03185 to +0.00820 |
| Transformer | 0.03327 | 0.03590 | −0.00263 | −0.06632 to +0.04085 |
| Both, equal weights | 0.04029 | 0.04702 | −0.00673 | −0.04091 to +0.01303 |

The transformer benefit exceeded the MLP benefit by 0.00820, with a paired interval of −0.05563 to +0.06384. The previous exploratory suggestion of a transformer advantage is unresolved. Including the ten additional usable MLP runs moved the MLP benefit to −0.01450. All scorable transformers were already in complete pairs.

Of 60 MLPs, 42 generalized with at least 1,000 updates of delay, six generalized earlier and 12 fitted without generalizing by the budget. Of 60 transformers, ten generalized with delay, nine generalized earlier, 36 fitted without generalizing by the budget and five never confirmed training fit. Ten transformers had no eligible forecast window.

Across the 2,320 windows in complete pairs, 437 had an upcoming event. A 50% decision threshold gave different calls on 107 windows. Rank got 57 of those right, the baseline 50. Brier loss also measures confidence and the primary analysis gives settings equal weight. A few large probability errors can outweigh several correct threshold calls.

## Why one forecast matters

The most influential setting was S05 (width 48, 55% training data, decay 0.55). It had only two complete pairs. Dropping it would move the average benefit to +0.00462, still below the benchmark. Omitting any other single setting kept the estimate negative. All settings remain in the main result.

One transformer in S05 first confirmed training fit at 4,000, leaving a single eligible forecast. Its diagnostic loss had fallen from 9.59 to 8.04 bits over the previous 500 updates and its output rank had fallen from 35.09 to 32.17. The loss forecast gave a 9.1% chance of generalization by 5,000. Adding rank raised that to 68.6%. Held-out accuracy was only 16.1% at the deadline. That one window contributed −0.00965 to the measured benefit because it represented one whole run in a setting with few pairs.

![Trajectory of the influential S05 transformer through the original deadline and the separate follow-up](results/case.png)

**Exploratory follow-up.** We chose this case after scoring and replayed the training process from its seed. All model parameters matched at each of the 51 saved checkpoints. We then continued training to 8,000 without changing the training recipe. Accuracy first crossed 90% at 5,500 and the third consecutive qualifying observation confirmed generalization at 5,700. It was 100% at that point. This was a miss at the original deadline. The [continuation](results/followup.json) is stored separately and never enters the primary scores.

The next question is whether rank gives earlier warnings at longer horizons. A fair test would specify multiple horizons in advance, include every run with sufficient follow-up and compare both forecasts over the same windows. This one case was chosen precisely because the forecasts disagreed so strongly.

## What we tested

A model can memorize a set of sums and only later start answering unfamiliar sums correctly. We ask whether that jump will happen within the next 1,000 training updates. At each checkpoint the baseline forecast gets two numbers, the diagnostic loss in bits and its change over 500 updates. This tells us how confidently the network answers a fixed set of examples separate from the outcome set.

The second forecast gets one extra number. It measures whether the model's relative class scores across diagnostic examples have become concentrated in fewer directions. The [output rank definition](../functional/README.md) gives the same value for any two networks making identical probability predictions. The feature is the log decrease in that rank over 500 updates. Both forecasts use the same kind of logistic regression.

This comparison arose after seeing the previous results. Its previous average gain of 0.00554 reversed when we dropped one setting. The [new plan](PLAN.md) made it the primary question before we trained this panel. The baseline uses the saved coefficients. The augmented fit was reconstructed from the same earlier 40 development runs and checked against its recorded rank coefficient. Neither uses a new outcome for fitting. We saved and hashed predictions for the full panel before evaluating the outcome inputs. This is an internal replication with a local protocol and no external registration.

## Design and interpretation

- We ran the full grid of two widths, three training fractions and two weight decays. Five fresh seeds per setting each gave one MLP and one transformer. We matched data splits, training batches and budgets within each pair. Equal embedding widths can still imply different parameter counts.
- We checked all 12 combinations of width, fraction and decay against both earlier panels. All 60 seed values were fresh. Each run trained for 5,000 updates under the [pilot protocol](../protocol.md).
- We sampled every 100 updates. The third consecutive checkpoint above or at 99% training accuracy confirms fit. The third at or above 90% on the reserved outcome set confirms generalization. We scored windows from confirmed fit up to but excluding generalization, requiring 500 past and 1,000 future updates in budget. The target includes early crossings as well as delayed grokking.
- Brier loss is the mean squared gap between the forecast probability and the observed zero or one. We subtract the augmented score from the baseline score. Positive differences favor adding rank. Each run contributes its mean over eligible windows. A pair contributes the mean of its two runs. Each setting contributes the mean of its complete pairs and gets one vote in the overall result. The two runs can have different eligible times. They share a seed and data, while each model follows its own learning trajectory.
- The paired 95% intervals resample settings and then complete seeds within each selected setting, 10,000 times. They condition on the fitted forecasters. Rows with overlapping horizons are correlated. Their count is not a sample size for inference. The primary conclusion concerns pairs where both models could be scored. The separate all-usable comparison retains any extra scorable runs.
- A positive result would support incremental forecasting value on this task. Establishing that compression causes generalization or measures the costs in Law 2 would require separate evidence.

## Replay

From the Paper 4 pilot directory, use the [pilot dependencies](../requirements.txt). The saved packet includes the measurements and all forecasts. Replay needs no raw checkpoints. The tests also reconstruct probabilities from the earlier development data and independently compute the primary effect from the accuracy histories.

```sh
python3 -m replication.pipeline replay replication/results
python3 smoke.py
```

For fresh training, keep the earlier functional results in place and choose a fresh directory. Use local storage for about 1 GB of checkpoints. The first stage reads the training and diagnostic splits. The second produces forecasts. Only the third evaluates the reserved inputs.

```sh
export VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
dest=$(mktemp -d)
python3 -m replication.train "$dest/runs" --jobs 5
python3 -m replication.pipeline freeze "$dest/results" --runs "$dest/runs"
python3 -m replication.pipeline evaluate "$dest/results" --runs "$dest/runs" --jobs 4
python3 -m replication.figure "$dest/results"
# Separate exploratory continuation of the selected case
python3 -m replication.followup "$dest/results" --runs "$dest/runs"
python3 -m replication.case_figure "$dest/results"
```

[Per-run outcomes and scores](results/summary.json) · [Model coefficients](results/models.json) · [Forecast hashes](results/freeze.json) · [Source hashes and seed assignments](results/plan.json)
