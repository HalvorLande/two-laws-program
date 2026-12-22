# Can a change of coordinates reverse which event comes first?

**Yes for raw effective rank.** In run I214, generalization was confirmed at update 2,300. A sustained 10% drop in effective rank was confirmed at 1,900 in the recorded representation and 4,300 after rescaling. The model gave exactly the same logits on every input in both representations at every saved checkpoint. The inferred lead of 400 updates became a lag of 2,000.

![Compression and generalization timing for I214 and the 23 comparable runs](timing.png)

This is a measurement audit of the existing modulo-97 pilot. We applied the same fixed map to every checkpoint, with no optimization after rescaling. The experiment addresses whether the measurement depends on coordinates. It leaves the mechanism of grokking open. The earlier [AdamW study](../selection/README.md) asks a separate question about the effects of continuing to train after rescaling.

## How the counterexample works

Let H be the matrix of activations before the output head and W its weight matrix. For positive diagonal D, replacing H by HD and W by W D⁻¹ preserves the logits H Wᵀ + b. It generally changes the singular values of the centered hidden matrix. Paper 4 uses the exponential of the entropy of those singular values normalized by their sum.

**A two-unit proof.** Take orthogonal centered columns of equal length. At the first checkpoint multiply the first column by two and halve its outgoing weight. At the second checkpoint return to the original columns. The normalized singular values go from (2/3, 1/3) to (1/2, 1/2), so effective rank increases. Now double the second column and halve its outgoing weight at *both* checkpoints. The distributions occur in the opposite order. The sign of the 500-update log rank change reverses even though all four networks implement the same function. The [unit test](../tests/test_invariance.py) constructs this example.

## Pilot audit

We multiplied coordinates 0, 16, 32, … by 8 and all others by ⅛, compensating the output head in each case. In MLPs we scaled the rows and biases before ReLU. In transformers we scaled the gain and bias of the final LayerNorm. A common scalar for every coordinate would cancel in the normalized spectrum. This deliberately uneven test has a 64-fold range across coordinates.

We checked 40 MLPs and 30 transformers at 51 checkpoints each. All 3,570 comparisons of 9,409 × 97 logits passed exact numerical equality on CPU. We reused 21 resident runs and regenerated 49 offloaded runs. Every run's feature trace matched the archived pilot. The diagnostic split and forecast windows follow the [pilot protocol](../protocol.md). No model was selected for its response to the transformation.

| Panel | Runs with a reversal | Reversals in all 500-update windows | Reversals in scored test windows |
|---|---:|---:|---:|
| MLP | 37/40 | 241/1,840 | 83/480 |
| Transformer | 30/30 | 416/1,380 | 39/132 |
| Combined | 67/70 | 657/3,220 | 122/612 |

The 612 overlapping test windows came from 27 runs. Nineteen had a reversal. Of 122 reversals, 52 changed a falling rank into a rising one and 70 did the reverse. Small changes matter for this count. Requiring both absolute log changes to exceed 0.01 leaves 9 reversals in 226 windows. Above 0.02 there are none in 164 windows.

In a separate control, we compared each frozen model at update 1,000 with a rescaled copy of itself. The median apparent rank drop was 82.1% in zero training steps. This comparison deliberately changes coordinates between observations. All other analyses use fixed coordinates across time in each representation.

### Does compression precede generalization?

We checked event timing and the small-change cutoffs after seeing the sign counts. Both are exploratory. The pilot confirms each event on the third consecutive qualifying checkpoint, sampled every 100 updates. Compression requires a 10% drop relative to the rank at confirmed training fit. Generalization requires 90% held-out accuracy.

- Seven runs never met the training-fit criterion. Of the other 63, 32 had no confirmed compression in either representation, five had the same date, 23 had different dates, and three lost the confirmation within the budget.
- Of 23 runs with both compression dates and a generalization date, four reversed the order of events. These were A100, H201, H203 and I214. The figure highlights the largest shift among those 23. It shows the date of confirmation, which can lag the first threshold crossing by 200 updates.

### Does this matter for forecasting?

Changing only the compression feature in the original frozen predictor left the median absolute probability change at 0.020 percentage points. The largest was 22.82 points (H204 at update 1,200, from 60.60% to 83.42%). Four windows crossed 50%. All other predictors, including coordinate-dependent norms, remained at their recorded values to isolate the effect of changing the rank feature.

For a second comparison, we refitted the same ridge logistic regression on the same development runs for each rank measure. Brier losses below give equal weight to settings and then to runs within a setting. Lower is better.

| Forecast | All six scored settings | Excluding L |
|---|---:|---:|
| Joint baseline | 0.05675 | 0.01669 |
| Original raw rank change | 0.02256 | 0.01660 |
| Rescaled raw rank change, frozen coefficients | 0.02364 | 0.01934 |
| Rescaled raw rank change, refitted | 0.05332 | 0.01780 |
| Standardized rank change, refitted | 0.04072 | 0.01579 |
| Outgoing-norm-weighted rank change, refitted | 0.02271 | 0.01725 |
| Contribution rank change, refitted | 0.02744 | 0.01586 |

The apparent gain after refitting fell from 0.03419 to 0.00343 under rescaling, below the pilot benchmark of 0.005. The magnitude depends heavily on setting L, with only four scored windows. Without L, no rank variant clears that benchmark. These are reused data, so this table cannot establish a winner.

All three [alternative measures](../selection/metrics.py) matched exactly across the tested map. Their invariance under positive diagonal rescaling follows by cancellation of each column's scale. Other transformations may still affect them. A raw activation statistic can remain useful for predicting a particular training procedure. Interpreting it as a property of the learned function requires more.

## Reproduce

From the Paper 4 pilot directory, install the [pilot requirements](../requirements.txt). The first three commands use the saved rank traces and original pilot results. The fourth requires all pilot checkpoints, generated as described in the [pilot instructions](../README.md). A fresh output path protects the original measurements.

```sh
python3 -m invariance.report invariance/ranks.json.gz replay-summary.json
python3 -m invariance.figure
python3 smoke.py
python3 -m invariance.audit replay-ranks.json.gz --runs runs --jobs 4
python3 -m invariance.report replay-ranks.json.gz fresh-summary.json
```

The [plan](PLAN.md) records the original checks. [Rank traces](ranks.json.gz) include all four measures at both scales. The [summary](summary.json) includes per-setting scores, dates and sensitivity checks. Exact floating-point equality was tested with PyTorch 2.7.1 on Apple silicon. The coordinate identities hold in real arithmetic.
