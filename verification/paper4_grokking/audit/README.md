# Audit of the grokking results

These scripts produce the figures marked **[audit]** in the [addendum](../ADDENDUM.md). Claude, an AI model, wrote and ran them after the outcomes were known, so every analysis here is exploratory.

| Script | Question | Output |
|---|---|---|
| `timing.py` | Does the rank drop come before unseen accuracy starts to rise? | [timing.txt](results/timing.txt) |
| `clock.py` | How do the forecasts compare with a constant one, and does rank add anything once elapsed time is included? | [clock.txt](results/clock.txt) |
| `optimizer.py` | Which AdamW adjustment removes the rule reversals? | [optimizer.txt](results/optimizer.txt) |
| `retrain.py` | Do networks retrained from their seeds match the saved ones? | [retrain.txt](results/retrain.txt) |

Run from the parent directory with the [existing dependencies](../requirements.txt):

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 -m audit.timing
python3 -m audit.clock
python3 -m audit.optimizer
python3 -m audit.retrain
```

The first two read saved results and take seconds. The optimizer check took about half a minute and retraining about three minutes on four CPU cores.

## Limits

- `optimizer.py` is a separate NumPy implementation of the rule-choice task with its own random starts. Its counts should agree with the original study in pattern, not run by run.
- `retrain.py` reuses the study's own training code, so it tests reproducibility, not correctness of that code.
- `clock.py` picks early windows using unseen accuracy. Its intervals are not adjusted for multiple comparisons.
- The horizon study recorded rank only up to update 5,000. Eight runs that fitted later have no rank at fit and are left out of the timing counts.

Saved output comes from Linux on x86 with Python 3.13 and PyTorch 2.7.1. Retrained Transformers can differ on other hardware.
