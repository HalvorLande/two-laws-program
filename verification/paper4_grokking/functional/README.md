# Can a property of the model's predictions forecast generalization?

**Adding the change in output rank to the joint baseline reduced Brier loss from 0.08493 to 0.07008 on fresh settings.** The improvement of 0.01485 had a paired 95% bootstrap interval of 0.00378 to 0.02822. The interval excludes zero but crosses the 0.005 benchmark in the [plan](PLAN.md). The size of the benefit remains unresolved. A simpler forecast based on diagnostic loss and its recent change scored 0.05311.

![Paired changes in error across the twelve evaluation settings](results/forecast.png)

## What survives a change of representation?

The [coordinate audit](../invariance/README.md) showed that rescaling hidden units could reverse the apparent order of compression and generalization. Here we measure how many directions carry variation in the model's *relative class scores* on a fixed set of diagnostic inputs. We call this effective rank of the outputs. It can be computed from probabilities alone.

Let Z contain one row of logits per diagnostic input and one column per class. With Hₙ and Hₖ the centering matrices on examples and classes, form M = Hₙ Z Hₖ. Divide its nonzero singular values by their sum to get weights q. The rank is exp(−Σ qᵢ log qᵢ). A zero spectrum is undefined. The predictor uses the log rank 500 updates ago minus the current log rank. Positive values mean that the spectrum became more concentrated.

**Why it is invariant.** For finite logits the log probability matrix differs from Z by one additive constant per row. Right centering removes those constants. Two networks giving the same class probabilities on these inputs therefore yield identical M, irrespective of their hidden representations. This argument covers any implementation with those probabilities. Equal top-class predictions alone are insufficient. Left centering also removes input-independent class biases. The statistic cannot reconstruct the probability function or measure its storage cost.

At all 5,100 checkpoints we repeated the previous rescaling on the diagnostic split. Every diagnostic logit and every output rank matched exactly. Tests also check a dense change of hidden basis and row shifts. The full joint predictor still includes parameter-dependent features. Invariance is a property of the new measurement.

## Fresh test

We trained 100 networks for addition modulo 97, five seeds for each of 20 settings. The 40 development runs and 60 evaluation runs used disjoint seeds and settings, all new relative to the pilot. We fixed the [design](design.py) and local plan before training. We froze and hashed all test forecasts before evaluating the reserved outcome pairs. This was a local exploratory study without external registration.

At each eligible checkpoint the question was whether the first confirmed 90% held-out accuracy would occur within the next 1,000 updates. Both the 99% training-fit threshold and the outcome event require three consecutive observations, spaced 100 updates apart. Window scoring starts at confirmed fit and stops at the event or when fewer than 1,000 future updates remain. This includes early crossings. The endpoint covers a broader set of events than delayed grokking alone.

Of 60 test runs, 29 generalized with a delay of at least 1,000 steps after fit, 13 crossed earlier, 12 fitted without a confirmed event by the budget, and six never confirmed fit. T07 and T10 had no eligible windows because of absent or late fit or an event already reached. The other 50 runs contributed 1,025 overlapping windows, including 314 positives. Losses were averaged within runs, then within settings and finally across ten scored settings. The bootstrap resampled settings and whole runs within settings 10,000 times. It conditions on the fitted forecasters and sampled design.

| Fixed comparison | Mean Brier loss | MLP | Transformer |
|---|---:|---:|---:|
| Joint baseline | 0.08493 | 0.09201 | 0.07432 |
| Joint + output rank change | 0.07008 | 0.07986 | 0.05542 |
| Joint + raw hidden rank change | 0.06602 | 0.06664 | 0.06510 |
| Joint + standardized hidden rank change | 0.06063 | 0.06469 | 0.05452 |
| Joint + outgoing-weighted rank change | 0.06853 | 0.06624 | 0.07197 |
| Joint + contribution rank change | 0.05979 | 0.06057 | 0.05863 |
| Diagnostic loss and its change | 0.05311 | 0.04443 | 0.06613 |
| Reduced baseline | 0.09267 | 0.09047 | 0.09597 |
| Reduced + output rank change | 0.06127 | 0.07092 | 0.04679 |

Lower scores are better. The [pilot protocol](../protocol.md) gives the training and logistic regression details. The reduced baseline drops parameter norm, gradient norm and embedding Fourier concentration, including changes. All comparisons below the first two rows are secondary.

The fitted output-rank coefficient was positive (+1.95 per development standard deviation on the log-odds scale). The primary gain was positive in all ten scored settings, with two gains smaller than 0.000001. Five settings exceeded 0.005. Leaving any one setting out gave a mean gain between 0.01167 and 0.01650. Even so, three settings (T06, T09 and T12) account for most of the improvement.

## A harder comparison after scoring

After seeing the relative strength of the diagnostic-only model we asked whether adding output rank directly to those two features helped. This [extra comparison](diagnostic.py) reuses the test outcomes and was outside the frozen plan. It reduced mean Brier loss from 0.05311 to 0.04757. The gain of 0.00554 had an interval of −0.02011 to 0.03794. Excluding T12 reversed the gain to −0.00669. Mean loss increased for MLPs and decreased for transformers.

The most informative replication would make diagnostic loss and its recent change the primary baseline, hold out new settings in both architectures and test this incremental effect. The current evidence supports a predictive association under one comparison. It leaves open whether compression causes grokking or measures either cost in Law 2.

## Replay and reproduce

Run from the Paper 4 pilot directory with the [existing dependencies](../requirements.txt). The saved forecasts and outcomes suffice for scoring. The smoke tests also refit the forecasters without evaluation labels and check the main result against the pilot's separate scorer.

```sh
python3 -m functional.pipeline replay functional/results
python3 smoke.py
```

For a fresh run, choose new directories for checkpoints and results. The control and figure are separate from the primary scoring pipeline. The final command repeats the exploratory comparison.

```sh
export VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
dest=$(mktemp -d)
python3 -m functional.train "$dest/runs" --jobs 5
python3 -m functional.pipeline freeze "$dest/results" --runs "$dest/runs"
python3 -m functional.pipeline evaluate "$dest/results" --runs "$dest/runs"
python3 -m functional.control "$dest/runs" "$dest/results/control.gz"
python3 -m functional.figure "$dest/results"
python3 -m functional.diagnostic "$dest/results"
```

[Per-run results](results/summary.json) · [Frozen file hashes](results/freeze.json) · [Training and analysis sources by hash](results/plan.json) · [Extra comparison](results/posthoc.json)

The saved packet contains measurements, fitted coefficients, predictions, accuracy traces and control measurements. Training weights are reproducible from the seeds and kept outside the repository. Exact numerical agreement can depend on the software and hardware.
