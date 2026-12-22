# When does a memorizer learn addition?

**Paper 4 pilot · 14 December 2026 · addition modulo 97**

Turning on AdamW weight decay changed the fate of five memorizing networks. Each switched model solved every unseen sum at update 5,000. None of the five matched controls exceeded 0.18% at that point. Effective rank declined faster in the switched branches. The experiment isolates the effect of the decay setting. It leaves open which change inside the model produced the gain.

## A controlled intervention

![Mean unseen accuracy and rank with the range across five matched seeds](results/switch.png)

We forked five development MLPs at update 1,000, after all had sustained 99% training accuracy. Within each pair, both branches had identical weights, AdamW moments, batch stream and learning rate. One kept zero weight decay. The other switched to 1.0. All unchanged branches reproduced the saved final weights exactly.

| Seed | Control at 5,000 | Decay on at 5,000 | First sustained 90% after switch, by update |
|---|---:|---:|---:|
| 110 | 0.170% | 100% | 3,500 |
| 111 | 0.085% | 100% | 3,000 |
| 112 | 0.085% | 100% | 3,100 |
| 113 | 0.085% | 100% | 2,900 |
| 114 | 0.000% | 100% | 3,200 |

Both groups finished at 100% training accuracy. Mean final effective rank was 160.5 without decay and 103.6 with decay. Decay acts directly on parameters, so differences in margins, feature learning and the balance between competing circuits remain possible explanations.

In five separate development pairs, we turned decay off at update 3,000 after generalization. The switched networks stayed above 98.7% on every sampled checkpoint through 5,000. This is short-term stability over 2,000 updates. It does not establish irreversible lock-in. This exploratory fork plan used development diagnostics and was recorded separately before branching.

## Can falling rank predict a jump?

We trained 35 development models and 35 evaluation models to 5,000 updates. Evaluation held out both seeds and hyperparameter combinations. Each run used 9,409 ordered pairs partitioned by unordered pair and stratified by sum. No outcome example entered a training update, probe fit, feature or forecast. We saved the forecasts and their SHA-256 digests before scoring the evaluation outcomes.

The forecasters predict whether native outcome accuracy will reach a confirmed 90% in the next 1,000 updates. The joint model uses time, settings, losses, parameter and gradient norms, margin, Fourier concentration and their recent changes. The augmented model adds one measurement, the log decrease over 500 updates in effective rank of centered inputs to the output head. See the [pilot protocol](protocol.md) for exact scoring.

**Primary comparison unresolved.** Lower Brier loss is better. Adding compression reduced loss from 0.05675 to 0.02256, a gain of 0.03419. A paired 95% bootstrap interval across settings and runs was −0.00152 to +0.13647. It includes zero and the pilot benchmark of +0.005. There were only six scorable settings. The 612 windows, including 114 positives, came from 27 runs and are correlated within runs.

| Setting | Model, width | Train fraction | Decay | Delayed / early / censored / no fit | Windows | Joint | + compression |
|---|---|---:|---:|---:|---:|---:|---:|
| H | MLP 64 | .5 | .8 | 5 / 0 / 0 / 0 | 82 | .05615 | .05784 |
| I | MLP 48 | .5 | 1 | 4 / 1 / 0 / 0 | 48 | .00003 | .00001 |
| J | MLP 64 | .3 | .6 | 0 / 0 / 5 / 0 | 180 | .00420 | .00118 |
| K | MLP 48 | .5 | 0 | 0 / 0 / 5 / 0 | 170 | <.00001 | <.00001 |
| L | Transformer 48 | .5 | .9 | 0 / 2 / 1 / 2 | 4 | .25705 | .05235 |
| M | Transformer 64 | .5 | .7 | 2 / 0 / 3 / 0 | 128 | .02305 | .02399 |
| N | Transformer 16 | .3 | 3 | 0 / 0 / 0 / 5 | 0 | — | — |

**Why the aggregate is fragile.** Equal setting weights give L one sixth of the score. Only L243 and L244 had eligible windows there. On L244, which had no event, the baseline gave probabilities of .69 and .74 while the augmented model gave .32 and .33. The two models were almost identical on L243. Removing L as a sensitivity check reduces the gain to 0.000083. We retain L in the primary result.

### Ranked comparisons

| Forecast inputs | Held-out Brier loss |
|---|---:|
| Joint + rank, change and gain × rank | .01991 |
| Same + gain/rank | .02255 |
| Joint + trailing log rank decrease | .02256 |
| Diagnostic loss and change | .03158 |
| Joint | .05675 |
| Fourier concentration and change | .05860 |
| Joint + current rank | .06018 |
| Weight norm and change | .25527 |
| Time and age since fit | .26301 |
| Margin and change | .27158 |
| Training loss and change | .29684 |
| Gradient norm and change | .31352 |

Gain is an affine transform of diagnostic loss, already included in the joint model. Adding the ratio to the component model **worsened** Brier loss by 0.00264. The pilot gives no reason to claim a privileged efficiency ratio. In the highest forecast bin, the augmented model predicted 98.3% on average and observed 98 positives in 100 windows. Its middle bin had only six windows. [Calibration counts](results/calibration.json) pool windows for description, while the primary score weights runs and settings equally.

## Does compression happen first?

Among 35 held-out runs, 11 generalized at least 1,000 steps after training fit, three generalized early, 14 fit but did not generalize by budget, and seven never sustained fit. No runs were interrupted. In all 11 delayed runs the sustained 10% rank drop preceded sustained 90% accuracy by 300–800 updates, median 400. Against 50% accuracy, rank led in five, tied in five and followed in one. Median lead was zero. The model was often already improving by the time the rank signal fired.

Of the three early runs, one compressed first, one compressed after the 90% crossing and one had no compression event. One censored run compressed at the final checkpoint. A rank drop is neither a reliable start time for learning nor a guarantee of success within budget.

![Preselected MLP and transformer trajectories with train, diagnostic, probe and outcome accuracy, effective rank and forecasts](results/traces.png)

The illustrations use the first seeds of H and L. Curves show all emitted forecasts, including those subsequently excluded from scoring. L240 never sustained training fit. Both architectures have their own rank scale.

The fixed linear probe reached 90% in only four held-out runs, all transformers. It led native diagnostic access by 100 updates in three and tied in one. In ten MLPs the native readout crossed but the probe never did. Neither crossed in the remaining 21 runs. Shuffled-label controls stayed below 1.6% on the illustrated seeds. The matched training-subset probe peaked at 86.0% and 61.1%. The label budget and decoder class limit any inference about hidden representations.

## Trying to break the explanation

1. **Optimization geometry.** Diagnostic loss alone beats the joint baseline. The gain from rank depends heavily on two negatives from a single run. A larger independent panel with several scorable settings is needed to assess general forecasting value.
2. **Coexisting circuits.** Memorization may persist while a general rule gains strength. The intervention changes regularization, not rank in isolation. A future test should remove and restore candidate directions against matched random removals while recording train and outcome accuracy.
3. **Task structure.** Both models exploit commutativity. Fourier concentration measures embedding energy. The restricted and excluded losses project output logits along the class axis only. No claim about a unique internal circuit, transfer to noncommutative tasks or a universal law follows.

The exact coding comparison in Paper 4 concerns fresh samples. Repeating updates on the same data does not increase that sample count. These measurements cannot turn the coding identity into a proof of learning dynamics.

## What this tests about the Two Laws

The task fixes the addition rule and the architecture fixes which functions the model can represent. Those choices supply the constraints in the analogy with Law 1. The experiment varies only one part of the proposed analogue of Law 2. It asks which solution training selects when more than one solution can fit the same data.

The same memorized state produced two very different outcomes under different decay settings. This supports the narrower idea that selection pressure can favor a reusable rule. Ordinary regularization also predicts that the learned solution can change. To distinguish the proposed mechanism, a useful next test would compare two training conditions with matched loss, norm and margin trajectories where the theory predicts different outcomes from the internal representations alone. Predict the direction and timing before observing the outcomes, then test on a second task family.

The analysis covers one task and the specified proxies for gain and rank. It leaves the broader claims about physics and consciousness untested.

## Reproduction record

[Instructions](README.md) · [Protocol](protocol.md) · [Per-run scores and event times](results/summary.json) · [Paired branches](results/switch.json) · [Probe controls](results/controls.json)

The 70 runs used about 544 summed CPU-worker seconds and 767 MB of checkpoint files on Apple silicon with Python 3.13.1 and PyTorch 2.7.1. The 30% split uses 2,823 training pairs and the 50% split uses 4,705. All split counts, hashes and timings are in [the manifests](results/manifests.json). Storage offloading prompted deterministic regeneration of 21 development runs. All 21 feature files matched byte for byte. A second logistic fit with explicit sums checked the original matrix products after numerical warnings. The largest forecast change was below 9 × 10⁻¹⁰. Scoring used the original frozen probabilities.

The original pre-evaluation amendment identified the D/M setting overlap correctly. Its note about H/L was mistaken because their widths already differed. Both decay changes were recorded before evaluation and are retained transparently. This is a local pilot, with no confirmatory registration or independent external audit.
