# Same predictions, different rules

**Two Laws · Paper 4 follow-up · 14 December 2026**

Two networks started with exactly the same scores on every possible input. They learned from the same 128 examples, in the same order, and both fitted them perfectly. On all 128 remaining inputs, one followed a two-bit rule and the other followed a four-bit rule. Adjusting AdamW to respect how the weights were scaled eliminated this difference.

[Run this example](witness.py) with just PyTorch, using `python3 selection/witness.py` from the Paper 4 directory. It uses seed 12096, selected for illustration after the full experiment. The aggregate findings below include every scheduled seed.

## What this means for Halvor

If the state used by a selection law records only the task and the current function, it cannot determine which of these two rules this learner will choose. The two starts are indistinguishable under that description. They are distinguishable by the way an optimizer step changes the function. A static cost that is invariant under this rescaling can describe the present computation while missing the cost of reaching another one.

This constrains a specific deterministic reading of selection. A law allowing multiple winners can admit both outcomes. A law that includes the optimizer and its state could distinguish the starts. Its next empirical obligation is to predict the direction of the preference **before** training, including cases where ordinary norm and optimization baselines disagree. The parity test concerns rule choice. It does not establish a mechanism for the delay in grokking or transfer to physics.

## The experiment

An input is eight signs. Rule A multiplies the first a signs, and B multiplies the next b. Each input belongs to one of two equally large sets. On 128 inputs the rules agree. Only those inputs update the ambiguous learner. On the other 128 they always disagree. The fraction of the latter following A measures preference, with zero logits worth half. There is no ground-truth winner on that set.

In the example above A uses two signs and B uses four. Multiplying the four B input coordinates by 2.5 changes their magnitude while preserving their signs. That **input scale** stays fixed across the paired networks. The **hidden scale** changes only how a given network is written.

For a one-hidden-layer ReLU network, multiply all incoming weights and hidden biases by a positive number c and divide the outgoing weights by c. Positive homogeneity cancels the change in the forward pass. We verified exact initial logits on all 256 inputs in each triple and equality of the minimum squared norm over positive hidden-unit rescalings. The ordinary parameter norms can differ.

| Hidden scale | Training fit | Unseen cases following A, fixed AdamW | Unseen cases following A, adjusted AdamW |
|---|---:|---:|---:|
| ⅛ | 128/128 | 128/128 | 128/128 |
| 1 | 128/128 | 128/128 | 128/128 |
| 8 | 128/128 | 0/128 | 128/128 |

### Across the paired panel

We used all ten settings selected by the predictor disagreement screen below. Each had 16 fresh initializations and three equivalent starting networks. All 480 fixed-optimizer fits reached perfect training accuracy.

- In **27 of 160** comparisons between the two extreme scales, each network followed a different rule on at least 90% of unseen inputs. In 22 comparisons, the two followed opposite rules on every unseen input. Of the 27, 26 moved from A to B as hidden scale increased and one moved the other way.
- Four of ten settings met the predeclared 25 percentage point change in mean preference. At two vs four bits and input scale 3, the mean share following A fell from 76.6% to 0%. At one vs three bits, both settings stayed at 100% A.
- With compensation, both rescaled copies matched the unscaled model exactly. We compared two vectors of 128 training logits per step for 800 steps, then two vectors of 256 final logits per initialization. All 256,320 vector comparisons matched. The 160 independent starts are the experimental units. The comparisons are repeated checks.

![Effect of rescaling hidden units across ten settings with fixed and compensated AdamW](receipts/scale.png)

The settings deliberately favor disagreements between forecasters. The fraction 27/160 describes this panel only. This is an exploratory extension of a pilot. The screen, the paired test and the optimizer control were defined at different times. No external preregistration or novelty claim is made.

### Why compensation works

For a parameter block written as $p'=sp$ with $s>0$, corresponding gradients scale as $g'=g/s$ at equivalent points. With fresh zero AdamW moments and matching batches the corrected moments scale as $m'=m/s$ and $v'=v/s^2$. Let $\eta$ be the learning rate, $\lambda$ decoupled weight decay, and $\epsilon$ the denominator offset. Choose

$$
\eta'=s\eta,\qquad \lambda'=\lambda/s,\qquad \epsilon'=\epsilon/s.
$$

The adaptive fraction is unchanged, the step is multiplied by $s$, and the shrinkage multiplier $1-\eta\lambda$ is unchanged. Thus $p'_{t+1}=s p_{t+1}$ whenever $p'_t=s p_t$. Apply this to the incoming block with $s=c$, the outgoing weight with $s=1/c$ and the output bias with $s=1$. This induction is an exact-arithmetic statement for positive rescalings, fixed betas, corresponding gradients, no clipping and AdamW as used here. For the powers of two tested on this CPU the equality also held bit for bit. No such numerical guarantee is assumed for arbitrary scales or hardware.

The identity explains why the compensated trajectories coincide. It does not predict which rule uncompensated AdamW prefers. Learning rate, decay and epsilon changed together. Their separate effects were not identified.

## Which cost predicted a winner?

The [first plan](PLAN.md) fixed the task and scoring rules before fitting the references. For each cell we trained four separate, fully supervised reference models for each possible completion of the truth table. These references know the candidate rules. They do not share parameters or disagreement labels with the ambiguous learners. We compared median costs on agreement inputs for representation metrics, and on the whole fitted network for parameter norm. Equal costs within 2% predict indifference. We committed predictions before launching 16 new ambiguous learners per cell. Every reference and every ambiguous fit succeeded.

The primary score is the mean over settings of the absolute difference between predicted A share (0, ½, or 1) and observed mean A share. Lower is better. All 16 settings count equally. Of 256 ambiguous runs, 13 followed neither rule at the 90% level.

| Predictor | Mean absolute error |
|---|---:|
| Rank weighted by outgoing norms | 0.1134 |
| Parameter norm | 0.1407 |
| Time to fit a candidate | 0.2209 |
| Raw effective rank | 0.2520 |
| Larger input scale | 0.2696 |
| **Contribution rank, primary** | **0.2832** |
| Always indifferent | 0.4396 |
| Fewer bits | 0.5021 |
| Standardized rank | 0.6095 |

**The primary prediction failed.** Contribution rank beat the fewer-bits heuristic on the 12 separating cells by 0.292 on average, but it failed the requirement to beat every comparator by 0.05. Both candidate rules were sufficient on training data. This tests one proposed burden measure, with no evidence for a universal efficiency ratio.

### A second test where the strongest predictors disagree

The first two predictors made identical calls in 14 of 16 settings. Their remaining two disagreements involved ties. We therefore [specified a follow-up](FOLLOWUP.md), screened 49 new settings with 392 reference fits, froze predictions and tested every disagreement with 16 fresh ambiguous learners. All 160 fitted the training set and 22 showed mixed preferences.

| Fresh settings | Count | Parameter norm error | Weighted rank error |
|---|---:|---:|---:|
| All disagreements | 10 | 0.1490 | 0.7010 |
| Strictly opposite predictions | 7 | 0.1207 | 0.8793 |

Norm won six of seven strict disagreements. This is evidence against interpreting the first ranking as a general advantage of weighted rank. It says nothing about the other 39 cases, where predictions were identical. The [paired panel](PAIRS.md) used these same settings with new seeds after observing these scores.

## What qualifies as invariant cost?

Write $h_j$ for a centered column of activations over fixed inputs and $w_j$ for its outgoing vector. For any nonzero measurement matrix, divide its singular values by their sum and exponentiate their Shannon entropy. We use this effective rank on four choices of column, treating inactive units as zero.

| Measure | Column | Unchanged by positive unit rescaling |
|---|---|---|
| Raw | $h_j$ | No |
| Standardized | $h_j / \lVert h_j\rVert$ | Yes |
| Weighted | $h_j\lVert w_j\rVert$ | Yes |
| Contribution | $h_j\sqrt{\lVert w_j\rVert/\lVert h_j\rVert}$ | Yes |

Contribution rank also survives duplicating a unit and distributing its outgoing vector among the duplicates in nonnegative fractions that sum to one. Each new column is multiplied by the square root of its fraction. Their outer products therefore sum to the old one, preserving the singular values up to zeros. This is limited to the stated symmetries, not arbitrary equivalent implementations.

The minimum squared parameter norm provides a second check. If $a_j$ includes incoming weights and bias and $b$ is the output bias, the infimum over positive rescalings is

$$
\lVert b\rVert^2 + \sum_j \inf_{c_j>0} \left(c_j^2\lVert a_j\rVert^2 + c_j^{-2}\lVert w_j\rVert^2\right)
= \lVert b\rVert^2+2\sum_j\lVert a_j\rVert\lVert w_j\rVert.
$$

This follows by minimizing the two terms per unit, with a limiting value for zero terms. The paired experiment kept this quantity fixed at initialization. Invariance alone does not select which cost to use.

## Returning to grokking

For 20 original modular-addition development MLPs, we repeated the rescaling check at every checkpoint from confirmed fit. We chose one unit at fit, kept it fixed and used scale 1024. All output scores across all 9,409 sums remained exactly equal. In A100 at fit the raw rank fell from 173.37 to 1.93. The median time lead of a 10% rank drop over sustained 90% outcome accuracy changed from 400 to 1,050 updates without changing the model's answers.

| Measure | Rank drop before the 90% event among ten delayed runs | Median lead in updates | Drop among ten runs without an event by the deadline |
|---|---:|---:|---:|
| Raw | 10 | 400 | 7 |
| Raw after rescaling | 10 | 1,050 | 2 |
| Standardized | 0 | −350 | 7 |
| Weighted | 10 | 800 | 7 |
| Contribution | 9 | 150 | 7 |

This analysis reuses development runs. The three invariant metrics disagree on timing. A measure can also fire in models that have yet to generalize.

### Removing and restoring neurons

Using diagnostic examples alone, we selected 64 of 256 units by their contribution to the correct logit relative to the class mean. We replaced their activations with their diagnostic means. The original random masks failed the required energy match in **all 60 comparisons**. The original controlled endpoint is therefore unavailable. We retained the failures in the [first receipt](receipts/interventions.json).

A separate swap-based control sampler matched all ten final checkpoints within 0.5% relative activation energy. Its 16 controls per model shared 79.2% of units with the target on average, limiting discrimination. The average accuracies were as follows.

| Inputs | Intact | Target removed | Matched controls removed | Restored |
|---|---:|---:|---:|---:|
| Training | 100% | 92.15% | 94.90% | 100% |
| Unseen sums | 100% | 77.46% | 82.81% | 100% |

The extra disruption on unseen cases after subtracting the training effect was 2.60 percentage points. Zero of ten models reverted to near-pure memorization. Restoration recovered every logit exactly, as expected when the saved activations are reinserted. This provides a limited dependence check. Neither a distinct removable generalization circuit nor the cause of the delay has been established.

## Reproduce

Run from `verification/paper4_grokking` with [the pilot dependencies](../requirements.txt). The self-contained witness needs only PyTorch. Receipts were generated on CPU with PyTorch 2.7.1. Exact checks can be sensitive to arithmetic and library versions. No external dataset is needed.

```sh
python3 selection/witness.py
python3 smoke.py
python3 -m selection.rules replay selection/receipts
python3 -m selection.disagreement replay selection/receipts
```

For fresh training, use a new output folder. The freeze steps write the full forecasts. Evaluation verifies the frozen sources and records a hash of the forecasts. The original pilot result files and prediction commits are unchanged.

```sh
export VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
dest=replay/choice
python3 -m selection.rules freeze "$dest" --jobs 4
python3 -m selection.rules evaluate "$dest" --jobs 4
python3 -m selection.disagreement freeze "$dest" --jobs 4
python3 -m selection.disagreement evaluate "$dest" --jobs 4
python3 -m selection.pairs "$dest" --jobs 4
python3 -m selection.compensate "$dest" --jobs 4
python3 -m selection.figure "$dest"
```

Only the modular intervention needs pilot checkpoints. In a fresh checkout generate them first with `python3 -m src.train dev 4`. Existing A–D runs can be reused. The original tests read the committed receipts without these checkpoints.

```sh
python3 -m selection.interventions "$dest" --jobs 3
python3 -m selection.matched "$dest"
```

All [measurements and predictions](receipts/) are saved. The study used 128 initial reference fits, 256 initial ambiguous fits, 392 screening fits, 160 disagreement fits, 480 paired fits and 480 compensation fits. These 1,896 fits include deliberately repeated and paired models. They are not independent replications.
