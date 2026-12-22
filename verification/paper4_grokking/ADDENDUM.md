# Two Laws: local grokking results (revised addendum)

*Revised 22 December 2026. Replaces the earlier addendum.*

## Summary

We trained 446 small networks on addition modulo 97, plus a separate set on an ambiguous rule-choice task. Three findings matter most.

1. **Networks with identical outputs can learn different rules from the same data.** How the optimizer interacts with the way the weights are scaled decides which one. In a follow-up check, the learning rate accounted for nearly all of this effect.
2. **Compression accompanies generalization but does not come before it starts.** In all 110 delayed runs with hidden-rank data, the 10% rank drop came after unseen accuracy had passed 5%.
3. **Compression has not been shown to improve forecasts reliably.** The initial advantage did not replicate against a simple baseline that watches held-out loss.

**What changed in this revision.** Claude, an AI model, audited the raw results. It recomputed the forecast scores, retrained 18 networks and wrote its own version of the rule-choice experiment. Results from that audit are marked **[audit]**. They were analysed after the outcomes were known, so they are exploratory. The scripts and their saved output are in the [audit folder](audit/README.md).

## 1. Scope

| Study | Networks |
|---|---:|
| Pilot | 70 |
| Output-rank study | 100 |
| Replication on fresh settings | 120 |
| Four forecast horizons | 156 |
| **Total** | **446** |

All four use MLPs and one-block Transformers. "Generalized" means at least 90% accuracy on unseen sums at three consecutive checkpoints, 100 updates apart. "Delayed" means at least 1,000 updates after the training data was fitted. Further experiments covered weight decay, rescaling, linear probes, neuron removal and rule choice.

## 2. Weight decay can trigger generalization

We copied five MLPs that had memorized their training data, including optimizer state and batch order. In one copy of each we switched weight decay from 0 to 1.0 at update 1,000.

| At update 5,000 | Decay off | Decay on |
|---|---:|---:|
| Training accuracy | 100% | 100% |
| Unseen accuracy | 0–0.17% | 100% |
| Mean effective rank | 160.5 | 103.6 |

All five switched networks generalized, between updates 2,900 and 3,500. No control did. In five other networks, turning decay off after generalization left unseen accuracy above 98.7% for the next 2,000 updates.

**Conclusion:** switching on weight decay caused generalization here. Whether compression played any part in that is unresolved.

## 3. Compression follows the start of generalization

The earlier addendum reported that compression came 300–800 updates before 90% unseen accuracy in the pilot's 11 delayed test runs. That is correct, but 90% is a late finish line. The table compares the 10% drop in hidden rank with earlier points in the same transition **[audit]**.

| Study | Delayed runs | Drop before 5% accuracy | Drop before 90% accuracy | Median accuracy when the drop first appeared |
|---|---:|---:|---:|---:|
| Pilot (all runs) | 21 | 0 | 21 | 50% |
| Output-rank study | 37 | 0 | 37 | 42% |
| Replication | 52 | 0 | 51 (1 tie) | 45% |

The horizon study recorded output rank only. Output rank sometimes fell earlier: before 5% accuracy in 15 of the 79 delayed runs where a drop was confirmed. It came after 5% in 63 of them. That study stopped recording rank at update 5,000, so later drops could not be seen.

The drop does separate the outcomes. All 110 delayed runs showed it, against 18 of 111 that fitted the training data but never generalized.

**Conclusion:** a fall in hidden rank is a good marker of a transition already under way. It is not evidence of an early trigger.

## 4. Compression did not reliably improve forecasts

Each forecast estimates the chance of generalization within the next 1,000 updates. Scores are Brier loss, where lower is better.

| Comparison | Baseline | With compression | Gain | 95% interval |
|---|---:|---:|---:|---:|
| Pilot, hidden rank | 0.05675 | 0.02256 | +0.03419 | −0.00152 to +0.13647 |
| Output rank, full baseline | 0.08493 | 0.07008 | +0.01485 | +0.00378 to +0.02822 |
| Output rank, loss-only baseline (exploratory) | 0.05311 | 0.04757 | +0.00554 | −0.02011 to +0.03794 |
| **Fresh replication, loss-only baseline** | 0.04029 | 0.04702 | **−0.00673** | −0.04091 to +0.01303 |

- The pilot gain depends on one setting with four scored windows. Without it, the gain falls to 0.00008.
- In the output-rank study, watching held-out loss alone (0.05311) beat the full baseline even with compression added.
- The forecasts do carry real information. Always predicting the average rate would score 0.21–0.25 **[audit]**.

**Conclusion:** the advantage did not replicate. The interval is too wide to show either a useful gain or a harm.

## 5. Longer horizons, and one lead worth testing

We scored 114 of 120 test networks at four horizons. Of the 120, 71 generalized late, 9 early and 40 not by update 8,000.

| Horizon | Gain from output rank | Simultaneous 95% interval |
|---:|---:|---:|
| 500 | +0.00416 | −0.00504 to +0.01447 |
| 1,000 | +0.00422 | −0.00423 to +0.01267 |
| 2,000 | +0.00059 | −0.00077 to +0.00234 |
| 3,000 | −0.01025 | −0.06585 to +0.01155 |

The planned test for an earlier warning was unresolved.

**The baseline had no clock [audit].** It saw loss and its recent change, but not elapsed time. We looked only at forecasts made before unseen accuracy had reached 2%. There, adding elapsed time beat adding rank in all 12 comparisons (three panels, two architectures, horizons of 2,000 and 3,000).

With time included, a small gain from rank remained for MLPs at 3,000 updates:

| Panel (MLPs, 3,000 updates) | Loss + time | Loss + time + rank | Gain | 95% interval |
|---|---:|---:|---:|---:|
| Horizons | 0.1018 | 0.0858 | +0.0160 | +0.0028 to +0.0341 |
| Replication | 0.1484 | 0.1311 | +0.0174 | +0.0001 to +0.0381 |
| Output-rank study | 0.1956 | 0.1860 | +0.0096 | +0.0008 to +0.0204 |

This is a hypothesis, not a result. The subset was chosen after seeing the data, using unseen accuracy, and the intervals are not adjusted for the number of comparisons. At 2,000 updates rank made MLP forecasts worse on average in all three panels. For Transformers, no interval excluded zero.

## 6. Raw effective rank depends on how a network is written

Multiplying hidden units by constants and dividing their outgoing weights by the same constants leaves every output unchanged. It can still change effective rank.

| One example (run I214) | Original | Rescaled |
|---|---:|---:|
| Compression detected | 1,900 | 4,300 |
| Generalization detected | 2,300 | 2,300 |

All outputs matched exactly in 3,570 checkpoint comparisons. The order of the two events reversed in 4 of 23 comparable runs. Most changes in direction involved small movements in rank: none of the 164 scored windows with changes above 0.02 in log rank, in both versions, reversed.

**Conclusion:** raw effective rank is not a property of the learned function. Output rank avoids this problem, because it depends only on the predictions.

## 7. The optimizer helps decide which rule is learned

This is our strongest result. Two rules agree on all 128 training examples and disagree on all 128 unseen ones. We started networks with identical outputs but different internal scaling, then trained them on the same data.

- Across 160 pairs in ten settings, 27 pairs followed different rules on at least 90% of unseen cases. In 22 of those, the two networks disagreed on every case.
- All 480 networks fitted the training data perfectly.
- Adjusting AdamW's learning rate, weight decay and epsilon to match the rescaling removed every difference. All 256,320 output comparisons matched exactly.

**Selection matters.** The ten settings came from a screen of 49, chosen because two predictors disagreed there. The 27 of 160 is therefore not a general rate.

**Which adjustment matters? [audit]** A separate implementation covered all 49 settings with six new starts each, and counted complete reversals:

| AdamW version | Ten selected settings | Other 39 settings | All 49 |
|---|---:|---:|---:|
| Standard | 8/60 | 6/234 | 14/294 |
| Learning rate adjusted only | 0/60 | 1/234 | 1/294 |
| Weight decay adjusted only | 13/60 | 5/234 | 18/294 |

**Conclusion:** the starting function and the training data do not determine which rule is learned. The effect comes mainly from how the learning rate acts on differently scaled weights. A selection law therefore has to include the optimizer.

## 8. No simple cost predicted the rule

We compared predictors over 256 runs in 16 settings. Lower error is better.

| Predictor | Mean absolute error |
|---|---:|
| Outgoing-weighted rank | 0.1134 |
| Parameter norm | 0.1407 |
| Time to fit | 0.2209 |
| Raw effective rank | 0.2520 |
| Larger input scale | 0.2696 |
| **Contribution rank (our primary hypothesis)** | **0.2832** |
| Always indifferent | 0.4396 |
| Fewer bits | 0.5021 |
| Standardized rank | 0.6095 |

**Our primary hypothesis failed.** The top two predictors made the same call in 14 of 16 settings. In a follow-up on settings where they disagreed, parameter norm won six of seven direct conflicts. That is too few to establish norm as a general rule.

These costs came from reference networks trained on the full answer to each rule. They were fixed before the ambiguous runs, but they are not available from the training data alone.

## 9. The efficiency ratio did not help

Adding the proposed ratio γ/κ to a pilot forecast that already contained its components and their product raised Brier loss from 0.01991 to 0.02255. This is one small comparison with six scored settings. It gives no support for treating the ratio as special, and it does not rule out every version of the idea.

## 10. Probes and neuron removal

**Linear probes.** In the 35 pilot test runs, probes reached 90% in four, all Transformers. They led the network's own accuracy on held-out diagnostic sums by 100 updates in three and tied in one. In ten MLPs the network succeeded while the probe never did. Evidence for hidden knowledge before generalization is weak.

**Neuron removal.** This was missing from the earlier addendum. The planned matched controls failed in all 60 comparisons, so the original test gave no result. A repaired version removed 64 of 256 units from ten generalized MLPs:

| Accuracy | Intact | Selected units removed | Matched controls removed |
|---|---:|---:|---:|
| Training | 100% | 92.1% | 94.9% |
| Unseen | 100% | 77.5% | 82.8% |

None of the ten returned to pure memorization. The controls shared 79% of their units with the selected set, so this test had little power. We have not found a separate "generalization circuit".

## 11. Reproducibility

- **Scores [audit]:** all four forecast studies recompute to the reported values.
- **Tests [audit]:** 44 of 45 pass on Linux. The remaining one fails on a rounding difference of about 1e-20, because it demands exact equality.
- **MLPs [audit]:** nine networks retrained from their seeds on a different processor closely matched the originals. The generalization step moved by at most 100 updates.
- **Transformers [audit]:** three of nine moved. One shifted by 100 updates and one by 300. One generalized at 4,700 originally but not by 5,000 on retraining. A single run per seed is not enough to measure Transformer timing.
- **Order of plans and results:** plans were written locally before each study, and forecasts were fingerprinted before scoring. The public branch arrived as one commit, so outsiders cannot confirm that order. These studies are *locally planned*, not preregistered.

## Overall assessment

| Claim | Current evidence |
|---|---|
| Weight decay can trigger generalization | Strong, in five matched MLP pairs on one task |
| Compression accompanies generalization | Supported |
| Compression comes before generalization starts | **Contradicted for hidden rank** |
| Compression causes generalization | Untested |
| Compression improves forecasts | Not established; did not replicate |
| Raw effective rank is independent of representation | **False** |
| The simpler rule always wins | **False** |
| The optimizer affects which rule is learned | **Strong**, on one small task |
| The efficiency ratio explains selection | Unsupported |

Everything here comes from two small synthetic tasks. None of it tests the physical claims of the Two Laws program, and none of it has been peer reviewed.

## Questions for the reviewer

Our main question is now:

> Can the cost of *reaching* a solution be defined so that it does not change when the network and its optimizer are rescaled together, and can it predict before training which rule will be learned?

A measure that ignores scaling altogether cannot do this. Networks with identical outputs would receive the same score, yet under standard AdamW they learn different rules. The measure has to include the optimizer.

We would particularly value criticism on three points:

1. Is there an existing measure of this kind that we should test first?
2. Is the early MLP signal in section 5 worth a dedicated study, with elapsed time in the baseline and the analysis registered publicly in advance?
3. How much of sections 3 and 7 is already known? We have not completed a literature review. One recent preprint, *Subspace Crystallization in Grokking* (arXiv 2610.35112), appears from its search summary to report a similar ordering. We have not yet read it in full.

**Data and code:** [paper4_grokking on GitHub](https://github.com/HalvorLande/two-laws-program/tree/liam/paper4-grokking/verification/paper4_grokking)
