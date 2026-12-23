# Does output rank improve early forecasts for MLPs? The lead does not survive

**Answer.** No. The gain in [ADDENDUM section 5](../../paper4_grokking/ADDENDUM.md) came from fitting MLPs and Transformers together without telling the
forecaster which was which. Give the baseline that one fact and rank makes MLP forecasts worse. We recommend not spending a study on it, so we did not write
a registration, runner or scorer. No network was trained. Everything here is exploratory reanalysis of saved data.

The bar for survival was [written first](stress/RULE.md): positive in all three panels against the best cheap baseline, pooled interval above zero.
A pooled gain below 0.005 counted as failure.

## Headline numbers

MLPs, 3,000 updates ahead. Gain is Brier error without rank minus error with rank, so positive favors rank. Intervals are 95%, resampling settings then runs,
and are not adjusted for multiple comparisons.

| Forecaster | Error without rank | Gain from rank | Interval |
|---|---:|---:|---:|
| Published fit, original filter, three panels pooled | 0.1408 | +0.0150 | +0.0063 to +0.0254 |
| Same, baseline also knows the architecture | 0.1057 | **−0.0154** | −0.0288 to −0.0036 |
| Same, fitted on the MLPs only | 0.0948 | **−0.0197** | −0.0387 to −0.0038 |
| All MLP settings, leave one out, loss + time | 0.0771 | +0.0013 | −0.0036 to +0.0060 |
| All MLP settings, leave one out, strongest cheap baseline | 0.0407 | **−0.0002** | −0.0008 to +0.0002 |

- **The published numbers reproduce:** +0.0160, +0.0174 and +0.0096.
- **What the original gain was.** In the panel used for fitting, 66% of MLP windows were followed by generalization, against 20% for Transformers. A shared
  baseline misjudges MLPs. Rank repaired part of that (error 0.1258); an architecture label repairs more (0.1057).
- **Filter.** The last two rows replace "unseen accuracy below 2%" by a rule available at forecast time: held-out loss has never been below 6.60 bits, the loss of a
  uniform guess. It keeps every original window and adds later ones. With the original filter the last row is also −0.0002.
- **Strongest cheap baseline:** loss, its 100 to 500-update changes, slope, curvature and peak, time, width, training fraction, decay and time interactions.
  Knowing only the three settings already cuts the error from 0.0771 to 0.0438. Weight norm and gradient (two panels) add nothing further.

## Attempts to rescue the lead

- **Other fitting panels.** Over 200 random six-setting panels, the median gain was +0.0076 for mixed fits, −0.0005 with an architecture label and +0.0005 for MLPs alone
  (three of those 200 had only one outcome class and were skipped).
- **Other forms of the feature.** Rank level, a 200-update fall, interactions and boosted trees gave −0.0008 to +0.0011 against the strongest baseline. All intervals include zero.
- **Other checks.** Leaving out a whole panel gave −0.0009. A scikit-learn refit gave −0.0003. Horizons of 1,000 and 2,000 gave −0.0003 and +0.0002.
- **Could we have missed a gain?** A planted signal worth +0.007 was detected in 4 of 5 trials and one worth +0.013 in 5 of 5. One worth +0.002 was detected
  in 1 of 5. Rank shuffled between runs was detected in 0 of 20.

## Limits

- The settings overlap in range, so this speaks to interpolation on one task, addition mod 97. It says nothing about the physics.
- The strongest baseline knows the training settings. If they were hidden, the *level* of output rank (not its fall, the published feature) would help: +0.0082
  (+0.0037 to +0.0134) beyond loss history and time. It shrinks to +0.0007 once settings are known, and settings explain 62% of its variance. We found this after
  the other checks and see no reason to study it, since whoever trains a network knows its settings.
- With weight norm but no settings in the baseline, the rank fall gained +0.0034 (+0.0009 to +0.0058) in two panels. That also vanishes against the strongest baseline.

- The published mixed fit keeps a smaller gain (+0.0036, +0.0008 to +0.0070) even with the strongest baseline, which has no architecture label. That forecaster
  is worse with rank (0.0682) than the MLP-only one without it (0.0558), so the gain has no practical value.

## Suggested change to the addendum

Section 5 should say that the MLP lead disappears once the baseline knows the architecture, and question 2 for the reviewer can be dropped.

## Replay (under two minutes, at most three processes, one thread each)

```sh
cd verification/next_targets/early_rank
python3 -B stress/stress.py      # original fit, filters, baselines
python3 -B stress/challenge.py   # attempts to overturn the null, planted and shuffled checks
python3 -B stress/level.py       # rank level and the fitting panel
```

Saved output is next to each script; `stress.json` and `challenge.json` hold all numbers.
