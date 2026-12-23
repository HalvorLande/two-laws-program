# Written before any stress result was looked at (23 December 2026)

All data here have been seen by earlier analyses, so this step is exploratory whatever it shows. This note only fixes
what "the lead survives" means, so that the answer cannot be bent afterwards.

- Windows: MLPs, 3,000 updates ahead, origins after confirmed training fit and update 500, full follow-up, before the event.
- Forecast-time filter F: held-out diagnostic loss has never been below log2(97) = 6.60 bits, the loss of a uniform guess,
  at any checkpoint from update 500 to the origin. It uses diagnostic data only and exists in all three panels.
  Alternatives reported: no filter, loss at the origin only, diagnostic accuracy below 2% (two panels record it).
- Fit: MLPs only. Test by leaving out one setting (width, fraction, decay) at a time over the pooled MLP panels, because the
  confirmatory forecaster would be fitted on everything we have. The original fit (horizon development runs, both
  architectures) is reported next to it.
- Baselines: (B0) loss, 500-step change, step, age. (B1) B0 plus settings. (B2) B1 plus longer loss history, slope, curvature and
  time interactions. (B3) B2 plus weight norm and gradient where recorded.
- Rank is added as the same single feature as before: fall in log output rank over 500 steps.
- SURVIVES if, under F with MLP-only leave-one-setting-out fitting, the gain is positive in all three panels against the best
  of B0, B1 and B2 (best = lowest error without rank), and the pooled settings-then-seeds 95% interval excludes zero.
- DIES if the pooled gain against that baseline is below 0.005 (the program's benchmark), or negative in two or more panels.
- Otherwise WEAK: design the test only if the power analysis shows that a feasible study could resolve it.
